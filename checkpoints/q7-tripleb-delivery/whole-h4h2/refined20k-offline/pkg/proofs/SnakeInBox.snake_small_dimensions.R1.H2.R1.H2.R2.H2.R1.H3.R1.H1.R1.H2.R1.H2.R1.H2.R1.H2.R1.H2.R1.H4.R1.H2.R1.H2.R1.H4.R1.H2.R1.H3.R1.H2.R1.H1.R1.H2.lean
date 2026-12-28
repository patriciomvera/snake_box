import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1021842c821) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13625449883) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfe1bc3382f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x640a813024043084)) (.fork (leaf 0x17a2b45582d) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d232462889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e63ac718c3)) (.fork (leaf 0xf61cc3585b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1c631c61883)) (.fork (leaf 0xea1b434865) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023c4748d1)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21d439855) (leaf 0x107607262))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1a233c6388f)) (.fork (leaf 0x1d61bc3582b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1d22a452889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d239c72869)) (.fork (leaf 0x13623445883) (leaf 0x11f637270))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xb2d5e2ba)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17e2dc5789f)) (.fork (leaf 0xe619c31823) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ea35469855)) (.fork (leaf 0x1021c437831) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xe214427849) (leaf 0xba1540e815)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a23346288d)) (.fork (leaf 0x1d21a433849) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1d239c53867)) (.fork (leaf 0x2022043f879) (leaf 0x11762744c))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1de39c678c7)) (leaf 0x1ee2e45b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x19e324638c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfe1dc33837) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xf61cc2d853)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e2344678cd)) (.fork (leaf 0xfa1b43282d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023e460881)) (.fork (leaf 0x1762bc5588b) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1da3ac5586b)) (.fork (leaf 0x19e27c4788b) (leaf 0x126645274))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xbbd702de)) (leaf 0x17e2f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1822fc5b89f)) (.fork (leaf 0xd619431843) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16a25449815) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x10d1d3)) (.fork (leaf 0x10116f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1322240c809)) (.fork (leaf 0x17a2b45288d) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1d6334658c3)) (.fork (leaf 0xf21a433865) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16a2a452825) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x104a07) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1de3ac578ab)) (leaf 0x3d05e0b816a2904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ca334628c3)) (.fork (leaf 0xea19422825) (leaf 0x124818))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1be27c4d897) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xf21dc33857) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xee19c2b847)) (.fork (leaf 0x1e22c4578a9) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1b435865) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x110a1f)) (.fork (leaf 0x15e2b45582b) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1de3b4758e3)) (.fork (leaf 0x19a2b44888d) (leaf 0x12363f272))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xb6d66234)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(bitC h 40 1 0 (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2023045c8b1)) (.fork (leaf 0xea1b432863) (leaf 0xced96242))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1722644b889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1be35c69897)) (.fork (leaf 0x1e61ec39863) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xae15429813) (leaf 0x7e0dc17827)) (.fork (leaf 0x15e2ac4782f) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x112a23)) (.fork (leaf 0x1101a7) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x18628c41803) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1ea3cc728e3)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xde19c31847) (leaf 0x12689c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1e638c59873)) (.fork (leaf 0x1822844f891) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1d639471863)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762d459893) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e234467891)) (.fork (leaf 0xe21bc3382f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x5702e)) (.fork (leaf 0x1121ab) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1a224447889) (leaf 0x12964b276))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xbfd782ee)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(conC h 8 (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(filled h 22 (by decide))⟩,⟨(bitC h 20 1 2 (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17a2d45683d)) (.fork (leaf 0xe619c32863) (leaf 0x11f80e))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1a626c49883) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e635469853)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x12620c09803)) (.fork (leaf 0x17a2c45688d) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x19e334658c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ea39462865)) (.fork (leaf 0xf61ac2d83b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x19a324628c3)) (.fork (leaf 0xd219422825) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x14227c4d88f) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf21d432855) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x20230440841)) (.fork (leaf 0x1622bc568a9) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x19e32c4784f)) (.fork (leaf 0x1d61ec3584b) (leaf 0x12b826))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23a4728a9)) (.fork (leaf 0x19626c45883) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb4d62234)) (leaf 0x1822e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0x121892))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61d439863) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xc214426849) (leaf 0xee15c1b817)) (.fork (leaf 0x1622bc558a7) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1da3346284d)) (.fork (leaf 0xf21a432829) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee39c63867)) (.fork (leaf 0x14622c41803) (leaf 0x13783e))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1ea3cc6a8d3)) (leaf 0x17e2dc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ce33c638c3)) (.fork (leaf 0xee1bc34867) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63cc69873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1d239434865)) (.fork (leaf 0x16e2d459893) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e2344678c9)) (.fork (leaf 0x10716d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x10914b) (leaf 0x87)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1f63bc7586b)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13b846))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xbdd742e6)) (leaf 0x1f62f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe61ac33863) (leaf 0x120810))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1e23b4728cd)) (.fork (leaf 0x13e2644b893) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1ba35469895)) (.fork (leaf 0x10a16f) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xda1341680d)) (.fork (leaf 0x17a2b44682d) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d633c6584b)) (.fork (leaf 0xe21a433849) (leaf 0x1288a0))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13683c))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ee3cc5b8b3)) (leaf 0x3d05e0b816a2c852034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ca354648c5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1be27c4d81f) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023846f8a1)) (.fork (leaf 0xee1cc33837) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1a233c2884f)) (.fork (leaf 0x1622b454831) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xda1ac2682d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1da3ac718ab)) (.fork (leaf 0x15e27c4888f) (leaf 0x125643274))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xb8d6a236)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x19631461883)) (.fork (leaf 0x1ca1d432863) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1b22644a889) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1e61cc31833) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb615429813) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61b43584b) (leaf 0x12a824))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023e4748b9)) (.fork (leaf 0x1722a453889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x15226444809) (leaf 0x1388c0))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xb0d5a2b2)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1a232463889)) (.fork (leaf 0x1ce19c31827) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x10813f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1c22844f821) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d639c718c3)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1de33c5788f)) (.fork (leaf 0x1e62d459893) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1e2344668c9)) (.fork (leaf 0xde1ac3382f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x73066)) (.fork (leaf 0x17a2b4558a5) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16228448889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x11e80c)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 0 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1822f45a8ad)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xc4581300))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x13625c49883) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1e6354698c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622b45288d) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1d234464889)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12789e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1e63ac71863)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x1da394568a5)) (.fork (leaf 0x1e62ec598a3) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1c634c61883)) (.fork (leaf 0x1ca1b434865) (leaf 0x123896))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17627c4d88b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23646a8c9)) (.fork (leaf 0xfa1d439855) (leaf 0x132834))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1722dc1c837)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1de3446784f)) (.fork (leaf 0x1d61ac3184b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1d22c454889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1e23a4728c9)) (.fork (leaf 0x13623c45883) (leaf 0x139842))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x11a804)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xe61ac31823) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ae27c4b893) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba3544a855)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xc214427811) (leaf 0xbe15c0f817)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1da3446688d)) (.fork (leaf 0xe21a432829) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ce38c63867)) (.fork (leaf 0x2022043e841) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1da3ac668cb)) (leaf 0x1ee2e45b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ce33c648c7)) (.fork (leaf 0xd219c31847) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f63cc71873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e639c728e3)) (.fork (leaf 0xee19c2b837) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xd219c32863)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1a233c66851)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x85)) (.fork (leaf 0x1d62bc5588b) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1de3ac7186b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x126e46274))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xbcd722e2)) (leaf 0x17a2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe619431843) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b235469895)) (.fork (leaf 0x10716f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x19222424809)) (.fork (leaf 0x15a2944682d) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1d633c658c3)) (.fork (leaf 0xd219c32829) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2b452825) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1722dc5a8b3)) (leaf 0x3d05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ca19422825) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ea3cc69873)) (.fork (leaf 0x17e27c4d88f) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe37c6789f)) (.fork (leaf 0xfe1dc39857) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xbe16c2784b)) (.fork (leaf 0x1822c457831) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xda1ac3282d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1de3b4758ab)) (.fork (leaf 0x13e2444788b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xb7d68236)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ca1b432863) (leaf 0x122814))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1de39c678af)) (.fork (leaf 0x1422644a889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ae34c63857)) (.fork (leaf 0xe618c29833) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb615429843) (leaf 0xee19c1b827)) (.fork (leaf 0x15e29c4782f) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61b435863) (leaf 0xeadce252))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023e47b8b9)) (.fork (leaf 0x15229c52889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15224444809) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1ee3cc738e3)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1101c7)) (.fork (leaf 0xee19c31827) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14227c48821) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e6394718a3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x110619268))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1bc35867) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x6d05a)) (.fork (leaf 0x17a2c4568ab) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f63ac5586b)) (.fork (leaf 0x16224446889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xc0d7a2f2)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x10f1bd)) (.fork (leaf 0xce19431823) (leaf 0xc658523e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16a2644a893) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e635c69893)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x18620c21803)) (.fork (leaf 0x17a2c45682d) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x19e3346588b)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1622bc568ab)) (leaf 0x1ea2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ca1a432825) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f63d4798d3)) (.fork (leaf 0x14227c4b88f) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ba3546685d)) (.fork (leaf 0x1ea1d432855) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xbe15c27847)) (.fork (leaf 0x1622bc56831) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1de37c6784f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1762bc568ab) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1d239464869)) (.fork (leaf 0x19a2444688b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb5d64234)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(bitC h 29 1 1 (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x2023045e8b1)) (.fork (leaf 0x10a163) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x13225c4a889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b235c63857)) (.fork (leaf 0x1e61dc39833) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xae15429843) (leaf 0xda19416825)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1da3746684d)) (.fork (leaf 0x1d21a432849) (leaf 0x1298a2))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x14624c41803) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1d239c728e3)) (leaf 0x1ee2dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ce1a433827) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e638c698b3)) (.fork (leaf 0x1c22844f899) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1d6394718c3)) (.fork (leaf 0x1021e43a859) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023e440879)) (.fork (leaf 0x16e2d459833) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c234467891)) (.fork (leaf 0xe21bc3582f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x4f01e)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1d638c658ab)) (.fork (leaf 0x14224447889) (leaf 0x128649276))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x11d88a)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xd619c31823) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1da394668ad)) (.fork (leaf 0x16e27c4c897) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1aa34c62895)) (.fork (leaf 0x1021c43786d) (leaf 0x130830))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x19a32c4684d)) (.fork (leaf 0xf21a433849) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ee3a473867)) (.fork (leaf 0x1021fc2f83f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1da394668c5)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1aa33462845)) (.fork (leaf 0x390360680ca18822024) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023846c8d1)) (.fork (leaf 0xee1cc2b837) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xba16c2a853)) (.fork (leaf 0x1622b448831) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1a233c668c9)) (.fork (leaf 0xe21b43282d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1762bc558a3) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f63b4758ab)) (.fork (leaf 0x19e2bc4888f) (leaf 0x125e44274))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xb9d6c236)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x19631c61883)) (.fork (leaf 0x1ca19431845) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023c4778e9)) (.fork (leaf 0x1b22844c889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee35c63857)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x106605262))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1622b41882d)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d61ec3786b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1622a452889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1d239c728c9)) (.fork (leaf 0x1922a444809) (leaf 0x11e635270))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xb1d5c2b6)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d232463889)) (.fork (leaf 0x1ce1dc37867) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15629451883) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e639c718c3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1762dc59893) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e234466891)) (.fork (leaf 0xde1ac2782f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x610a212422843084)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1a22c448889) (leaf 0x12c651278))) (.fork (.fork (leaf 0x10aa13) (leaf 0xc2d7e23c)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x10218428821) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1a625449883) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ae35469893)) (.fork (leaf 0xde19c2782f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15a2ac4682d) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b234464889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12781e))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf61cc3583b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1e62dc59893) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1a632c61883)) (.fork (leaf 0xda1a432845) (leaf 0x123816))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023c4688b1)) (.fork (leaf 0x17627c4d893) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1d439865) (leaf 0x10760740c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xf61cc1d833)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1de3446788f)) (.fork (leaf 0x1d61ec35863) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1722c454889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1d239c54869)) (.fork (leaf 0x15623445883) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xb355f2bc)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17e2dc5783f)) (.fork (leaf 0xe61ac31843) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16e27c4b893) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1a23346284d)) (.fork (leaf 0x1d21a433829) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee39c71867)) (.fork (leaf 0x2022043f841) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1a233c668cb)) (leaf 0x1ee2e45b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xde1a433863) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1d639c728e3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x20238440861)) (.fork (leaf 0x10e1b1) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a233c66891)) (.fork (leaf 0xda1942682d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x5)) (.fork (leaf 0x1d62ec578ab) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1de3ac718ab)) (.fork (leaf 0x19e2bc4788b) (leaf 0x126645488))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xbc5712e0)) (leaf 0x17a2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1822fc5789f)) (.fork (leaf 0xd619431823) (leaf 0xc758730c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x10f1d3)) (.fork (leaf 0x10416f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x15222414809)) (.fork (leaf 0x17a2b45282d) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1d63346588b)) (.fork (leaf 0xd219c32849) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1021f43d875) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1f63ac5d8ab)) (leaf 0x3d05e0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ca1d432825) (leaf 0x124898))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x13e26c4b81f) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1be35c6789f)) (.fork (leaf 0xf21dc33837) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xba15429845) (leaf 0xba16c2684b)) (.fork (leaf 0x1622bc54831) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xda1ac3284d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1762b4558a3) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f63bc768eb)) (.fork (leaf 0x19a2b44680d) (leaf 0x13a844))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x11b806)) (leaf 0x1822e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x202304588a1)) (.fork (leaf 0xda19431845) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1b22644b889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be35c69857)) (.fork (leaf 0x1e61ec39853) (leaf 0x131832))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xde19c17827)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xda1ac3184b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1111a7) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13224444809) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1de3ac738e3)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x10d1c7)) (.fork (leaf 0x1ce1bc33863) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e634c59873)) (.fork (leaf 0x1c22844f891) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1e6394718c3)) (.fork (leaf 0xfa1ec3985b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1da3345688d)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e234467851)) (.fork (leaf 0xe21bc2782f) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x5a034)) (.fork (leaf 0x1622b4558a5) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1f63ac6586b)) (.fork (leaf 0x14224446889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xc05792f0)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3783f0600bd1742b04e03c)) (.fork (leaf 0xce19431843) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e635c698c3)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x14620c11803)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1d633c668cb)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ca31452865)) (.fork (leaf 0x1f61ec3583b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ca1a432845) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1be2844f89b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfa1d432855) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xea1942a845)) (.fork (leaf 0x1822c4578ad) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1de33c6388f)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f63cc7587b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23a472869)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xb5563234)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2023045e8b9)) (.fork (leaf 0x103163) (leaf 0xcd593242))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16e27c4b817) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b235c69857)) (.fork (leaf 0x1e61d439833) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x14227c1081f)) (.fork (leaf 0x1622bc4782f) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x19a3144684d)) (.fork (leaf 0x1d21e434865) (leaf 0x129822))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16e2bc53827) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ce31c53867)) (.fork (leaf 0x18622c41803) (leaf 0x1378be))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ee2dc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ce35c638c3)) (.fork (leaf 0xde1a433847) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f63cc59873)) (.fork (leaf 0x1822844f899) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1021e43a869) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2023c440871)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1a233c64851)) (.fork (leaf 0xe21bc35867) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x4e01c)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0x1de3ac5586b)) (.fork (leaf 0x12223c46889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x11d80a)) (leaf 0x17e2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17e2ec5789f)) (.fork (leaf 0xd619c31843) (leaf 0x120890))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16e2644b893) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1ba35469855)) (.fork (leaf 0x10c16f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1da2f45682d) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x19a32c6284d)) (.fork (leaf 0x1d21c434867) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1de3a473867)) (.fork (leaf 0x1021fc3783f) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1ba354668c5)) (leaf 0x2f05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ca354668c5)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f63dc79873)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023846e8d9)) (.fork (leaf 0x1ee1dc39867) (leaf 0x133836))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xb215c2a853)) (.fork (leaf 0x1822c456831) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21b43284d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1d62b45588b) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1da3ac7186b)) (.fork (leaf 0x19e27c4888f) (leaf 0x125643484))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xb956b236)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1a631461883)) (.fork (leaf 0xca18c22825) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1de33c5786f)) (.fork (leaf 0x1722844c889) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be35c4b857)) (.fork (leaf 0x1e61cc29833) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61b43582b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1d22a453889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19226444809) (leaf 0x11de34270))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xb155b2b4)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b232463889)) (.fork (leaf 0xee1bc33827) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x10b13f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14e29451883) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d639c718a3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1ea3545a895)) (.fork (leaf 0x1762dc598a3) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1c234466891)) (.fork (leaf 0x1de1bc35867) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x2102202402803004)) (.fork (leaf 0x15a2ac5288d) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1a228448889) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x11e88c)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(prev h 0 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xd619c32863) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1a625c49883) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e635469893)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x11620c05803)) (.fork (leaf 0x1622b45282d) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1d2394628a5)) (.fork (leaf 0x1f61ec3985b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1e62ec59893) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xea1a432825) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x14227c4d897) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23646a899)) (.fork (leaf 0xea1cc32855) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1be33c6584f)) (.fork (leaf 0x1d61ac3182b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1d22e454889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1e23a4728a9)) (.fork (leaf 0x15623c45883) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb4561234)) (leaf 0x1822e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x2c43883906a0cc18c21022) (leaf 0x121812))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e61ec3a873) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x13e25c0f817)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da3446684d)) (.fork (leaf 0x1d21c434865) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee39c638a7)) (.fork (leaf 0x12622c41803) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1de3ac678cb)) (leaf 0x16e2cc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xd219c31827) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f63cc698b3)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xde1ac33863)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c2344678c9)) (.fork (leaf 0x10216d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x7)) (.fork (leaf 0x1d62bc5582b) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1f63bc758ab)) (.fork (leaf 0x19e27c4780f) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xbd5732e4)) (leaf 0x17a2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 49 [51, 53, 57, 33, 17, 113] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe619431823) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1da3ac6686d)) (.fork (leaf 0x10e195) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1b235469855)) (.fork (leaf 0x108a0f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1da2b45282d) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d21a433865) (leaf 0x128820))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ca2d452825) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021fc3d86f) (leaf 0x115623444))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1ea3cc5a8b3)) (leaf 0x3d05e0b816a2c84a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ca334648c5)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f63dc798e3)) (.fork (leaf 0x13e26c4781f) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be33c4f85f)) (.fork (leaf 0xee1cc33857) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1622bc48831) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1b43582d) (leaf 0x12c828))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023f4768bd)) (.fork (leaf 0x1762b45588b) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1de3b47586b)) (.fork (leaf 0x19e2444788b) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xb8569236)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x18e31461883)) (.fork (leaf 0xea19431825) (leaf 0x122894))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1de39c6786f)) (.fork (leaf 0x1722644a889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1e61cc31853) (leaf 0x105603262))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x620bc1682b)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d61ec3686b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023e4748d9)) (.fork (leaf 0x1622a453889) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19224444809) (leaf 0x138840))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1f63cc758e3)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x19231c62889)) (.fork (leaf 0x1ce19c31847) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x10413f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1822844f821) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e63ac738e3)) (.fork (leaf 0xfa1ec3583b) (leaf 0x110619430))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1be33c4f88f)) (.fork (leaf 0x16a2cc51833) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1c2344668c9)) (.fork (leaf 0xde1ac3384f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x72064)) (.fork (leaf 0x1622b45582d) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1d632c5586b)) (.fork (leaf 0x1a224446889) (leaf 0x13c848))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xc157b2f4)) (leaf 0x1f62ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xe61ac32863) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1aa2d44a893) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3a43686b0d41a630849052)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x12222408809)) (.fork (leaf 0x1da2c45682d) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x19e3346584b)) (.fork (leaf 0xe21a433865) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x102a03) (leaf 0x114621440))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1da3ac568ab)) (leaf 0x1ea2e45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ca1d436865) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1f63d479873)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c237c6789f)) (.fork (leaf 0xf21dc39857) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xde19c27847)) (.fork (leaf 0x1822c4578a9) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1de33c4784f)) (.fork (leaf 0xe21b43582d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x10ea1b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d239454869)) (.fork (leaf 0x19a2b44688b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb6565234)) (leaf 0x1f22e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x2023045e8a1)) (.fork (leaf 0x10c163) (leaf 0xce595242))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1de3ac678af)) (.fork (leaf 0x1422644b889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee3646b857)) (.fork (leaf 0xf61cc31833) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x15a29416825)) (.fork (leaf 0x17e2bc5588f) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1da3344684d)) (.fork (leaf 0x1d21a432829) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ee39c5b877)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x18624c41803) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1da3ac728e3)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ce33c63847)) (.fork (leaf 0xee1bc33863) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e638c69873)) (.fork (leaf 0x14227c4c821) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1d6394718a3)) (.fork (leaf 0x1021e43a839) (leaf 0x134838))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2023f44087d)) (.fork (leaf 0x1762d4598a3) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c234467851)) (.fork (leaf 0xe21bc3384f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x5602c)) (.fork (leaf 0x10f1ab) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1d638c5586b)) (.fork (leaf 0x16224447889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xbf57723a)) (leaf 0x1f62fc5d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(filled h 21 (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xe619c31843) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1aa34c62855)) (.fork (leaf 0x1021c437869) (leaf 0x1308b0))) (.fork (.fork (leaf 0xc214427849) (leaf 0xde13c1780f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1da344668c5)) (.fork (leaf 0x1d21e434867) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1d239c638a7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11762726c))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1be35c678c7)) (leaf 0x1ee2fc5c8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ca33462845)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12581a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x202384688a1)) (.fork (leaf 0xfe1dc33857) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xbe16c2b853)) (.fork (leaf 0x1e22c456831) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c2344678cd)) (.fork (leaf 0xfa1b43284d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023fc60881)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f63b47586b)) (.fork (leaf 0x15e27c4788b) (leaf 0x125e44486))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xba56d236)) (leaf 0x17e2f45d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1a631c61883)) (.fork (leaf 0x1ca19431825) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023c4768d1)) (.fork (leaf 0x1b22e44c889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf21d439865) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1622bc1882f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1de344678c7)) (.fork (leaf 0x1d61bc3584b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x109147) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1722a452889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d239c728a9)) (.fork (leaf 0x11e23445883) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xb255d2b8)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1a232462889)) (.fork (leaf 0x1ce1bc33847) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15629c51883) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e639c718a3)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1bc3384f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xde14427847) (leaf 0x2402803004003004)) (.fork (leaf 0x17a2b45588d) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x340580a012223846010) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xc357f23c)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e445014327954e29d2192c2b909010c8e54b8af2863b225444b816680b317a402c8af08637124c24a81688633263c57b43179e0227047814305822a09ca180c73b15e10bde57b8495022a1172179caf7092a045422f42f195f20ac424982e989162ccc24242e7912227ea16dcb3103490a16512828485af09e453a42d39a4634e2166cb770ccd035e06b8aec805b00b4575427d953a09f2165caf103522ccc12042c99e6a062479b42c79d120e9474542c581b22bb204ac0950c562bb2161ce5f1ce10b063678a2f111627fa15fcec7030e3b2215eca2f14090aae7aa82aa8317062c7af42ab83163d72153caa115322c1214fc2a710be2bda148c54916050a3e1b68b4b06dd0a3678084971e050a2e7a4854d1e95062e7ac818b1eb50a2635489ac850b2854445827a85072aa435487ae84f3243413c428195862b7213fc1350f5e057c13ecaa5160909ee5658a0284f3242c0b341a983522bc209ac7b917321ec208dc11b026a05aa13bc8df11c22c1213ac86f15f109ce22e8b4b08bd09c64698ba311a109be19583ca84d3216c544898e84bb121c5a88488849f16242c68a150d9e28bc126c88b13f909260c5857080e72bdc22c846100e6124c0b4424782e21a1c36a8680848b0e8c1cf81688483068c578423f900a201c582423d91aa2e8446c423b951a2a3c1b44239972e29fa119c8e311ba05aa116c5d111c622da114c0dd01be05a2111c34b06920592110caeb07ba087e03d80b0843b2bac1ee807f0161086e7bd8f8a83bb07746e8421983ba373a10bc1dd1b99084e0ee8dca8327064c671421183263382105c19319bd08260c98cdc840f064c66d419b83363352102c19b19a5080e0cd8cd08403066c66741ff833633320d5c1ab196d07ee0d58cb483f306ac65941f7835632c20fac1ab195d07860f08c5a83e7078462c41f183c2315a0f7c1e118a903f607e8c3c83ab075461641ed83aa30aa0ebc1d7183d06760eb8c1c8333303c0cc819d180107ae0cc8bfc83d32bb404983f901a1079e1a2816483cb19c43398b0480cb01940b240d381a62bb20f1cde910de37aa0eecdc50002371a0e1c19f15e1070657680d1003e03520d5ccab02e232b20cdccc9199604c63558af102621ab457c419799722cbc65d415399ca339c0a9419399ae061466c400b98be002c0dd81e11926064c6268c5b18d6002c64a8c7118f9064e6428c8318862c9c622400b83c607940f08c5d0376313c0ee8c4103aa30cc0e18197033606ac0e0819300163e247c38bc28017002c5e8419383262f7a0e0c1c117d106ae0d58bf68337066c6034197832e305a0e1c1c31849079662f8c6e83c731c4640419983322fac0b68bec833306645f741e198a205cc62941bb81fa077461f40fd83c2078c0dd819d033230446098c0b17fe30045fd8bef01fa2fb20f1c1d7184107860ea8c2e83bb07740eb81c3184507760ea8c3083af30640018c1a83ab309c0b78c288387065c0dd8c14832f066c0cb8c04833706ac0cd8bf4835707040d58be6838307040e18f871f0a2f020e1c00b179d07060c98bdc8377065c0ce8c02832f066c0cb8bf2833706ac0cd8be4835706ac0dd8f851f062efa0ddc00b179906ae0c98bda833b065c0cc8bf0832f066c0cb8be28337066c0ce8f831f022ef20cec00b1795066e0c98bd88333065c5f0819903363dfc7be8bb88337002c5e3419983262f520cbc19703323e047bf8bba8333002c5e4419797ae064e5738bd280172b8c5e2400980122dc4005418f80122dbc005418b80122db4005418980122dac005418780122d8c005400780122d240054005800a2c540034185800a2c4c0034173800a2c440034003800a2c3c003400180022c34001417180022c2c001416f80022c24001416d80022c1c001416b95d22b94580416995ce2b8c57f416795ca2ba457e416595c62b9c57d41639572002a0b0cab70015057e55a800a82bb2904005415992ba002a0abc885000d0556440800682a320fc001414d9076000a09ec833001504ee415800a82731b1c00341378d82001a09ac6bf000d04ce33e8002823f18fc003411d8c7a001a08dc63b000d046631a8006822718cc003410f8c5a001a084c6090005041e3038002820b181400141038c06000a080c5f7000d03fe2e1800281fb16fc00140fb800e16f400240f9800e16ec00240f7800e16e400240f5800e16d400240e7800616c400040cf800616bc00040c7800616b400040c5800616ac00040c38006169c00040c18012169400540bd8012168c00540af8012168400540ad8b320022055c5930011029e2b68008814b148400440a38a3a0022050c4030011027e2008008813b0b34002409b8596001204cc2c90009025e1618004811b0b040024087851e0002041c289000101e613f800880ef04f4002407382760012038c139000901be09b800480db04d4002406982660012033c10900010196083800080c70404000406181fa000202fc0a500090176051800480b70284002404f813e0012021c09d0009010604c8004807f025c002403780e60002014c0670009009e0328004804b018c002402380c20012010c05f0009007e02e8004803b016c002401b8052000200cc0270001005e0028023000d00560028021000d004e002801f000d0046002801d000d003e002801b000d00360028019000d) (ReplayFast.packedGroup 6 0x12ae77e8f0e89533b7477744a79dba3bb224dceab042512667438e9c892f3a1474e448d9d0e3a6a245ce851d35122672f8e72890f38dc72644859c723932240ce371c9d11fe71c8e4e88fb078c71141dd9b2a077223dcd9703b911e66b68d8088e735ac6c0446d9ada360a108cd411aad002e0058d30840b002c6974199840a0664632420598c231da0f0cf6303c107ee7b18f6683ab075468b41eb83aa3452005c1d50016346a0ebc1eb19f9075623681fb042208140eb81d5198911b60f58d0087f707ac67f41e19eca07820c5cf5703150a2e7a3828a87cb3d1414543cd9e860f921e2cf4107c90b2678f82c886eb3c7416442199e32086210bcf15042d084e75c821284173adc10542bf9d6a0afc1ba8ec0857f0afc76641e39bca078a104cde10411080e6ee82028403376410041dd9b4e07720fbcda503ed07be6d181ee83db367c0f6437d9ae60dee6ae83799a920dde69b83659a42081e68581ff82a633da0facc9d0345054e1b18153040e07fc65e8c9b03e9054e0a98ce886c7321c10dcc6118e506765fd819c83e72fe40ce41e1843607840f98f7083c307847bc421b84360d8c0f98f6e86c707847bb42c985923ccc1b28f2885930b2479e421984323cc41b28f2684330b2479d4217842e3cbc1b28f24842f0b2479c421384260dd47624213857e3b42105c20b06ea3b0a105c2bf1d9d078e105821303c637d2109c3791c05082e1bb8e108413082410581e31be5082e1bc8e0084130ddc7074203840608240f18df084130de46ff420386ee3832100c2010406078c6f7420386f237f2100c3771c1507760ee8201079a36d2100c37b1b8507de10c81f7079a36ca0fbc37b1b8107be10b81ef079a36c20f7c37b1b7d07b610981ed079a36ba0f6c37b1b7907ae0f5820b03ae330410141eb82a633b20d1c1a3041208040fb8cbe8347054c675419d83de068c1b181ed033a07ac1be43518d2e2bca1a7c95707f62bb21a4c7bd0f821f0c3df834f10ca05ac2ed88d506920d42190caed15e2204c330813d0e790c1650a824c82e32be42ab83c4821705c4206811102150a0657b8495060900260048280831313bc0c484990642148a234c39516a20e5a0c2c399164a0e4a09fc185092a04940d68115027d118641480091472255456e427384e62bda22fc73f15e111762408af888b71e5c57944598f2a2bca22bc001108d11564c88af6889b26b457c40b5816a2baa1e5c3cb15e9112e0b9864085270004149444582e2042a202c187080911060b78074817302e457540b181622baa059c0b315d502de05b8aea805705b401541a5834a2bc2167c005059d10be2308af6885b115c57b442b88ba2bda214c45b15ed109e22f8af6884b120c57c442389162be2210c48915f1107e0c4852283430684578406b800601aa20ec1710d010a1e00382868837264c57b4419932a2bda20ac79315e503460688aec8827198c576441182de182a207c65d15d9100e3328aec8803197c57641f98932127458141f18f7e04d20ebc1f903e232846518c99192e31c457580e51906322463a8c5f03ad07c60f88c7118ea317c0eb43ff95521dfc19b43fd95f2159457c812f06490fde68e874d1a3d0fd6195824506e509a61348af681ab035457643eb944e0fa65008ba513f10df61be8c0c85170a2c7a743e585163d320f8c1f1191d0d8e1b18c388347068c62343df8e7a2bc21eccf2b14523cb21ebcd6f0f8a35c21e7c75703a205ac0028168879b36ac1358da8879335f46b78b451ae10f1e71d88e51c790f1615c848a878704bc244405980b2179c57643bd86560f441b841a7834e2bc21dcca8715062c121dbc61115d60f4c05843a584fa2c145418a7a87371b5436d816684d709ac4138aec871700bc0bb43898dd21bac0b34383890a2be2192c503064906ee0b685ca83571b9436f81668337222c50688ba832f2bcc3cd8b870f2d019e033808702c9036657680d3164a03620c9ca0d066503f61d0839d1605002e0cb83830326066c0ea8cc70356002c62f80fd18ce31c463c400b98e206ec63e8c91001632a21c1c15319e1065e6828d030706065c67a438383aa330c102821103f7054c67741d583f60e0c0f88c9103aa06ec63f4383994e07c46468c83190a329464c8b2b192d07c60ea8c7b18be075e0cc8c6283ab066407e8c68833307c41c1838903aa075c1be819887130d8c61d4383834631221bec37d15da30242f38c0a86fb302402c8c0a86f736dc0038db886f337dc0028df886ef38144478e0686eb0dd45768ebd07f63aea1bacebb12ae3af21b2cf21142e3c8a145c28b1e960c8c7a4428b85162bda0f9cf6b031e3db20f0cf7300123dd20ddc0fd18da07840d181bb189903f60f9836506c603f21b2c1a318950d8e61a8c3700fe2baa0f1cdeb03c62be415d8de886c32bcc54586930f250d7e09281ad034d0d6657881b1009209020d1cc43012a31120cfcaf1033e01b40d1435795161dac53e43559296252458243538f821efc119429b80020b5414d435191e22c121a7c8d111b6176c1a4816b11d22c121a4c8e706910a6e14d8292869b28045d389fa86971e64579434991da05aa1a2c88b141a27fa19fcaf3151a1e5208ecf0109363c0a089caed0226047432f41d383a62c0a19ec08b02d10cee0e88174866f29d45d48a7c83cf0d040f3433393f6)) (q (ReplayFast.packedGroup 6 0x205c3d7407f80fe2baa2fac505000605a22f9c773151a2a022f8ca8d082917be57881a51636069a2f6c1cb039e03f22d6ca1514090d4657b81670b5901e603c80fc822f045c1a88af68bd70f1c72241d1955229d2058caed01ba022406a404f8162013c05941c99a3a347c0e481d102d108ee545823b054a2bda038c17700e205e2070c0e101c62c0a14cc32d056e0a6204ec09d02d117a677984ab06ea062c77c8f0b04320f141558acb0b7114860a7817683eb06640fa80e519050d9e1b38b5b06d1126e5788125035a069222bcaf504de2d5a1f0c29f0b82115a0ebc5211a122bc467a81b503ae344469343d987c2126a10bc3d9042d0afe1f082be87f714841fd41ed8a9a07b2101c54d040508262a6820888fb153423e41eb8a4207aa0cec52103ad054e0ce852102a5075629081d4843714840ce821a86cb06742908364859314840ce82c8840f14840ce820683ff14840ce81fe83eb14840ce81f4833314840ce81988423002c108437587b20dd2145c3d905150f961ec83e484330f6410c44a99daa12a2253ced5094d082e1f0820a84270f8475682128bcf3b5476c45e39daa3b6a15dc16503ce0adc1c7402782ee009c0be405395da0fe406a80d3011e014c0b24275857609d205bc0b7162e02d22efc8690ac51776482890702cd175e1958245051d0ebe2f28a3511a10ea61d483af1605175616a82d902c9174e56484ea8ba30f4c14745939cc20b1c2c945cd9e163c3418b8ef31ded172e78085051e051726578825f025e069a137caf507a609ba2e3c18b078a0aac2dc45c58f622e543d745c3871227e22e0c889111a059a2dfc76d15e516f650a85288b7727042518af88b430fb4195838e840b2834501400b8a4208140058d070369002e0f5800a8a4332e42908cb91976045a290caf706a232ea1ecc3d915f23cb429085a0833b067457543e187c22baa2dccf6903c116a60a785a88b6f2bac125802f016104261fb8cf4808f0424083840e805b011c016802a864b0c9457c4505939e27340b544f98a0a13e44fe44d3835a134a2dac58309ea05a22d9c0950c520e4a2d8c50509f2280a2d7c2b1073e0612072cc9901ca325a2d6c851063116ae15c83ed073116a6029802f0055169e5558a788b4b2aac2b383988a271874289456d954a15b22d1c3ed145e14e22d0ca2f15e1139e57987bf09cd0ad614e82b48b3f28bc2f288d0856b0ad4149459d806600aa2cdc66d0cd62c12210c45d08420ac403b81688a7714ec45d411985b20b542aa410f8232043c200459995f2049424a825c8b2f35bc3e68d708b2b147c2a482488b2739a473e8e928b232bcc22c8b8308b5066663881988b1f2a2c57941f3807a02c20cec1f3007a06722c5ce1b1c5d161e0a1857c8b0701f41d1828e836b34740da8d1e87633a241d88e8a8afb05a4266803509ed1456471851487072be41c18b4f084115de7728ef68aeb159c2ab8a788ae3351c6a7453d873614f22b7cd6f0fa235c22b6ca2b001115ae50a89fa86972bcc3468805069515a615b845c83e31a7c0f84563909e115a2b0c50515e1156e17082dd02c915560ec81db02c90b0650a82c08a9f34743a98d1e8a9b374c14f8dd487c33abc1f08eb08a3f124428f426995ee283434782688a7b1a0c20e452f8f7a14ba29ac53515f114ee5b988b88a170d4c2854539869e0fc446a85e515d9066e42d819a8a6f01fc05840ed9932325c07680f302d114d615b82e88a5f1f0c582452d9d023a5a02ac05509ad14ae119816b10c6236a294c39b13f5148e77c8f0a8a433cac2828f2c8a3f123c581451d8f8205aa288c51115f1099e1338b028a37353c6b145158a2a2e7c28d45198ba2146228dc5dd145e235a28cca150a2f22d45cd88b68a2b177451788d48a271f043da4511891e13c42104137863204dc20c450f8d3e1efc3db4101941a216c4598101117513a6576826101a108f611e84e88a1b288c5038a028a171edc3da869f0c3a08ca284c5570ace29d209ac45d071e04c404a813489ff0aec49e838e89fb288c27dca091405136e2a384da89ef05e4596817e89eb0a8c1cf837089df0254049840e89db1034205816489d71b8c51789f889d32be4097856507fa236446a82bb0a0a11720aac41b02aa0c62273c68f08b106f6191854714f506de0db81bd048913965458a7689bf14a426d42db95e20b6c12044db864629da26cc4cf099a01f4147429985320a4a26bc02f028a00aa269c11502f9134614e8292899f06b40d88244825304a4222417582ea2cdc0bb44cd835a06c40b444cb8db228541a642e985d22be2191c3230a9a2bda208c039036205ea172c64308210b8e17182e502c913161638e9689872be42488551084502e657580b9164202ca260c07d016912fe7208e56897b385c71542019c2e38c20f6c1ed04010f3e6ba8d8886fb35d46c7421b8436357a1bdcd4b1abd0de66a58d64840f081c69c415382a6344a1bbccf91a250d960a98d0c86c733e468642c985920df46c542c985920dec6bb42c984360de46b0421b84360ddc6a6421b840e0d9469d420783fe081c69241ff82a607fc687415383ea054c67d407582de01ec0ed807483471d4c0e483ce8333066464481a306c6327a0fac19903ea086c645428b85920a2a1f2c2c907c90dd61ba83e4896f3bfc78844b39dfa3c42258ceff1e1d) (ReplayFast.packedGroup 6 0x3c0a36bc2d31aa11b4e169837a867b0cac122833c8da30cac1e540a59c8a1af473440a3814602940be46cd90b610622ecc5d907bd1b2e77b8e691dca1b2673e85e6867b0e641ca82ad067907be6c681ee8d8f0b4c6a88d628d8b0e64021809c85670acc1c746c384320f92149c2b305250b261d48085072d07b616481ec895f023c06844ad895a12bc0b44345868a28945c98204868b28941a245059e02141478146c19cd639f41638e928d7f09440bc45e1811218b20ddc64302ce17840dd41df95921b642d6412983be04a234cc09301a11a5e11482c48c9b2bdc42d8a0d152a0c6225fcac9154e17ca25ec4bd097d18c654686308b5b222c2d641099a0e2bc41b28108875b0ec40b48e89075a3a2a084c2d30212081a2a1c94f11a90f161e282aa8a7f14fc2a18b0283eb317c0fa42078d2e317c10345b98d3216e22f4c6990bd112fe32684be8913193424442c38c9a0b0a0a9cc5f02a5086e62f869704350d9662f83648593317c34b82c88333317c0cc42d38d2e0b4a108c6970421002e34b800b1a8235620c5c69903150aae34c82aa8d7b193472d46bb8d2e34fa2e3c6971a79104e3268e5c857b1b8c5068ac911160af2166c2cd082514763df851c888b04442224033806600aa1f2c69907ca171a282c5ff02e6141235cc7c102a91ade19786528d6b285c0bc46b38d1612a2358c69718be0d9416981b48d5f2bc42f28a2f08bd0df61be81ee8d4b00ec35246ad8c461ee2355ca1713f51aa654586308d4b0444351c4e302ed1a8650689fa8d3b0adc1c9401f803e00a4165410d8242043422246278c4e389a34cc69915f23d445578f528d333d442b38f52879335a41e441b9959229f20dbc1b7037203f222dc6e702922bc208dc4150236116a094c11102511a5e69985bf1a69148e10c82090a451a5601481688d23180477c468f8dc60faa1e7c3cf03d901d6048833100e91a361cb8b2907311a2657a83cb16ad07fe62f8aed190a03940ff468798be07d2341c5611c651a06448889302cd106657b8a0d0831148601785208cff00f401d88b88cfb2bdc0b482a300e519de57580df0c2117e62fc82450cee05a233dc3a3011211a233bc31b059d19d61a788d48ce307bc6bc8d8c8cdf0cbc335439187220e3a336c2810cd50e465ad83908ccf199c53a466b848a16bc1ca808902d110b657b8115092a10b212ac36900b60dc2096c12d021507be12a81ee83db09540f641f784aa07da23dc25508f5077612a81dc889b2be4554844c8cd3156c2cb4667972e29fa332caf702ca044433046638aca022c1c9466195ee13b418d82728a8b0cb4036c2a9052501a65128a0280a301b4034817c8057014401545418a821514320406f95f20ae40b8806f08b91846575803501711156517861082ab11540aa813902d5010e1cc8043071d197e2ab856714f915c66be83c907ae15c22ffc5ff0b7605a232ece3b11ea38f22fac5bb0be9196e41086a90f7517d62ff85f48cb301bc21146558eea1de40b34653837e29d2328c3230a8e29f22a6c09307e20e3a12acd9b04aa36620eac54d03aa193c68841d583aa34aa327cd1d1a3e342459f8d068c9b394c0df8e5088431084325ca2515f1191e5798a8b08291916337867502d51496191852514f9087e575821f02c9115657b8455173a106a321c6430c8a059a320c1b3035e2c0a31fca03171e27e20e0caed07e20702192caf9064a140c15c8b650849178e67a83771a4e34a40da8d0706c5113657c86a9144e11320dfc34715e906e60dc81bf048914a654484a688f3283c294446d88f211b46b78d711ace2d146ad44a995ee2a2c18c44a794ee2e6453f4213842612a2101c213094d07be0f7820283d707ac695454d83aa34b2254c5e3095108262f18eea83c708242a681e31c49183e1048e208ac3082470f420b9d52082a210ca3b0ac1095612a8aea866b108457c42b585ba0cd415a4009945a00222c7c3230b1d177e44485de8c0f2bd41f682d10795156644885628a730fb429c44ff8ace13fa172c7710c1e0b92268c40b056e13421e1caf90ab20f0a241cf011e060474303429b88160d0415b829a81372be404b809b09050dde1fd83768c7b0cac1f682b9072d13062608aea8c770cac2d5463984d609842e24637954e29fa31ac85b141a22ca319ca8d14f518c63b98a768c5f3a9c10543018bca0c022d3c901151a1dac2d340f181e22bda316caed01aa2c6c06b43d987b2129a103c1ff040e0b4c0da8d06858b2bb406a8b1d0589179e74982bf8bce3a9415f462b902e1fe22e6c015002603b457545b995ee3b7c7728efb096e0dd40c585b905560f142e682188c4f38ec5ac8e3c862f0c5c77b8ee11dc918962f288d48c3f1ba44fc461b9116285c501461982fe2c640be461795f2125409383828c2b052c0a78164816f02dc5754611835627e2078c693141e0c62075c51f01d603c418d460d9ab60f5c305cd631af107d65758c7103e90d7e1af8af08c1306c40c04009905200222c8caf30f7e16421e4cd7f0792356c6b14597805605922b7c5970ade05aa303c49f1605073e12581788397072c0e78b028c0b023c220458f951a163a301cf0b1d4e3be410586018bc63ba22ffc4a113822be22fec2a306d517ee3bf8aab15010dae1b88b2106d517e615181688b1f17e4152858f15ed17e61ee83708bef))) (q (q (ReplayFast.packedGroup 6 0xd410f4797850210a23cac04901b105f6320817c8f2706b408a81808f23162457a45c18646149c53e45638b82158a062ca2513f1030e06280c30b8728942e144a989522bda31bcaa70c6e2e5c53a478f95ee1024214caf702d20c6c214478d959215aa3c4c0590bca126a3c3c27510da1a323c2c3d30b691c9608a81ad02f514f62ee863081f303e407b80e50e4a2bb2189c34f062609c20f5c1eb1a3a07540ce8cf5167a347a0ddc3890375031e063853c8837106c57b47518ea22bc23afc75f15e11d8616f87608e931d2457544bf920212fa382ca7d175629da201c40315d9015617080548bbf24142ef442f885e1c1216bc0c501ce2a9c16b4783802200340e44781802e004c0e4477d914e384a3bdcaf10286172227dca2109f51de6266817a8eef2be42b282f08eeb0914346406585ba0b842aa82dd0ab61854096401b810e006c03245ad945e16b2260c0eb098110a615184288e072bd42c444478ee62a2c53e4359809a090212acaf104ca0d6204ec449022a111c1b58255013903ae075870301d20c6a260c61109820c6a34dc3d300f60da229ec69b0a791dc613a84248edf069c01081c283432cdc0d0436d87460db2302c07b0c09106e3498a8b083515ae36c856a89333a0c24c83d909560dd40c583c504323c2c77c86010c5e0b1c74b465987e22bd225bca0d06650f6e32c845c855f0f6c2a582a506e10a8657c82af02d101ce57b8169054201ca10bc4c50c5e3bcc57c8ee10c023be457b84b7051a085a2f8c5f115e517be57884cd02d204942f7476d899a069a254c69309511d7e0d68123034d1cc657680dd0e6102de03d80b680bf2be40d681b1099a0ac43af405b95d60f74027403f80b600fc1ca404180be01041ca460b95e2050c30541ef87f62bc46848d1103dd15c66a78d690ae11da615283728ecf285c50a817c83770c740dd476387da0ae402146cd8d9a2bda3b0c88f0d411d7e36282e88ebb3c2c1f2c21907c91d6e50789fa8eb306c401a87128bc32bb406e85e0897b384c25e43e595920f920e8c77f03a11a5627b80710d291d4e122836a8ea306c402682da8e5f2be427682e88e3f15e42bf8b028d83222c50b84d500d119765798a8b08b10826779820915f10abe18d82af08450b165448a7681032bb4114816901020b121a0c8170e3d0a4e1a082928c670b0c245460b8c82069a133c25904cd15be688872e8807100c5c08400811b02640468424894b1dcc319441f894a107a0f7c1b50df501be57c855700dd038e0718404833f353c30581ee81a72bb40cf80d287072be409284950705085e73a86c1098a0afc1058216815735146a780ab15e512067138487090238ec71e865d1c6623ac2b0856f0e9f35e40fb45f7955a17da390c5610e411d363f487e513f11d2e576826507c11d2601d83d501651d1e3bf8aa9037107fe5758c7103fd1d16007800d002215f23a1ce4908251d0644582048e7f162457a473d90b622ca149c2dd052512f671383c709791cee002851c8c0f0f54303468987e21a2239bc7a108b11cce047846883c318743dc418b83160782398c08901ad1cbe37d8d4e8e4f20543b287268e5b07140b4472b8c1e38ca393c69f0f7e1c9a055c37901551a9e3538aec8e4f1ee45bf850e8c1b18340f747259932191464b472383320d8a390ce330deb392425746c38a3a116235dc26b0485156670985588d4f023c06b45c79d063a5a2dcc0490635159e13a82e8839b34740e68d1e8ab308041e386f289131bd468e4209841216e477c828d1e1612dc361447b95ea16220f1c47b03c507760ee81e288fb11ec23e41fb83ba11f20c5c18b03f5104e20984888a8b104c73744af882639b20f5c1eb0d7507560ea86ba83ef364c0fb44179a52171a205c567155e2be213bc82904ed0f862578aec83bf28940ef40cf819e039c1f04129882e04a214ac2950a890ad620582b484bb097457c44d1920a1562196c32d09a1035657680e101a917de35385f68e2b326464b871501d917de31485f681a708a4069403385b200ca0a2c14502820592019c145006512b62568f008e3f1d943fc437d9af20df238ec7d502d50c6657b8a0d10b60c62169c2d306f1085e3008ee51df23bdc7858f070432085a0bdc17d162e05ea0ebc1d70b8d178e2f185c68c5b08a4316471b88121c62352c24b02961a92055c3d71af1029e05580a71605047e08f89288c472bd419583d107950f36125814305e215f2155c1650baa1672145c2b10309032e1f880cb071d085e145821703160f340fd82ab03c110be1f18b0288532bdc2178b2d0851150e31182e484ef2a644098b7504ee150c1534719959218c238bc58d0b0a2a3453b41e983d22bb238ac0050c891c4e27b817f022e0c6234cc69915d904a60a081288e230fc41e5470f812609b406846bf835e1afa297c2091df10d26297894f06911c3643483ae8ddb33d45788d09036a1bb235ec24b0d4517ae2f586bc8e1738bc37947099592108444582048dbb0fc436e4707865603f423446a380761a8a382c32b01fa0e62381c0ef01d516a617085a88dff06ac1f446fd9b2207da0fac1f506c51bee69385c68df3052c09646f784c2090a37ac1a31a3d1bce72286bc8de32a343bc8a768ddf00ec0e741e984da07a2376c36305a51b8601e803b11651b76047838e868b222c1a244ad895a) (ReplayFast.packedGroup 6 0x1afc12980fc86772bc40a184cf059505fe01a817f006a0cec01a8011001e00342be8175028e052450b834c86772bc429d86e310360cec357417f95ee0af45068af1036205d40bf84bb02920d3222dc45b098e27e2126ca1704991dd650b84d506650cde19b86aa82b33bcc23d8e81058e123474b83d90c5e056217cc2a505f11cf673a8e7c8e5b1354392471d95f2102417846fb81e62baa376c1b1009a01aa316caed07e218b2358c20309550a265548288883f071c20f464f8e86189c209412795f21254093842484e3341c13844a98dea12a4313c6271c5d0cee26a833a882f2bb406f879485e7223c2b542cd859a1bec20b864f06c501ce17980728343068457846878d0e2bca34cc11705de05d2343c3d70ce1184e30984248c6f1624142462b8df606d2307c2790c6d0ab61f68011055a13d2302c88f079517ee0d881ad0679158e19585b4851713341458561899a0e9c1d586408a8b0fc457a45259ac61d3a18ac72d15f106660cc86fb082e193c39142718ea6344420b831519ea1c8a108c21104e10b66189837708da157416c44af8bf62baa254ce4b095d11fe72585448827392c209447b9c9215121fdc60f08fd0fde3078e3486f7158423f41eb83d6354a1bcc1eb1aa9002e0f5800a83ab07546a9437783aa3552189c1d50015081e103837885cf081c1bd42df840e3542166c68706ed07de34383fa833306641bb41858d1a06120b0c14302c1029e30a80a6817b02f429240e781ce158a0f7c2df07ed077634c8aec82830cc4302410b8282042a0bcc2cd15d9031e210817881571084189403188f600c468481eb0d0e07bc38e86ed006234240f5868703de1c7405581dd018e2b242b5888f0c45031e0ee8ac9142a1b6417387fd0ee631c40188d0915e22bb464186b10076092c0a1862b0c861e34063889b0e2a1b3425440ab8e7a078c05581f68ddb1bb439e81e3015607da3b2c5dd0e2d07760188d0903d61a1c0f78d550e3a36140ee86fd1a8a15c23aec58d15e91c3e6a285708bc70fc4387427188da09c229dc88b0ba50b6637e81dc806300c423d82c084e309c40ee403180621a1c2f140318062361467a819d03aa1c746aa81dd0dfa35142b8403199ea06740ea80310d0e178c38e8d5503ba1bf46a2857080632bd40188589145e1b8c1f4415b8a762bc2018cac91b0900ae018815b05b200aa3a9c19907f51cf66aa8d5107911cb609783248abb356c1eb855c81bb037403e80ba8e3b002c6aa846c8d9b138c3c9415395da3214072815285ab0b6416a46b3944a0812085c12b02151aae57a85848cf3326433c8c9685ab0f4c16a83698076087a11dc3dd04760da414f82a501e1181e3038af48c431c9411444498c4224ec2244519873e17f20f4caed00ae07a222bcaf507da115a05bc0b715d50ed63b287fb0a310ece1da83b30c8104b61a783ca814f15540968164813f0da41b7809f014d1a5612281690c260e622dcc88f0795129648084a4806700cc0b241a18342070a1fbc88f096d05663008158830b0e5c0c2809508161eba18acaf11a0e0fdc32542718ae21bf20bcc059062a09c2058caed0926125411483f101b202c42dc401d803a00840bc410982120dea091c12315e119be46380688973223c50b84b9066514ae3628422890b1acc57b447f88fe12143138e328567155c337422382ca088c15943638d0e0d8a224c88b0a55110e221844902f51a3e06e80898112036a344c01700221d4a325cd110df5110603d844081332be40b4824505620dc404c82e8866b1dbc19a81a68c270ac4325426395921a3a12bc25704c62c0a304c68915e917ee07e824504a203bc308404f8166013c34a4569904218a42e2455d9ace35f223ace27078e1c2a237c46f08ea070a29dca2f057d14961cf85ed0e590f9e1f3839d0d19146640787f889eb0cac3ba4137853e04da269caf715121b320d4c40b0aba29f2091c123035a06a2202c3e3080900e601c81b102f112d656485fa889b2bc409585030385106656486a0877b12d4355433d87da0cf21b6c40b0a490c06271830086971b8c51389f88603134c2678245007213da15fc30115e10aee19185470e090a7615283bc85270a741494297865613d2036c29700d908fe01c8608845b0c8c2ba42098c5e0afc109820883e709d415c844c839f151c2da416380fa0db20b0c169099a00d40e7415d8ad22be20accef909621d720abc565057504e6575800d002200d434a8610823f0c6c2ff841882272bb42f2811282031dac4458a8b15d604044a6894b129204e40808a8b0f4a058442d822d10b61a4c4cb815d02ae047c0ac86930c2611620acc16b13920d2c1aa41398a2e146409c8a8b0f4a2bac0b0885b0d26265c0b18159007a1a4c09d824b0a6e191a0accb05138a147209cc03d0d26092c29b8458823f05740ab816302721c741aa410195161e940b0885b0d26265c080873d0a76055c0ac813902d6184c08f415990b62a2c34989970f4a056403f8aeb03e60f4c57a41f3849607ca0b0cac3154a2a020acc15d12521e740b08159047d1e9639f888b120a241c23c8af50b191dfe095825c83532bc40d38b1f035118ae3bf862a88572bdc088840d0855188e57a83f10c451e86158839f07251e7e1e985d68d33098434c42c5920a0b120e0caed011e07023cdca8b0e091e66575824b07a6)) (q (ReplayFast.packedGroup 6 0xcac2eb828f035a0454392849b027e0b2c05184e10a0201e20f6c58315f22b240698e13058e398457c828d036a2b247898e750a8e0db479f8d451d3e1b4c1be84a91d023a5c31782130bd2180477087090872126c1e641d184962baa069c7450b0614642da84cd022a034c24d419187a60cac2c1877315920db412584e30e4a15f4351843705e1022657584e30e4a0a9414d83d3065616d434d841102220aaa003c00701122b2457c812f11161f1a076caf90562124c212408982861aac79f80070ee62bd45648aeb07ae31c40fb8cf5059a0ddc2ae8d5b0142092c74f8a8d15f20a34189846d036a3c4c73a874501da384c44586a108fa065477083ad0112192432b8c9919060fa416f87391ac634241f9821b06f60df470d83f70c9e122c1ec85e90c0218bc74b8e81040235140f64089800e2b2405083410ffe0ed457c8af50ee62a34575824b011206fc076888b0d423b840ca8c7103ee0c4c67a82cd06ee11b42ae8e1308fa1d143558f3f07ae356c74f81b5066e197c1a6874d14121ce413e8d090cf20d8c36b8d6307e60dec46782cd06c61b5c6b18af9051a3c4c73a8e27078e1a0c3a181590e16386c1be821b1906196433540ed95d60f5401d80c50d4614dc00281170bb61b0a044c14301422bd457c871b0ee62a342ba819105e2001c5648aeb07ae31c40fb8cf5059a0ddc2ae8d5b04963a7c189846d036a3c4c73a87d10e8a0314076857d075a384c44586a108fa3b843b18e270bca0f1c684848706c60d341f486d7142e358c1f986830e86122c1ec8cf5059a06d41b186d71ac6389c70980591cea3514369837d1c3638bc385847f1d02085c25e81ed190609942a28621011106461a1871882bb1e240d6811501a71d9c2d8400795f21dcc54686eb0dd217742ba871b02922bd457580a11592150c12583890e321d142f983430ae62a74552888b09a2213c13a82e9092a124424786c507de0f8c3208b0309fa230427b800706aa19fa062caeb07aa00ec271804e813b2bac3a28725048a2be401d83dd0d46163c02785b5013a197c158843705d1028656480a10db228541a640a1814205740df8aed00b22b245758af507e20f4c2dc80c515922bac57683f1037e0f4c2dc8aa90292034c57b8585088d034e5648aeb15521dcc2e083ff15da0fc41a5851904ca03640c880d28143028436c8ac9142a222c4fd40a1959202841de80a11d3e32143a98cf503320ddc0da8aed15ea0fc40ae81bf00b22b245758c7103fe03942f183d30dae356c2ae85b907ae358c1f981d102ba2bb40df8af9014201643b98ac91242099406c8aed15d60d3432f8a170b5e050c31041d19cc21a840e8826515d9074620b8c8519ea06640da86d71ac62bb41f88af9069a27e40e887b71e7e049415943bd95ee28341a64033853600ca050c0a102ba1b8c02c8af515da1dcc564814915f206fc1f8867b15ee2a2c32f85af099a099416540a195ea2bb457c815d037e0fc433d86e3029201641de80a104ca2bb2050c0d90596007c26781ad099a0c6c33582b105460b3c2af855108de0284320854b085113e6210861a877b2b243b9805902ba2be457a81490dc62bb40df83f10cf62a2c32f85af099a099416542498cee1c242f742299a8a07b20e8cc850ea633d40cc8377036a1b5c1e4831308da078c39c8d0915f22bdc1468ee1058e3c4c73a821b06fa0fec161848b07b217a4300862f1d2e3a04254877d1c7a09220aec15d15922bd42c281d0832318842108a1704f505760ae8aed15922bac57a83f106560f4c1e5888f0ad505760ae8af70322052420c419195da06441f88af48323057457b841915da2bac564815d15ee1aa457c85330a621dcc545857500b21cc402f86e304ca0b2a0aec1430ee62bb457c8aeb02ba2bd4195819107e20164564822915da2bac02c8af50ee62be40ae832b03220fc433d84cd0dc60994165422984de223c0ca82290f65065657c8725142e0ef427c859883230a8c2d7822d0d1105765758af915da01643b98ac9151a1c6c2ba8af507e20574398819115d62bd43b98aed15f22a342ba871b05e201640ae83f10e6213343718265059506463e883cc82bb2be43b98a8d0e3615d4178862d028a14d4058819503220572316caed07e2023c1f0862d032a16623e8c7250b32108412647cf887a10e434d47cd878e1bd23e5cd5b1ac60f5c1be8d450da51ebe3b987ae8f932aa4223478d8f1a3872100ce130ab2080423f45cb8a0a172c0d8873503c31f040f0409982c6026214ccaeb05aa135c14c81648f8f097c3db89f88f8723244678a028f6f0164210873903411ece576826501b1178e2f18aec8d5f2b2435780c30a79083e10782868e6b0164098873503490b4e641872305a61a1a3d4c327111624343d447b19a2218aa3d7cac90f351ea656482d70b851e363c683ce8e17230c467870a87e70f5c3a7424995ee2be41468ee1119e389c24382c309160f642f486010c5e3a5c74086f50e560df46a286d2842b085412440d195da0fcc068855a8833222c20c40d1806e03421c1c3830541131e46188cf098d1c2e71e870a8f4f086c1be44a99c3612a23cac6d705a50c5657c856506290ffe35583fe8e17389c38544e995da0fc404984e88f271e341be41478292051c06244a987ee12a23c6cd450da51abe512861e898f38f471387208977) (q (ReplayFast.packedGroup 6 0x156a01ecaf90a0610242b9855700de05c431d848f095e15ea015cac90056289401e888b0c7d00f6564802b07fe2aa43b98aeb0286092c02d8aeb0496050c56483ff15521dcc01e834515ed016e3e487470ca62bdc19186c10e4a1d143c28af4807b0cbc56486c10ca21c943a285b507a62bd2015cac9099607dc67a82cd06ee15740da803d058e398401583d71ab60c4c2398e27159239d402d8e13078e14ec23e84871a120b0c1b1848b0dae358c3a786830dea3a0474b8af51d3e0b341b186d71ac60f1c7098e271e2639d46a286d306fa386c71786f30b26082479f858480b72bac1258af90ee62b241ee803b043a016c059809d15ee2a2c273865f15ea0cac0ae84190286205c3fa87e50c8e045c30c84cd099e001415886450b6605e204ec77315922bd457c84e30656051404e403d9592132c57a83d71ab631c40fb831308e62bac7138ac91e2639d467a81b5059a0ddc2ae81430496064457b8ee111160f1c74f80c9190600f400a83b10b9a031416f8e131ac611f4240874f0d061d0c24583d903fe3424275403d95d6050c125802b03222bdc3a28af9063603246418af51d3e0f1c445828d1dc231c40fb8cf5059a0ddc2ae81b503a22a341eb8d5b062611cc713877315923c4c73a865f066e13ac68483630dae358c3a781e3090e00f4575824b0286205c3b983d500761d2406286a30a6e001408b85f1067e1f9c3df87a302a500f670986830e86080401e80e707d206542108587079a03b438e871b02623cfc482815903761bcc20e8e2f0d0a386c38a87a684032be4146824b028606d471383d71ab63c4c73a84f7099a1c7479f81590de638bc3c98e1a83ff0b3416f8d631c26389c73a821b06fa386c71786f308fe3a0410b82290979039e57c8ac90dd21bac1c4853d0bba039c204856683db0d0c1a384a6819300ac57a819115f22bac0a1824b15ee1d1454687731592197c0648013011103264458ac9151a1dcc57c865f15ea050c1258af70e8a03240ca808883a3241c2a1419195ea1dcc20c86e90dd61d920a9c64502f1039601d824b02861b34351843f0799032e35a871281932bd41f88a8d15f21dcc56486e90dc61bac2ee85430e361c642ba83890686017c073833704ea13fc06580c9059500ae0158ac9099500ae0a18191058e39d471383d71ab631c40fb831308e62bac0a98c850c560ddc2ae802b1c2611f41e384871cc20b0c2458aed01ca2be467a82df1ac61d3c34186f51d023a5c57a83f1065617841328417039e3b841018af715da2bac64280e518e207dc0a9862b19ea0b7c6b18af91e2639d414685851e7e17a4300820b0b261bcc7178e1b06fa351417341cf91161dcc5648a8b096e1c243a0865f06be1a520c8cac909962bac5768af503222bdc57c828d1dc2389c1eb8d5b18e207dc189847302a6321431583770aba00ac709847d078e121c0728f131cea33d416f8d630e9e1a0c3a18e9f0b0a3cfc0ac86f31c5e386c1be8d4505cd064657a8ac908321ba4375853d0b0900ae5758aed15ea099457c83f10bc2057457b80b100562bdc1528aeb0496138c215819082ff387471785ea82bb2bac1ea83f115f21dcc5648a8b0656197c0a1824b0b7216bc275824882ab092c01d86cc81130cac1f8866a800f001c0ef808881532c5c129825107da0cac3a8850709e603f42e8868d01520bfc37640a3855a05a2044caeb15ea001c5648089144a186c1a28af71116051c392832b07a6160c050801102c102861e9832b039e16d41918746813302541114089800e2b241ff4079856213d2030c4d909ed001e56480070db2285444589fa8073177417240079592001c57b806115d6092c01c4061941a0d3201ccac9000e2bdc57c8039025e222c102825f0f6d00e65758af500f20f4c19582c71cc207dc67a82cd06ee06d43718d0906c61b5c1e481491592001c57b87731dbe0c4c2368ef3014239d46ad88171ac60fcc0f180a303ee33d41668377036a1b8c68483630dae0f24189846d1ab6358c1f981e30142205c03c82c71cc20524564800715ee1dcc57c8a8b0cbe3b7c7798af500b239d43e583fb0bb60b0c2458a0d0e121f0c2e58e270e561f347408e97040612ac04485270a622be424d8aeb07a60cac5648099036205fc01c81a500c20bd434d82988147384c44582050e120dec161848b0bb6131c05185cb1d0214c474b86b10111028e0a486e300b22be457b8709093628340508817058e398437586e915921dcc545865f1dbe3bcc73a85db098e172c7408e97040612ac0448527013206c40bf8735022e07841a881550d5902267898f3f07ca3a7c30140798dd61ba43b9876515e9001e57a8aeb0ee62b2400380a302920284044800715ea2bac564824b0bca2be42b28aeb07a60cac2c180590e8a01e418d807b1116034c0ae857d05621ddc397843708620e2a051c24b0286028a0c8caeb07a60a6c1b4408995ea001c3b98ac903fe0f5c0fb8cf5059a0ddc2ae8d5b15d62bd400383d306560b1c730831308da06d402c87731cea05243718d0906c61b5c6b183f303c6222c0e88149000e2be457a8aeb00b202240c841d19c260dec161848b03a207b20ffc14315d6092c051414595d60a6c01d82210289028e1e9832b0b062be43a2831b069a285c392857d0b6a1e7c158836d00f61cbc174802f086e05d203cc74507a6) (ReplayFast.packedGroup 6 0x6e419382d70bee1e2c48683890145015e57a8589000e02dc0198aab0ee6205c57c86290f6a1f1457a85a707a62b240508af700ae04fc195858300b5015e56484ca806700cc05b80070ee62b243d487908067028457b8af915ea2bb41e9832b07e200540198057046a1d2c085855a80672bb400380b70b4e2bd4195888b07a618240508af70b062be45558ac90ee63cfc74f8237044a08d40a080c919ea042c01980990dc61c9c40a8515145e0334224873b0f6902667308e27078e0f5c6ad8c850ea60c4c239819906ee1574709847d090e0b0c0da8f1301422bdc57c828d1de62b247708d090e461b5c6b18099009a126473484751c360df46a286d281932b242b540c581d2083a059c0eb0166147a061caf90a060e0a011c2a3004502de57a8584816709443a440ab861e0c1c1e540a989c60be2050ca8b0142001c20c84b50dd21bac13c40a38c860d0201cce130071028657a80070b021eba04ecaab094902666ad83d70a49001e003870281130954044408d835e0944389406f8a720f2a026ce131c4e0f1c3904049863e05a2022c169056214aa01ec24b0e8900e670d8474805735140cf401f9cea007a011c43b08661de200fc4c51d0211ec313847e8037186c39240139c4e1cac3e6400d812a1682003cac909962b240098a2507d22b243b9802b001a004c57a8aeb0036008c1e9832b000e1b8c0a4801f04be00aa00fc123003e06a41b68a8b02c62bdc05180a90e89007e0918af506560fb4564833d009a1d4401a801f0a0e13cc1818311012a024c376868d0df603bc07e840304a61ad4337402387a60cac2fd81b1035a0db40b180a2803f16842fd83110481006e015800d002607a457a8aeb00aa2b241f68773151a06a4512801b068a004a00dcaf711160fa42ef861f01861abc1c4812902de026401c401395d62be4006802b062a2bdc2b282b90a060ff45648af507da17ec2d0809104de0c340f7801b05b5003656484cb001a004c1a28af6802b1c4457a4013801a2b244458147001a2b24575801315ea0cac1e985830d821c94050801102c1004e57a888b001a1614357400d9592132c445804900562be42b28ac915d62bd419583d3002a1a8457b801f001a004c04583a30b06022401e8468803f2b24015801511161a8457b801f15d6092c0a180cc803f2be42b2812f01da10841f4401595d62bd41e9832b11162be401580070dd21bac0a4801f02e6022c1d1866300fa11a413a834f07de0f8c05588d911a208cc4ea802300fa0e8c00a8013001a0f4c1958af90aca04bc3b98ac90b06177429e84db0e3615cc1e183f50a2201bc221402395ee09a4545813706dd007e0a486eb0dc61ba45758af507a60cac445804900562be42b2812f000e1dcc564801f15ee2a2c38487410a1a28ac011825f0055008e0d3876f03860d7c26684cf0366073c04e800505621e84046802301660d3c1f783e3084a02543ef818f01921284201807f09a6065c08d868903ca15040af844680472be42b28011002e0ac43d08695084a0d3c08f84ef10a2190a00fc1490dc62bd4445802b15f2159409780071592097c062801f0842186a00fcaf9025e159406284f10a0210845758725003e004415881450bf1007e575872507a62be426681690afa0b2c0bd8035003e011412982510976044405b802301ce05920a2c4f511ca19d2073c4ed0a69008e18d80eb0a3e008c20240cd832a15f2064c37306de150429e40b395f2159409781a70ede0d7c0d784cd0562109405984f4818b03b43b640b3893a0fbc21740b187c607e4212409d819a19aa024c02b15da024c1368af9025e2b2457a832b07e211a4267804915ee222c3508709057a05240d3404995ea0cac57c802b15da024c1f88469099e15942a68ac9013a13a402480b311161a84058877a8167222c27540b1884211c4126866c813b0cac04983f108d2133c2b2854d04da04bc37181490596069c024850109e211c42358089022a04fc10680fd0a961384384842680df13340d786410a3e14fc10a403d807a24140158007069e205c2b68773159207441c48af90aca04bc19b834d153a1eb43d5840f0806190c20e8685111613f41f48a110842166c119823d11b22d943b8403d959218c457a8584805700ac01e8ac915d62bd417983ed04dd01b657c840d0efd00f6564803d15ea01b457b87c90b0901b6564803d07fe2bac57a83d30ee62aa435b86510b0614640a1824b0b0e1b04392405b8ca2092c0a187450f1e161c3298518807b00ac57c82b9000e1dcc564806d15ea0fb4195805b15ea2bac1e9832b00560274575802b15ea00f4036806e813b160c12581430e8a0fb457c82b90a0614ec137822f05fa0d7c2fc405b95ee2a2c32f839107321d8c04a839f099e222c25b805a80df222c57681d1151a00ac1f6881704962be415c80070ee62b240f6865f09fa18c4192838f0ec624140988125012a0e243dc8587069a27e43de80051422233413f851d0ce6100a036c02b15f20ae428187731592015c1fc826515ea0cac0368817111601bc275406d95d600ac02b83f904ca1a3c57a832b02862be420b83e100da073c57b406d80aa092c57c8503016213b412e85990256161c2ad806d02c901be0d0833b0262061202dcaeb07a60fb42818ac904de0c343b08741029223340d2849b080604ac0b480f3016e))))) (q (q (q (ReplayFast.packedGroup 6 0x1dac3ad80f10e02053423c810306c1027e0f481491e023c0c08e846508ce118c2dd849f094210bc0218161099a096425c81a680db384c1e38193040a1a846848421001607ec24382c300be33d40eb819d06ee157437e804d027e3c04781811d08ca119c2dd849f085e1b1412c876e80bf2bdc5068a8b0ed61a4c36d86d50e020d44081836080332bd402f83c71c262be414680031cc213247898ef30eba389c1eb8d5b000e092c0a181791b0a0eec74f806d19ea1d140ce80ef03f6121c161809f00da0f041dd800309922be43ae888f02f21dac125814315560aec333890d121611540aa80d30046006402b409f9a8a07542ae86fd009a04fc7708439086a1c942b1406d87820eec02f8af900062d943ae876b03ca28547708439087a1f3c1b3807f00d9017e57c80030496050c05e8af5054a138c20683c10baa01ec34d879f086e08fa001caf502f21dac3ae809f15ee1e6c1638e751cc2017c1e38e271c26001c6c283d71ab6132444784b71a12002c0fd84870586122c10284210d420d5c20584e51dbe3c4c7798af9028606d41dd83bf1d3e0f640d6842115ee28340df8a8b0ed61a4c078841b0db61b54380829f02020d440e181030d2a1e7400186b8835b33d40eb819d06ee157437e804d027e14b47808f030c5e16ec34880890966320c066872303161b5c064860d043200e40d6405f95ea05e401d876b0eba027c57b879b06ae102c27281bf0992092c1df805f15ee2a2c44780f10eb60534380839b076e0d8202fc3dd02860bbc17686ef0386017a0f4ccf50286075c0cc84b919061bbc33d828a829333d40ce8179006239840038d8506ee157437e8129058604fc009860d1a8a353a04fcaf5111e1d7404f8149077607a47708e9f1cc20f1c7138e13000e36141eb8d5b19ea067407781fb090e0b0c57c828d09923c4c779817903da0ddc2ae86fd009a0b1c24683d9095603340c580c904323c2c348862f0b8e39a401c860d1a8a353a0f6ccf5059907a657c817906ae28342d8840b02aa16641e6414995ea027c26482c11a123c4c3ae8e9f03d23a7c730809f078e389c70980071b0a0f5c6ad817909920b04684800b03f6121c1618a151e262be43ae888f0ed6050c0da879b06ae08142d88e7508161664163848b0112320c3a98d45029107a677082c7000e39841e38e271c2636141eb8d5b001607ec24382c315f20a3477981b502f207dc0db864b0aba1bf4026848d07b212ac066818b0192086478586910c5e171c73480390c1a35146a7413f9cea0b1c09f41e59d3e39841e38e271c26001c6c283d71ab605e426482c11a12002c0fd84870586285457c828d1e263bcc3ae888f13f61b6c36a81e51cea0b1c24583d9095603340c580c904323c2c348862f0a5a013437e855d1a8a07aa0f2caab04f2199a04fc24b028600ec27182a5013e2bd42648af90eba223c12585790afe0f040c080c0813f1a9427b86bf03662bd41ee857f0782175403d809f0175030615284e307ba03020c0c4e307ba00ec0bc876b0496050c1ab875b08161c0417884d906c2060403f84530475077e5458a0d040a12dc32f85b109361a520e8c4370ac501b657c888f06c216c4380806d05c61d6a0e7c7a50a51030606084c10855070e03e83a306dd06ee3b58aa9066d06e657a8636836f35140ea41b18ed61e6c5558af70cce101c486890b0b7906b63658f0c8353222c50a89070bba0e6c2e78305118a145a0d2c76b07ae356c7098d4f0c1a386c254848d0da60f3c2ac8e690b8e18bc10984ab019a062c06482191e161a442978ee10bce1e6c39e417186560f4c0b8844d051e01ec2ad41a18b12163431f419f95da0fc42f04197856217e20caca8d0c0e16340f64191884228bc19a414983aa157437e868315f20a347798a2f1a120f1c32586f51a9e14b4306862f1c36084c71784ab0de60334734818b1cfa052406441558656160a09fc48b027d048e10c85e70aee3c32080caf9024a128c12e401f9c2639d401c8e1b02aa193c00f81010245063e064818a82eb283442d86e1087e10d40ba417b8d320c620bcc58515e905ce42d8a0d08a6113c370817481e703cc2004171836e0d64122415f9e2608620aec8210b3e168c49e850a82b30ecc27b4155878e11ea0a9c3c70e8505262f38522827f0f6409f407395ee138c03941478a06126a0a2c3b30bf9048e101812281c70c2417e80e2827f14b409141378966047c1468ef082373b9408d41299c4e0f1c2434123895618bc066869103163c2c10c80c8823f1804258411b8c023bea080ce81092d03be18984728017002c23940e7801611b2066cf3f06e9032679f83c4816702cc57540af815e1652022c04515f1030616a8aea817b050c0aa40b789aa0932051c6cf0b59005e00b82ac81430a2457c409d818202f204cca0f0201016e26e841e807b081c019c2cd05bd001e0508af70066001c56481df1116051c01e4007800e02dc564877300660c9c48682d7097e028457b82bb00b6222c2e181470e5a026202dc1df006700cc05b800715920272019c03301422bdc5648af50286092c02d87448067028457a800700661dcc2c48af715ea2b2457c805b0576050c12f888b0ba6026439284f906bd026657a83d30ac62bda02dc4cb0b11015e27682bb06721a6a019c0b715921dcc0038aab0066205c31487b500ae) (ReplayFast.packedGroup 6 0x2542678041119a0c3417e824103be09ac01a80f30dd9000e001803103761d72018c003111628943ae817915520d5c57b86c10ed629f4191824b02862bd438183d30c7e1d1439285628007001c0018af9008a2bdc57a85891e263a7c1eb8d5b006233d40ce80ef1b0a017c70981fb1c4e0f1c243828d1dc21d740bc80390b4e3bcc13783f1007e320c2ae81990dfa1a0c00f860d1a8a353a02fc031008a2bdc0a186bd022e00e4125803b15f22a34001876b15ea0f5429b84590f8a2bd42bc824b028600ec27b81b309c61afc137830107c61c7c2a880ae808b05e401c875d0a521dac491891b0e06011444580071b0a00c467a819d02f200e42d380030eba14a40df8af507a60054641819906ee157437e8e27036a1c0c483876b058a115468487230dae183439582d90252054c2bc826f07c62be42bf8a8d0286092c48f803b019606bc24184cf1e26246c74f865f1de60f5c6ad83c700be05cc072807d0ed1017e76f813f08f61e3423a40458336222c35083530c6a03fc2ee868b0cb901060a1826506be022201fc19d1a8a075201cce61006233d40ce8ef3000605e43b581b5000e361457a8e9f07a600fc57b8edf0eba1e6c2728e75037e0b1c38180151e26320c0cc837705b2157437e81290586122c1ec8039007639840038d85006233d40ce81790ed600fc57b800315161d743cd8af507a613940df80151906066416c83770aba1bf409482c30af209bc1f180ad0e063c4c76f8e9f1de62be41258143036a222c50684b71a121c8c36b860d002604fc7808f0309061afc04682f5130e070c2fa87c1043a197201cc04d111612dc2968d090c5e1c8c34886d7096618340668039031639a40648e7d024500fe57a83d3000e3a7c73083d71ab600c467a819d01de3bcc57c80031c4e05e43b581b51b0a0a342c4888b1e260f1c3ae803f1c2607ec24382c306560b1c1378015069e2bb4641819906ee157437e804d1a8a06943918d0903260574770813e807f050c12580310e8a2bd41e98003007602f427186ef0d7e06cc180832b04de158c15780ad07c60a42018caf51c4e00c470980071b0a05e401f875d039e16240fb82c11a1206d432583770aba1bf434185a7078e389c70980071b0a0f5c6ad8af915ee16240bc82c11a12002c0fd84871e260a347708ef31d3e007c3068d451a9d00c6003824b07aa00fc01d853702f21d740e78af7017a00c40018af90b123c4c1468ee10b4e2a347798e270ed60f5c6ad81b51b0a0cac1e382c1090e34246a2859103d6157437e81f70c96353c306872b02a63a7c00a813f15da320c23d871502fe0f3c3698c7106c900fe3ae81790ed601140208e751cc2000c1e38e2707ae356c0bc800715f216241608d090016361401f8e1303f6121c16182c709160cac789828d07a61d7477981b51d3e005464187530c9606dc2ae86fd009a14b43178213095603340c580c904323c2c29785e71cfa39a401c860d1a8a353a022caf709ca283c381805f06990106001817915f2222c3ae81b107a62be4125826f0af215fc1c3838509820ba201fc58900061d740518d09007e351457c832b1cc20f1c71381790062121c1618007142a222c1468ef3036a361478989fb0e0201043b58361030201fc21c823a80833b840f5855d0dfa398474f8623027e320c00987530ade183201fc88b00061d7457c817903622be413785790afe0f8c1c3838501660ba2001caf502f2000c3ae8aa906ae2bdc360876b14fa0c8c0dd86530496050c1e9803f0006289444781a0807f1d1439285b480331a942ea40038eba223c71381790ed6001c1258143036a361477984c91e26000c54685a700322bdc76f85290f4a0b144838cf508aa2bd474f819d1a12075c1bc82d90aba1bf4094803f000605e43ae801915ee14a43d28a8d049600ec0bd403f9c26193442d86a1141a1a0c09987590eca03fc28b836311c61b5c282860d003d006657a8019078e384c57c828d02f2000c2d38a8d09923c4c779875d111e389c3b583d71ab6001c6c28e9f007e29dc483890508aa16f468481d700160de40fd855d090e1bf4341804102f22a343b58a770496246c0ba40419dc2007c3068d451a9d00fe74f83bf0782001c1dd8019078e384c57c828d02f2000c2d384c91e263bcc3ae888f1c4e1dac1eb8d5b0496050c6c2806d19ea1d140ce80ef03f6121c01f8ee100820ddc2ae86fd0d06007c3068d451a9d010667a82cc807f2a3457c824b040a197c2108599008a00fc02080b480db3a7c0038019078e384c57c828d02f2000c2d384c91e263bcc3ae8e2707ae356c0da8d8501320b047708d09001607dc0fd864b090e0ddc2ae86fd0d06007c3068d451a9d006657a80bd02f2000c2d3875d0496050c1dd85790afe0f041df801902f21d7400181cf0afe15e457c824b018100663a286bd0d4a175400c843b086e01ec1fa4019849600ec0a184f70366138c35f86bd0e8a02f457c817900da102c2a88b5106ae1904164831b00e605842b08451003101b61e683a9010a0e5200cc329059d000e57a81790eba006457b83570816000c3b584e5037e1e6c76f8e6109923c4c7798af9111e389c1eb8d5b000e050c6c285790afe0efc74f806d1d3e0efc2bf857902f21d7400c8af706ae102c001876b09ca06fc3cd8edf09923c4c7798af90286027c57b8a8b111e)) (q (ReplayFast.packedGroup 6 0xa341258ee111160f1c7138ef3016e0afc01b82810f56384c01081bd077e146474f804f0392361404486fd00e601343418d45015200e2063caf50b0a1d74555866680f309c404f85af1905013e11b813900f2013a010c24b025a0cb4312861511ca13dc2cb8021000d00de517874111160b0457b89ff114e14e403a8019006d030e2f2812d0c46011c061831d0b3d027e68382710c96320c06e81c8801b1dac410809f0a1e07c4205800c818b0a0433d866d045a19f2061c151008e06aa02cc3af11a22bb402c83f103b9027e555876b0c52027a045caed0bca20843b587c10226043c30e851308962a9404540c1890a059a04ec3d90026027405ecaf91de60a3405640b58aaa1bda045ca9d0b3500f63388099016a00f201cc08b014a00e204bc617054100e601c80968067022401987810a9e1c5205ac0f90911017606b805d01b1027e07d80f701ea208404f40b39cea0b1c36440b183d6039a057c37901cd026e04d83788153162c04cc7950d0d025e1ec862f01590236046811b1de204dc14680a8811b14bc259808d0316032404b8317013102b6348811f0153023404b818e8147059c18e870c81170b1c045409f8a3a05ac34f87ba813b015c317409b84e21d4c3d840999e1a057a04bcf0b02bd023678980cc8117104c246403380660f22044c6d7079100de01b8af4810b076437c40838746027203ec75d0b8101ce0f1812880db084409440699a3a347c0e681d280c3241c378403183c200c40b5405f8126055a014c61500590096014802480bb025431c40579cea0b1c296405584d6096c07e8184808b0fac36f86e50c1d010e19887328083222c359403f911601a201cc2c70b8d009601284f6806f0f44368403195e21d5c2ec401f954a118200dcaf910d22be451a80a0800f065c0b4400395ea162457a800300721d740bc801b15ee2a2c3b58705011629f42058007028600dc38b81bf0afe15e412f824b0486007c0188a0d0632222c3a08af906661a2c21085c90eca06cc0b683a90d3a155201cc00302862bd400d8af702f200dc3b587170f4a1d745458a7d0816162412f824b15ee222c50684d3040a12dc42d806908421d7c3ac8af902d217fc0978612806f00dc57a807d02f2006c57b8a8b0eba001c001825f0496050c3b5824307a61c142728a7d037e102c04583a303860e4c04185b70aa900de0bc801b15ee2a2c3ae800315ea1dac2c485790afe1c142728a7d037e102c12f8143111628343a084b700d210843af8af9025e17243b781af099a1a5415880b08037006c57a402383560faa00dc01b004600c41e981548047006c011875d037500c63ae81ba8047006c3ae86c1144a001c001825f0496050c121857f0af216243b583d3111601a431f87450e4a05843cf856300fe0c8c2a482bb0ca213f450880230aaa0aa401884f5086e0f8c0be403185520a541df84f48047092c0a1802f0a4213dc08b8641082a11640c3813b054d006e00183150035007e0d780c48037222c011800315f21594097800704be092c0a1824303b615fc2bc832b07a6006c045819f00fa0e8c1c9839504ea0adc1a783e3077e167c05384d7005e031c05d860b00ba03a4057401b80620cac44583c70046000c57c85651c4e0a340978ef3000e097c12581430486076c2c48f130afe15e46a281790ed61d740da8d850e2e241c482891b1d3e11542de8d0903ae33d401b801b03d608446a785711c2613b40ba84870dfa00bc770868309ee007c14582d28063008c001800704be092c0a1824303b616243ae83d306562be42b2812f0afe15e412f824b028600c41e9832b11162be42b2812f0286285412785b10b9203b426c4031803613b4017806109ee0ac428c81af03661524217401b8322006c1e6402382f2008c19583d30b4e160a011c88b02f21dac3ae879b000615fc2bc802302f2169c001824f142a0cac4458af90afe15e43b5875d0061008e2d38af90286092c3a283d306560aec01185630eea1c92011c2bb0286092c3a28031142e1c943cb857d004617f40178158806f2be40a1824b0e8a0c6c1e9812f03b600ec08c80bd09ee02a42be8097065219042a9809b0e5e06342ce4031828616c415d85c9028a1332001c17900062aa401b803115e900de57b83570eb900c60bc80030eba06ec3b58aa90ca629f4191851907a6160c12581430372161c36087248007000c0bc80310eba015c00181790062169c57c8041064a04ac57a805503ce001c15c83ed071e010c1cc8589024a1d74546824b0286129c4838905007e13b401b82430af2060c022858707560e9c01c8266807f00c40bc8a8d0eba129c48280410b4e000c57a83ed15f20ae4192812b00aa079c02186070b120494098876b0496050c06183cd048e00fa02bcaf70a52241c57a819510b6283424285dd0d021cfc3508a0301fe231428b4045942a0e6c1a6404195f200c43ae876b151a197a01fc1a90e8900e626e81888047008c02b40318eba000c57c850302f21dac0a18af5111600c457c875d00062bd41f6826f05fa0c341e9832b0b060ae4125814300722bd400183ed0afe15e413782fd061a0f4c19585830572162415a80550a06050c16081470bf205c4113810b0f3100e63a285f9028e12e4392403195ee1e6c2728357141a06fc20582b908ae0fb43b185a1073212dc3a087c304de) (ReplayFast.packedGroup 6 0xad41258a2f07d209bc373802501760b8403d803680272bd4002802100062bc43ae858907a60fb41958605096e2bdc2c180290056092c57c82b90afe15e41ed84230b5604d4150848f01d603f42f687c5006a004c143402b80562bd400283ed061609ba015caf500062bc43ae858907a600141f6832b0c0a12dc57b802104962be42bf857900662bb42d4876b005610342768775057601ec34d8141011e09bc14b85d10876089c11880d105f60e8401380d500b60202015caf5000a000c578875d0b120f4c1f6832b0c0a12dc57b80331556008457685a90b062be415a824b057215fc2bc84c300560e041c6828f00f618540b2803709ba038406a80d7044e096c025810d0e3e0124003403795ee059408880270cc900ce57a800315e21d742c483d3000a0fb41958605096e2bdc0108af9057200dc5b2840d0eea00cc555826f0ad2156c098807b084a0e042e8403795ea0cac1e9800315e21d742c4800507da181425b8af70b06092c57c857f0af200a45558569026209740758611063500ce57c82b507a6092c15c856500ea029c09380650c2a148401681d080532be415a8565010a01d405380970ab600a2018c2710a360f5c1be8c71021100ae5768af5000a0fb457c82b90afe15e41ed845d08460a8409880eb00960172010c00315ea16241608af0802708ac27b400595ea16243ae800315e2222c0098005120e241422a400580062bc43ae8af50b121614009802b1cea001401d8e13005e28bc3a08ee115ee0f1c7138af91a0e398416380310dc6361474f8037190600cc03a80208067356c1eb800b03f6121c31983d9017a18bc296804d0dfa15746a281ea80632bd42c4875d00062bc4517888b13f100ae517890b121a1bfa002c01315ea000c5788005120e1d742c4890511161152002caf50b0a004c0df858900062bc4160824b0eba28bc3a08ee115ee0f1c57c83d30b0600cc37386e30dca1b7c6c282791cea3a7c015800315ea2be42c2858915e20b041258cf5033a004c0df83d300661b7c37282791cc21b9c3ae8a2f0e822bdc27b86e31b0a3a7c1eb80051a0e002c0578d5b0aca01e2002c76b1cea0b1c77083c71c4e341c002800315e200cc36f8af500261b9c2c4875d145e1d0457b81bf07a6160c160824b15f2138c038882101860064175807b000e009405d40059c2620840fd84870c660f6405e862f0a5a013437e80390c96027c03c8d1f0a9e00142b28729006100ae5768c85002a00dc2718071005500e61bc870e806f384c1638e611c4e341c138809b015e07ec243863307b202f4317852d009a1bf46a2857080672bd42c4875d00062bc451783e880572bb435280190056089c0a0402b8baa0bac0e0800680272bd43b580130e2d00861f8808500bd004e57a85850b12000c57882c1005600ec7098d070042321413880af19ea1c8c04d80c71cea1d7451787411dc22bdc44583c71c4e15fc2bc8e61058e27e43718d85002607ec1d0839d090e01a431980890dfa013402b8203017a3a7c317402b95ea1dac38b8af50b12000c57882c104961d74517874115ee15fc2bc802b0dce1b8c27b8d850026020c2f680fd038e0912015caf500061624578875d145e222c4fc40139cc2031c1638af50656000c68385850b122bc40108c85013609c457683f11cea0f5c3ae8a2f0e823b8457b8af908d2024c6a28d5b0aba01b428d86fd0c6619c40098057040602f474f862e80432bd43b58717018e2bd4195800315e228bc3b585890eba1d0457b888b15f2008401d802f006627e426f84ed0a1200ac0b7869b0dba1bfc13a80ce80672bd42c4800315e2008401d80350eba28bc3a08af7018e0cac1e985830ed6222c57c803300560fc40628a17140500ce57b831b15e2208405b82bf05021e5c13985d7064606f408b807f0e6d00ae0018af10dc636147098af50b121d742c28a2f0e822bdc0638e61058e39d477083c71c4e341c641827101363a7c05781fb090e18cc1ec80bd0c5e14b402686fd1a8a15c2010caf50b121d740018af1145e1d0457b832b07a6160c3b582c10496222c2bf85790042116c26f861b09ee1464038817702d210ec2f683708043031c57a832b0ed616240018af10582092c3ae8a2f0e822bdc57c857f0af200841f8802b0dce13dc0198469017e02e2015c76b145e1d0457b80b70cee0312010caf50b121d742c2800315e228bc3a08af7018e39841638e7507ae0b0467a819d1dc20f1c7138d07190609c404d80211ab6157401b86e31b0a3a7c16c86fd090e18cc1ec80bd0c5e14b40158012806f008457a85890eba16140018af1145e1d0457b832b07a6160c2f2801f10421dac160824b111627fc22f8a09142200dc73080c71cea0b1c1e38e270042000c641827115ea16142c48af1058233d40ce82371b0a0b6424386331a0e026c2ae86fd029e052c3ae8a2f0e822bdc1e9824b1dc22be474f83d9017a18bc296804d0536087a01bc4f70eaa068c1d2894f011500ce57b80830bda03f426e80c48043000c6838af50b0a162457882c119ea320c391809b04e21d74517874115ee031c19583d30b0639841638e7507ae3b8401086e31b0a3a7c63880331a8a1bf4036803d0c660272010c0c700ea2bd42c2858900062bc41608af90eba28bc3a08af7010a341c13880af19ea1c8c04d832b07a6160c73088210ed6))) (q (q (ReplayFast.packedGroup 5 0x341c73083d3058e01d400c8e13000e00443c18035003a009404f8d4506f208442b884870dfa18cc02683d900ae18bc04680b3014a162c04c872319060fc4049826101b5001e57a85850b120014142800315e21d741f586e70496010401f8a270c360084445804515ee0f4c03a80190b0639841318d8502d209141518d45000e0efc27a878705620282003cee11d3e39d416383c71c4e384c68380b103f6121c31983d903d62bdc25683d315e200541e58c830a7209c447285710dfa013402b862f015a3bc417b800680432bdc08a827300ee1d9a00cc8a7003201ba009c5850b121d7403086ff120a1c5a006caf7141a12dc42d8893112201840604005804200340028af915ea000c578875d0b120f4c1f6832b0c0a12dc57b82b5145e003a006caf500062bc43ae858907a600141f6832b0c0a12dc57b800d15f20ae43ba876b066e16941ae835b085a0912006caf5000a0fb4006830b04dd003e01a83d304961dd41f486e7004a009c00e80bb022201ec334400d80562bd40018af10eba16241e9800507da0cac30284b715ee2be40068333002600cc57a800500062bc43ae858907a60fb41958605096e2bdc3b5802b15f200a457a80050042000c578875d0b120f4c1f6832b0c0a12dc57b800d0eea20841998af916ca00ac2c1824b05720454290866100f61744007837f04962bc4212813100a21b9c0ad40298ac609141b6863a80272bb42d484ed0086023c0a0839f001e089c34b400f822a092c2bf8579088208c43b381c5038e1c1a006c02b15ea0cac1e9800315e21d742c4800507da181425b8af70b062be415a802104960ae42bf85790ed600dc0018d0715ea0014010858515e21d742c483d307da0cac30284b715ee160c01483d71ab6002c3b58af90572130c0158e751dc20b1c7308cf5033a15fc2bc800d1042004c20585130912192c1bc855d007a003c01a87150072078c13782d1061a0bf474f8e1306f618cc1ec80bd0c5e14b425480311906037c03585ed01c6072a018cd5b1a8a00c201ecaf5000a000c578875d0b120f4c1f6832b0c0a12dc57b858300522084009840b15f200ac18d825d0262171404a863d048a0a0450b8a2f140500de57685a9007a012c06f80d90d4e08ac1138165006e111426e813100a900f657685a915ee0cac1e9858315f20ae426182b504960fb418d825d026200f42eb824500f6061430a816504d620540318242807b04c45768af705720a0409084dd01c201540294039833a192c1bc855d07ae356c3a781f50d8d00ce57a832b07a6000c578875d0b1200141f68605096e2bdc2c1802115f20f4c1f6832b0c0a12dc57b8775006a) (ReplayFast.packedGroup 4 0x403085df0045000657a858900062bc40028a270eba186c003828504960fac37380010afe15e40048035004e13dc21b800c801300143ae8af50b12000c5788585008a0fac1428263144e222c003803f0002002404383bf0026284427d861b04961b94373801100ea092c0538477005e01c427a40118036008c32a8107002200bc05a8aed1552007c1a4865a80272bd42c280050eba2aa4333401187a601c40e88176801b10ec2f6836a80132bd41e9875d0b0a1624002803f1422222c27d800315e20fac36f86e5144e09bc00a834f0a722bb402c870d11be1794051865500122bc457685e504ee269c15383df027a0c8408284008013199c53e8009008e204c1dc400795ea16243ae800315e20014513874115ed000657a832b15ea1614002800315e2289c2c4875d050a011413183eb0dce1b9436f824b000e0fb4008800d00c2004c2ee86ff0d0216fc11c800109a21dd4121840b04ea0e3c04881fd088a156c0b2802f005a01c419e401187da1624142824b0eba0fac3738a2707a6005c302820504f62bdc50b82930b0600840078168800f000c578800515ea16142c4875d144e001c03085df0dfd001e0018af115ea161400285890eba011474f80411dc22bdc513861b007e222c1e38e27050a33d40ce824b07d61b9c1318d851cea)) (q (ReplayFast.packedGroup 3 0xf2c13d877505c20b740078169022a00843b381c5038e03f4147839700f6025403386bb0505001e37e83d302c62bdc14b82c7049639d47708e611c4e01cc1e3803f0c3618cc1ec8007006a13dc6a285ed0a360a743388e13009a162c02b80a50c5e02cc04640079dc22bdc73084ad02d201c408a803b005e1d9c02681c5038e015c07e862f051e02b403d86611de1000657a832b15ea16243ae858500062bc4002804500020fb4003828507d61b9c1318a270af20f4c302827b07da0f4c302807504960f2c05582e105ba156c34683e70aaa003c08883a1048a090c3b381c704ad000657a8585000a16243ae800315e2) (q (ReplayFast.packedGroup 1 0x46ad83d70ed606ec554800b0ca60d5c03e83d315ee3a7c142804504c60fac67a8d850dce092c0ce829702c6072432583790aba001c1f681f30b72) (ReplayFast.packedGroup 0 0x15e62bac0018af11a0e2bd43ae85850b1215e42bf8005144e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808040400a00000800000100000000800000000a000000810200004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808040400a00000800000100000000800000000a000000810200004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808040400a00000800000100000000800000000a000000810200004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 45, 52, 59, 85, 87, 123, 156, 183, 205, 207, 218, 226, 235, 243] 0x808040400a00000800000100000000800000000a000000810200004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
