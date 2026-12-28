import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1822fc5b89f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11f88e))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ba2744d81d) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ae354698c3)) (.fork (leaf 0x20220438861) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1de2bc5382f) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1d636c678cb)) (.fork (leaf 0xde1ac2782f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ba36c6985b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d61ec3686b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e23b4758e5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x13e2444788b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xf61cc1d833)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1de33c6588f)) (.fork (leaf 0xf21dc39867) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023fc78881)) (.fork (leaf 0x1d62ec568ab) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1b22844c889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xb5563234)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 1 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x18e31461883)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xcd593242))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1f63bc7586b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba3646a895)) (.fork (leaf 0x15623c45883) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1ba3344684d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1722a453889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1a233c668cb)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b232462889)) (.fork (leaf 0xda1ac2682d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x10a13d) (leaf 0x1e23bc758af)) (.fork (leaf 0x14227448821) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x16224447889) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xde1ac33863)) (.fork (leaf 0x1ea2d452895) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1c2344678cd)) (.fork (leaf 0xf61cc3583b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x6a054)) (.fork (leaf 0x17a2b44682d) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d2394718a5)) (.fork (leaf 0x17627c4d88b) (leaf 0x13b846))) (.fork (.fork (leaf 0xd619431843) (leaf 0x11d80a)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xde1a433827) (leaf 0x120890))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f63b4758ab)) (.fork (leaf 0x17a2844e81d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x15224444809) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x19a32c4684d)) (.fork (leaf 0x1021c436869) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023e47a8d9)) (.fork (leaf 0x16e2bc548a7) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f636c6585b)) (.fork (leaf 0x1aa2744c895) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1de3ac578ab)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d61ec3582b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1c22844f899) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x19e2bc4788b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xbe16c2784b)) (.fork (leaf 0x1722d4598a5) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021e43b869) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x20238460881)) (.fork (leaf 0x1d62ec558a3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1762744d893) (leaf 0x13a844))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xb956b236)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x19a324628c3)) (.fork (leaf 0xd219c32829) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f63ac5586b)) (.fork (leaf 0x13e26c4781f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19a2b44688b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xee19c1b827)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1de344678c7)) (.fork (leaf 0xf21d439855) (leaf 0x1298a2))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023f47d8bd)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba3546685d)) (.fork (leaf 0x13225c4a889) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xb155b2b4)) (leaf 0x1f22e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x19e3346584b)) (.fork (leaf 0xe21bc3584f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023c4748d1)) (.fork (leaf 0x1662ac51883) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23646b899)) (.fork (leaf 0x340580a012223846010) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1da3345688d)) (.fork (leaf 0x17e2e45b897) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c234467851)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x11620c05803)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1422744d88d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x11e88c)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc758730c))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1422744a81d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1b635469893)) (.fork (leaf 0x14624c41803) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d636c6588b)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee35c5b877)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f637c6d85b)) (.fork (leaf 0x16a2744a893) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1822844f89d) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1ee3646b897)) (.fork (leaf 0x19e27c4888f) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xea1942a845)) (.fork (leaf 0x1762d459893) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x19e31c4784f)) (.fork (leaf 0x1ee1dc39867) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023e478881)) (.fork (leaf 0x1762bc5588b) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1be35c6789f)) (.fork (leaf 0x13e2744d88b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x11b806)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1a632c61883)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xcf597242))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1f63ac718ab)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b23544a855)) (.fork (leaf 0x15a2444688b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xda19416825)) (.fork (leaf 0x1e22c457891) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x102145) (leaf 0x110a1f)) (.fork (leaf 0x1722c454889) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1c23746a89d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1378be))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1b235c6a8d3)) (leaf 0x1f22e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x19e334658c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1de3ac678af)) (.fork (leaf 0x16629451883) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1a224446889) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x2023f44087d)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1c2344678c9)) (.fork (leaf 0x1f61ec3585b) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2402803004003004)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ea39471865)) (.fork (leaf 0x1b627c4d81b) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xc05792f0)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(conC h 7 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 4 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x2023045f8b1)) (.fork (leaf 0xee1bc33847) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1de3ac718ab)) (.fork (leaf 0x17a2744681d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1aa34c62895)) (.fork (leaf 0x1922a444809) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xba16c0e81b)) (.fork (leaf 0x1622bc56891) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1da3446684d)) (.fork (leaf 0xf61d439853) (leaf 0x128820))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1101a7) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1ba354668c5)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x19231c62889)) (.fork (leaf 0xfa1b435865) (leaf 0x12581a))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1c22844e899) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x133836))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xea1cc2a853)) (.fork (leaf 0x17a2e45a895) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfa1ec3583b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x87)) (.fork (leaf 0x17a2c45688d) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1d6394718c3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x125643484))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xbc5712e0)) (leaf 0x1f62ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d21c434865) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19a2b44e88d) (leaf 0x105603262))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1622b41882d)) (.fork (leaf 0x1e22c456891) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1be3446784f)) (.fork (leaf 0x1ea1d439865) (leaf 0xeadce252))) (.fork (.fork (leaf 0x101147) (leaf 0x2023fc7d8df)) (.fork (leaf 0x15e2b45582b) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1422644a889) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xb355f2bc)) (leaf 0x17a2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b63346588b)) (.fork (leaf 0xfe1bc35867) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c23646a899)) (.fork (leaf 0x1a625449883) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722dc53837) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021fc2f83f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x12222408809)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1da39462865)) (.fork (leaf 0x1ba2744d895) (leaf 0x12d653278))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xc3d802fe)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1de3b4758e3)) (.fork (leaf 0x17a2844e895) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ae35469853)) (.fork (leaf 0x14622c41803) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xda1341680d)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d633c6588b)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12789e))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x16a2644a893) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d61bc35863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14227c4e899) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x19e2444788b) (leaf 0x132834))) (.fork (.fork (leaf 0xe615429813) (leaf 0x20230440841)) (.fork (leaf 0x16e2d459833) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1de33c6388f)) (.fork (leaf 0xfe1dc39867) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023fc60881)) (.fork (leaf 0x1762bc558a3) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1be36c6789f)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1398c2))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xb6565234)) (leaf 0x17e2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 1 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1c631461883)) (.fork (leaf 0x398370680ce18823026) (leaf 0xce595242))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1b235462855)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1422741081d)) (.fork (leaf 0x1822c457891) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x10d1fb)) (.fork (leaf 0x1622a452889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x16e27c4b893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1de3ac678cb)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d236464889)) (.fork (leaf 0xe21b43282d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1c22844e821) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b235c6a899)) (.fork (leaf 0x14224446889) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2023c440871)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1a233c66891)) (.fork (leaf 0x1f61ec3985b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2102202402803004)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15b6af55c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1da39471865)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x128649276))) (.fork (.fork (leaf 0xe619431843) (leaf 0xbf57723a)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(bitC h 60 1 0 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 4 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xee1a433827) (leaf 0xca58d240))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1da3ac6586b)) (.fork (leaf 0x13a2544681d) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ba35469855)) (.fork (leaf 0x15226444809) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x4207c0e81b)) (.fork (leaf 0x1622bc568a9) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1da374688cd)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023e46c8b9)) (.fork (leaf 0x16e2bc53827) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x115623444))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1722dc5a8b3)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ae31c61847)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x17a0f41d82d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1c22844f891) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x19e27c4780f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1ec3985b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd613425843) (leaf 0x85)) (.fork (leaf 0x1622b45288d) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x202384688a1)) (.fork (leaf 0x1762744d88b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xba56d236)) (leaf 0x1f62ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 94] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21a433829) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x17e27c4781f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x19a2744888d) (leaf 0x131832))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1822c456891) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1a233c6384f)) (.fork (leaf 0xfa1d439855) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15e2b45588b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fa3746689d)) (.fork (leaf 0x1722644b889) (leaf 0x138840))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xb255d2b8)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d6334658c3)) (.fork (leaf 0xe21bc3382f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15a2a4528a3) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b235c4c859)) (.fork (leaf 0x13625449883) (leaf 0x110619430))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17e2e45b837) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233c48851)) (.fork (leaf 0x1021fc3b83f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x14620c11803)) (.fork (leaf 0x1622bc4782f) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ea3b472865)) (.fork (leaf 0x1422744d81d) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xc357f23c)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17e2ec5783f)) (.fork (leaf 0xee1bc34867) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1ba2844e88d) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b635c69893)) (.fork (leaf 0x18628c41803) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xba1540e815)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1da374668cb)) (.fork (leaf 0x1021c43786d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023e47b8f5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f636c6985b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x114621440))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x10f1c5)) (.fork (leaf 0x1d61ac3184b) (leaf 0x124898))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x14227c4e821) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1be35c69897)) (.fork (leaf 0x15e27c4788b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x19e31c27847)) (.fork (leaf 0x1762dc598a3) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1be33c4784f)) (.fork (leaf 0x106a0b) (leaf 0x12b826))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023c470881)) (.fork (leaf 0x1d62bc5588b) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x10615f) (leaf 0xb8569236)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [35, 39, 99, 103] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1c634c61883)) (.fork (leaf 0xf21a433865) (leaf 0x122894))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1d638c6586b)) (.fork (leaf 0x17e2844f88f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ea35462855)) (.fork (leaf 0x15a2744688b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e22c457831) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1d22e454889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ae27c4b817) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1da3ac728e3)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1d633c668cb)) (.fork (leaf 0xfa1b42682d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023c4778d1)) (.fork (leaf 0x15629c51883) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c23646b859)) (.fork (leaf 0x1a228448889) (leaf 0x134838))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x17a2b44e88d)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1a233c64851)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x10614b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ca38c62865)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xc157b2f4)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2023045e8a1)) (.fork (leaf 0xee19c23827) (leaf 0x121812))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f63bc758cb)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ea35469855)) (.fork (leaf 0x13623445883) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1622bc56831) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da3346284d)) (.fork (leaf 0xee1cc29833) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fe3ec758db)) (.fork (leaf 0x15229c52889) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1ae2644b893) (leaf 0x11762726c))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1ea3946a8c5)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b232463889)) (.fork (leaf 0xda1ac3282d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1822844e891) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x12223c46889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x20238440861)) (.fork (leaf 0x1722d452895) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x5602c)) (.fork (leaf 0x15a2944682d) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x17627c4d893) (leaf 0x126645274))) (.fork (.fork (leaf 0xce19431823) (leaf 0xbd5732e4)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 3 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d21e434865) (leaf 0x123896))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b235c698c7)) (.fork (leaf 0x19a2744680d) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1e22c456831) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1a233c4784f)) (.fork (leaf 0xfa1d432855) (leaf 0x12a824))) (.fork (.fork (leaf 0x107147) (leaf 0x2023fc778df)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1b22644a889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xb4561234)) (leaf 0x17a2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1b633c658c3)) (.fork (leaf 0xde1ac3382f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b23544c859)) (.fork (leaf 0x16626c49883) (leaf 0x11161b434))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ee2e45b837) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1e234466891)) (.fork (leaf 0x2022043c861) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x15222414809)) (.fork (leaf 0x1de2bc5388f) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ca31452865)) (.fork (leaf 0x13a26c4681d) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xc4d82302)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 5 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1822fc5789f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc658523e))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1422744a88d) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1ae35469893)) (.fork (leaf 0x12622c41803) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x13a2340e80d)) (.fork (leaf 0x17e2bc4782f) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1b633c6588b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12781e))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f63746d85b)) (.fork (leaf 0x13a2644a893) (leaf 0x1358ba))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d61b43584b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1be3646b897)) (.fork (leaf 0x15e2444788b) (leaf 0x107607262))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1722dc1c837)) (.fork (leaf 0x16e2d459893) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x19e32c4784f)) (.fork (leaf 0xf21dc39837) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023fc70881)) (.fork (leaf 0x1d62b45588b) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1b22e44c889) (leaf 0x139842))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xb5d64234)) (leaf 0x17e2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 1 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a631461883)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1de3ac658ab)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1b235462895)) (.fork (leaf 0x15626c45883) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xf616c1d81b)) (.fork (leaf 0x1622bc54831) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3f43f87e0fb1e43685d07a)) (.fork (leaf 0x1d22a453889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11862926c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1da3ac668cb)) (leaf 0x1822e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1b234464889)) (.fork (leaf 0xe21b43284d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1e23bc678af)) (.fork (leaf 0x1822844e821) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1a224447889) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xee1cc33863)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e2344678cd)) (.fork (leaf 0xf61cc2d83b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x79072)) (.fork (leaf 0x1da2f45682d) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d239471865)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd619431823) (leaf 0x11d88a)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 125 [126, 127, 121, 109, 93, 61] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17e2dc5783f)) (.fork (leaf 0xee1a433847) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1f63b47586b)) (.fork (leaf 0x1ba2844e81d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba35469895)) (.fork (leaf 0x19224444809) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1a23346284d)) (.fork (leaf 0x1021c434831) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023e4748d9)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1f63ac5d8ab)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d61ac2582b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1822844f891) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb215422815) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021e43a869) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb613425843) (leaf 0x5)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2023846e8d9)) (.fork (leaf 0x1b62744d893) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xb9d6c236)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d21a433865) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1d632c5586b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x15a2744888d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x620bc1682b)) (.fork (leaf 0x1622b454831) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1a233c6388f)) (.fork (leaf 0xfa1d439865) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1762bc568ab) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1422644b889) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xb1d5c2b6)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b6334658c3)) (.fork (leaf 0xe21bc3384f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023c4688b1)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f23646b859)) (.fork (leaf 0x12e25449883) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e234467851)) (.fork (leaf 0x1021fc3b85f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x12620c09803)) (.fork (leaf 0x17e2c45788f) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ea3a472865)) (.fork (leaf 0x17a2844e89b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xc2d7e23c)) (leaf 0x17a2d45683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1de3b47586b)) (.fork (leaf 0x17a2844e88d) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b635c698c3)) (.fork (leaf 0x18624c41803) (leaf 0x12f82e))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xde13c1780f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x19a32c6284d)) (.fork (leaf 0x108a0f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x112a23)) (.fork (leaf 0x10f1a5) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1aa2744a893) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x10e1c5)) (.fork (leaf 0x1d61bc3582b) (leaf 0x124818))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1c22844f89d) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xde19c27847)) (.fork (leaf 0x16a2cc51833) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1de37c6788f)) (.fork (leaf 0xfe1dc33837) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023e470881)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1be35c6785f)) (.fork (leaf 0x17627c4e89b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xb7d68236)) (leaf 0x1f62fc5d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(conC h 8 (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1c632c61883)) (.fork (leaf 0xe21a433865) (leaf 0x122814))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1f63ac7186b)) (.fork (leaf 0x14227c4d897) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ba3544a855)) (.fork (leaf 0x19a2444688b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x15a29416825)) (.fork (leaf 0x1622bc48831) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1d22c454889) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1c23746689d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1be36c6b8d3)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1b633c668cb)) (.fork (leaf 0xda1942682d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1de33c5786f)) (.fork (leaf 0x1c629451883) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c23646b899)) (.fork (leaf 0x16228448889) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x2023fc4087f)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1e2344678c9)) (.fork (leaf 0x1f61ec3583b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x640a813024043084)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xc0d7a2f2)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 4 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x2023045f8a1)) (.fork (leaf 0xee1bc33827) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1aa34c62855)) (.fork (leaf 0x11e23445883) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1da3346288d)) (.fork (leaf 0xea1cc29833) (leaf 0x1288a0))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1111a7) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x16e2644b893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1da394668c5)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1a232463889)) (.fork (leaf 0xda1ac3284d) (leaf 0x12589a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1da394668ad)) (.fork (leaf 0x1422744c821) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x11218f) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xf61cc2d853)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12c828))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x4f01e)) (.fork (leaf 0x1da2c45688d) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d6394718a3)) (.fork (leaf 0x1b62744d81b) (leaf 0x125e44274))) (.fork (.fork (leaf 0xce19431843) (leaf 0xbcd722e2)) (leaf 0x1f62ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x19a31461845)) (.fork (leaf 0xf21a432849) (leaf 0x123816))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x15a2744680d) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1622bc1882f)) (.fork (leaf 0x1622b448831) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1de3446788f)) (.fork (leaf 0x1ea1d439855) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x105147) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762b4558a3) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1722644a889) (leaf 0x11e635270))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x11a804)) (leaf 0x17a2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d63346588b)) (.fork (leaf 0xde1ac3384f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b235464859)) (.fork (leaf 0x13625c49883) (leaf 0x11161b268))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x1ba3544e895)) (.fork (leaf 0x1722dc4b837) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1c234466891)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1322240c809)) (.fork (leaf 0x17e2bc5382f) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ea39462865)) (.fork (leaf 0x13a26c4a81d) (leaf 0x12de54278))) (.fork (.fork (leaf 0xd219422825) (leaf 0xc4581300)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc758723e))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1ba2844e895) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1b6354698c3)) (.fork (leaf 0x18622c41803) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d636c658c3)) (.fork (leaf 0xde19c2782f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16a2b452825) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f637c6d89b)) (.fork (leaf 0x1aa2644a893) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1ee2dc53837) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1aa33462845)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x14227c4e891) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b235c63897)) (.fork (leaf 0x15e27c4888f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xda19426845)) (.fork (leaf 0x1762d4598a3) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1de33c6384f)) (.fork (leaf 0xee1cc33837) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023f478881)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x13e2744d893) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xb6d66234)) (leaf 0x1f62fc5d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 1 7 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c631c61883)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xced96242))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1f63ac718cb)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ea3646a855)) (.fork (leaf 0x13a2444688b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x14227c1081f)) (.fork (leaf 0x1822c457831) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x10ea1b)) (.fork (leaf 0x1722a452889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13783e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1f63ac6d8cb)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1b43284d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x14e29451883) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b235c6a859)) (.fork (leaf 0x16224446889) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023e440879)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1a233c66851)) (.fork (leaf 0xf61ac2d83b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x610a212422843084)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ea394718c5)) (.fork (leaf 0x17627c4d81b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe619431823) (leaf 0xbfd782ee)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 4 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xd219c23827) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ea354698c5)) (.fork (leaf 0x19226444809) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1822c4578ad) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ba3446684d)) (.fork (leaf 0xee1d439833) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x16a2744a815) (leaf 0x13683c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x17e2ec5b8b3)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ae33c63847)) (.fork (leaf 0xe21b435865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1822844e899) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19e2bc4780f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xba16c2a853)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1ec3983b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x7)) (.fork (leaf 0x1622b45282d) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1b62744d88b) (leaf 0x125643274))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xbbd702de)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1aa334628c3)) (.fork (leaf 0xe21a432829) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x19a2b44888d) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1822c456831) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1be3446788f)) (.fork (leaf 0xea1cc32855) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1b22644b889) (leaf 0x1388c0))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xb2d5e2ba)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d636c668cb)) (.fork (leaf 0xe21bc2782f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1c23646a8c9)) (.fork (leaf 0x16625449883) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1de33c5788f)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021fc3785f) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x18620c21803)) (.fork (leaf 0x15e2ac5382f) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1da394628a5)) (.fork (leaf 0x17a2744d895) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xc357f2fc)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17e2dc5789f)) (.fork (leaf 0xde1a433847) (leaf 0x120810))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1422744681d) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b635c69853)) (.fork (leaf 0x13224444809) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x13a2540e815)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ba3346584d)) (.fork (leaf 0x1021c437869) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023e47b8d9)) (.fork (leaf 0x16e2a4538a3) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x16a2744c895) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1622bc568ab)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ae324638c3)) (.fork (leaf 0x1d61ac3182b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1822844f899) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee35c698c7)) (.fork (leaf 0x19e27c4788b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xba16c2684b)) (.fork (leaf 0x1762dc59893) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1de33c4784f)) (.fork (leaf 0x1021e43b875) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023c460881)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1be35c4f85f)) (.fork (leaf 0x13e2744d81b) (leaf 0x12363f272))) (.fork (.fork (leaf 0x10aa13) (leaf 0xb8d6a236)) (leaf 0x1f62ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xd219c32849) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f63ac6586b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19a2744688b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xde19c17827)) (.fork (leaf 0x1822c4568a9) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf21d439865) (leaf 0x129822))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023f47d8dd)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xb0d5a2b2)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x19e3346588b)) (.fork (leaf 0xe21bc35867) (leaf 0x12681c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023c4778b1)) (.fork (leaf 0x1c629c51883) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b235c64859)) (.fork (leaf 0x1a22c448889) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1c234467891)) (.fork (leaf 0x102a03) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xa213425845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ca38c52865)) (.fork (leaf 0x1422744d895) (leaf 0x13c848))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x11e80c)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x202304588a1)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x121892))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1f63bc758ab)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1aa34c4a855)) (.fork (leaf 0x13623c45883) (leaf 0x130830))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1822c4578a9) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x19a3144684d)) (.fork (leaf 0xe618c29833) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1622a453889) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16e27c4c897) (leaf 0x11762744c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1be35c678c7)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a232462889)) (.fork (leaf 0xfa1b43582d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1c22844e891) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1c23646b8d5)) (.fork (leaf 0x14224447889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xea1cc32863)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1a233c668c9)) (.fork (leaf 0xf61cc3585b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x5702e)) (.fork (leaf 0x1da2b45282d) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x10f1e3)) (.fork (leaf 0x1b627c4d893) (leaf 0x126e46274))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xbdd742e6)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(bitC h 48 1 1 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 3 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d61bc3686b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x19a2b44680d) (leaf 0x106605262))) (.fork (.fork (leaf 0xb615429813) (leaf 0xee1cc1b833)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x19e32c6388f)) (.fork (leaf 0x1ea1d432855) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1762b45588b) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1722844c889) (leaf 0x11f637270))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xb4d62234)) (leaf 0x1f62f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1d633c658c3)) (.fork (leaf 0x1de1bc35867) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1be3746d85b)) (.fork (leaf 0x1a626c49883) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x17e2dc59897) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x2022043c841) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x19222424809)) (.fork (leaf 0x15e29c4782f) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x17a2744d81d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11f80e)) (leaf 0x1822fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 1 3 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7121f9c637170a18e21f8c85303710f4e34981b887a3080c11f438593420e121e7c12d02be07121e6c8e111c62bba1e5c61f170a18721e4c12f03890ede09a81b8876b214c46843ad880a2d242034385935e26dc570833d07210e064698ba111a10cae1958ae086ef1294571409f8b5e027a1bac2d1059606da1b6c1c506a6214446c408f811e166457040358802102401a842f03790b5616d82d486d325440c7895686c3057420f435784922d0412143558f5a0d4e47288df03890d461f4834d898e1282194c96106510cbe1d58391065b0d1c1a481b68657065c49a832992ca071216ac2d5036d0c8e26384c90f1d0c6608c811b03790c3654184a88607240448181b886030f1c4b0895a832f2b84498819712690bf61a28343036d0bee7c08f9084ab09546e742f984aa373217bc2551b950bd612a8dc885e709546e341ef83de339a178c1ef19c90bbe0f78ce285db07bc67042eb83de337a107c20f19b10b1e1078cd6858b083c66a42c3841e334a160c20f19a1084e1098cba857f084c65c42bb842632da15bc21319690ab61098cb2852b002c655429184663152147c23318a50a361198c50851708cc6274287842a30ca110c22118450a161108c208447088c60a42578446304a108cc0504ae08445fb428384ae2fca140cad7056d027e56b809e84ff0e8c1c842758e222ddc38742618ca61954577406780ce018431b880e84bf043c56d42559b8600046e242298f2e1e643cd879d038a23ec47e8aee843f260c1d883948113022404242179856165c6164213995e074c658420f999a333c34a420799d233ac0c0c18115b907be66d81d719b903e664d8c99164a31ba07acc8301ea3212005c00b192a320c64281ed001608ac1198c9501f2311462a8c67001608cc10a8c9501f2325c63d8c7d18de318c629825f188507b662c8b2118b503e66428c8318762c4c61e400b84c203e41198c57045631241148c39044230a410381ef041e084c10b81ed00163e3c7c68bb88017002c5e341ed83da2f5210bc21717bd084e1098bec841f083c5fe41ef83de3032103c21f183503e6119822b042a08841118c6b18da316462d8c55188a311c61d8c3d186a308c60a80f90422081c5fa8bf717e22f940568be281f330145ff8c0101f20952130c2330456085463f8c8118de09646338c55188e097e6198c2b161e30b212ccc6f18b22c6c62d425784ae2f840e48be284af081c5f242558c5e2b6a119cc4b03aa3132115c215045230da10ac22b046608541088207180e30246008bf517ee2fc45f280ab17c508ce1118c168457088461242298452088c10f8c18845308846134223981e000c6084221983a074460f421f83de085460541ef841e07bc5fd420f8426083c5f54213842e084c5ee4217842e087c7c68f8b176d087e0058bc4842f07b45e9421583de08445fc41ef841e07bc5f4420f8426083c5ed4213842608547c58f89176908560058bc2842707b45e8421183de081c5f341ef841e07bc5ec420f841e08447c48f87176508460058bc0841f07b45e7420783de2f5c103820f1f0a3e0c5d7420f80162ef2103c1ed179507be0f782071f0e3e145d8420780162efa0f7cbcd03db2b5c5e4400b95a62eea004c00916d6002a0f5c00916d2002a0f4c00916ce002a0edc00916ca002a0ecc00916ba002a003c009168a002a002c00515fe001a0ebc00515fa001a0eac00515f6001a001c00515f2001a000c00115ee000a0e9c00115ea000a0e8c00115e6000a0e4c00115e2000a0e2cad915aa2baa0decad715a62ba20dccad515b22b9a0dbcad315ae2b920d5cab9001506a6558800a834b2ab400541a3951e002a0d0ca7300150676537800a83372754005419990c6001a0cbc861000d064642f8006831f2174003418d90b6001a0bbc82d000505ae412800282d3207c0054167903a002a0b2c6ad000d058e355800682c31aa4003415f8d4e001a0a7c6a5000d05263518006828b1a84003413f8d3e001a09ec69d000d04ee3378002826b19ac00141338cce000a098c5c3000d04be2e08006825b16fc003412b8b7a001a093c5b9000d04962db8006824316d400341078b66001a080c5b1000d03f62ba800281ef15bc00340f18ada001a075c56b000d03a62b4800681c7159c00340e18aca001a06ec563000d036e2b0800681b3157c00340c78aba001a05fc523000502c62908002815f147c00140ad8a3a000a055c51b000502a600385190009029600385170009028e00385150009028600385130009025600385110009024e003850f00090246001850d0001022e001850b0001020e0018509000102060018507000101fe0018505000101f60018503000101e600484ff001501de00484fd001501d627b800880e713d4004407189a60022037c4d1001101b6267800880d7123c004405b891a002202bc2c30009014e160800480a30afc00240418522000201fc28d000100ee1458000806f0a04004403582d20012019c13f000100c60568004805f02ac002402d81520012015c07f000100a603e8000804f01dc002402580e20012011c02f000100860028027000d007e0028025000d00760028021000d006e002801f000d0066002801d000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x33ba0c3c28b0aba085c1428257050615b20abc96312be13d4194414183a6061c0ab81408b6305fc1b94501874e16c21e3c62f078e1402317c97f07290f760e983dd028e0502238cae3096e11c21d6c43107590a4e000829b07b60a4a031c05f00c629a4383462d83a606140ac814089a31744268436583a20d9221ac43515b50836101820c86a30d44571462b84822cdc12244a98eda2df43b5416d83ae10c40a981df029605b2252cae309522d6c25244ab95c612ac5a084a4821f043c089448d891a2b6a30dc4a915c512862508ae28c1b12ac571435f86be2b82303c001105d076e0ed8a7483d307a454b44f1800a219a0f5c1eb09e117160ea85c48c0b24dc570460392662b822ffc001052517e649a8ae08ae3000c2b845f783a605021b3c36715c10f560ec83d48be7075c357408583a202122f8c1c900710b2600282c8892b076c24a41b5836a2b720d7c1af15b901ee001807a836306c456e41b383662b722f7c1d30ce50a2600382888bd307ac55a400980122afa086c10d15b5042e0858ada8947128c57145c78c7a2b6a2c0c1d10b01170e3208ada8b7718dc56d44fb8c7e2b6a15dc63915b50a3631d8ada8447002427d41ed83a61d2c3498672809f013c56e40bb857602ec65180f91932326c652864d15b632146448c73044631640698c5a817716ec1468c85190607b41468c830b7602ec1118c7518ba0a2c2ae8217050a095c2b6828317de2c0c5f841ed98de31cc0f682228177316405d8c5a899f09b412542e59d0a133c74341ad835a2b7216fc2df05ca06da065c0cf019606da2e0c7e30b2a188a1d8c3b113360e4a1f1c3e3036d04460888ada8a4b072443785510a4916fe51e8ba3146915b62b68c02851b0a3464644b989723d522dec4b91ea516ee1468c8e842f085c617455d8aba30fa2dccae1108a26c449845b78b2616d63cd87688b67120c2398aec8b632b841d8884512710cc671983311c6916b66b6879f1add16763cc876d027a1e422cdce8512ce3a1a2c3c80b0a8e1c422c1c72b03f607142bfc005037915f66d482791b4d15ee6bd8d6d168635ba2bcce3311ce38d22bbc38f16320e6229dc3530a7607122bac0d109c6092a2b9c395169e0e3a2b7c96312be2bba1e1c905069b0d34571427984f2205c56d437384a2090214ac25104820a3e1058209036d0a1e1e083c315b616ac31b425981c203c4451423386e6259c570422b8da21b4c0dc421583921492109c6cd0d8e06e2107c86d149222b20f7c76d17161da2029c427083e014c42b828081eb19f43b240f39212241c0dc400b8ade15cc0f7820f0442332c109828f050e002c10a822b046632ac64c8cad18b209640798c5b193617bc61640f39866311c07a8c5b18b2326c64c8c3b187a03cc3158ada81eb31546218c5318d231ec07a8c90850f0a1c631829501f231da147c29501f20a3c63d8c93001632b22b9c20719e915be6838cf8857f081c6794221857e15bc1468c9304420a3c63e456f99520a346468c83190a329c64d8b2719310a361108c7918ee0964111c21118bd0886108828718c90846146856f0ae60884111856d042115ce10b8c308adf1574620456d97fe155c600456b9b6a001c6db45699bde00146f845679bfa21c46ff45658aca2b6c75d83c71d79159675d89cf1d79158e7938a531e5112e65718f5109723d3a2b0cf7103d63dca148cf7900123dea147c28718d20a442ae822b18890a1e1478561042e0a1a2b0c55d1885157e6f088571bc5157661d85af1879156e64c8c9b0ab3198432d81c48aab38b47208e431c6638d47138b551c3d150643c89a10a5e229229fc1c503aa06f229dc83f115914e64d689a715dd14de25c84aa8a671e6c3cc83528a63000416985308a5b234446d85490a5a07144758aee8a5b23a4296453185360a4a21ccf0908723c2a296c8ef038914a62e385c90371148e4368a49147514860a2813d0ecd147e385813f01ee071228ecadb024a04bc31c451b8a2a1ebc1e64519925e2b8228bc1fd15d904fe383813f0e1514563d887b506a5144e40786930e0d144651b8b91147d129e2538ae28a1f202c31b450d93b2276c0dc450b827a053c38445098c8e0712283c0d107820e4a282c87f110a06e2281c42f086206f205ec0bd018206da280c9cf15b513fe56d863b020e18da27ec93115c113e625b83df095913de4bd897d038913d63928aee875b052c1d644f38862052c20244eb8862052c20344e984e213660b8835689a710a4597842289a3162c30f44cf92ea25bc0e2403d807a2b72266c875114913266928d3a897727144cb44b18b3e1e3a24cc837126d125e41f81c48227044c56d449392722b821dbc3d9076d12464ad8b8312b1123e3498788887b10f4576448d8202049c31e448b9e76076c79e4481967a090223bc26b07a111c61ef84aa822b045456d4467838a118e41f893888bf203c409825e821f2b6c588810e88b30e4c5ab838e88af395c73644539d92076476544439eb6110a228cadb04e2043a227cb59095111361ef84a2857b122c15e4417882e3d92221c4171ec50d8e1b18ae0888321dc45243b7896e12aa0bbc177076d083610687990f2510d64e8855307e50d962e3858086c70d8c5a48364883b3c242198f0a8837236c5bb88d8882f3d7c0f48f6087e70fcc56d43f7911a225446a43f5828a) (ReplayFast.packedGroup 6 0x1b8427e46e3869a0a3c357809507722b8454486e30b5e16a43748a4d14862b741b98179036e021406f808f022613f42fc8557106e1b7c0dc86930e0e1c4453381568dd32a2457083b90dc616bc14786c10006131435f884715ba0dcc1288179048a06dc133808515da037c04780870856119408985f909e60c44185896705911b9e57089af15c60a3c25184bf0b2a17e43738ae3051e1284544834d0da91b9e23385350c3e18943fb87f50fd6191c07580d901e22b6c45380d114860904315856f14ce1b3c38546e5847e2cd412242c9859206f2371c003051e1e2434a8693098a1b8c5298add06e609440bc8245036e099c2d98aed085610941578311060e12540f883190dca06f2371c6af14721bf436f8add06e605e40db81d10dc606e2372c09702251b8e41b86be8dc320dc0dc46df8a56085236ec54701c203ac078870b114e298453386db949a098236cc4a3097e128454484670daf0d3436ac6910f321e42361c16502921e42329c0c50ca618ac1288adc8ca72b6c1dc80c509422a2435786d50a8e1b5c4e689bd1702170c07080eb0ca603c438588a714c229341a686c315dd1b5e56d85470b5616ea36acadb094612fc1dc84a115121b545c0834d08c51b5656d8ae109422a241a686bc8d871e743c746c19492211435fc8a501d222b2233cae106560ca42c9846688c72b843c4878f0d221e6c0e2832908c51af62d586ac8d7714d432386248d730ca40e2883f0c091ad635a832a8d6f0da43c7879903891ad6290820c8d672b844228a8109f91ac62d385808d5f1b3c1b98adc891b2b841e08adb13962b8c10185ab050e171c06c86ad151214dc246820d0d211236570832909191ab64ab86ad0f1d125e127826506ad12361958493091a125a356c79906511aae348820c897f2a0c25f8ae08d5303c407486208d4f19142c786228b732b8454085b88d4b06e434d82148d471e443c786910b3e0d4a350ca6500110f8e10183e282732b740d78b29036904de09c813715d91a7e2cf86450c851a7629782148d371b2436281b882f705ec0db469991a223540c6851e87df0fbc57146978d9629a451a468d95c221142b5468b8a660d4c344c6830ecd1a1e41c860682632b842c98769026217e2317c4b715c50f8e062862e87c30f841f14685853217fa061c043018605cc2f843b7876e2b8a31bc29d0bfd078e1f683eb036d077e0ef81e3037918ce25b84ac8c5f09ac12881710495012e56e804b03c606c22dec5dd0b010ee61dc89b115c1160e17382e9036d15b642986068ad72b844cd84fc8ad3398473a45679c72393a2b1c2831c4515867078e228abf383c714455d8ad6159a29fcd731b0d13d66b98d8c89df35246ae43399a92358a175c2eb1a75081e1038d1685e733f468b42b799fa3442141c33905060adc1798dd88673157c708428386720a0c3198d9e86730ce43178d8886730ce42b68d7486730ce42b18d5e86730ce42b08d4a86730bac2ae8d3c85d70b041758d268583081c1608d128113074400982fd0111081e156820719fd00e6007800d039201841ba8038866f0ce447688f5066e14fa245c72303e6160a154c4ef055108461088636842f0844644821709ea3282156c211055a122c64544b98ad212e217cc2f90b791a062b485bc8cff3c1c78c467b9e0a3c6233ccf071e2d19d67828f168ce73b8c77a46719dc63bca337cea905e919b67418e988cd73a0474c46699d063a5a333ce811d2d199672b8e6e8cc73964736465f9c5e391232ece311c8919667188e468caf0bb470d42559b26095232acd9504a919066b58d7e8c7f35a46bf463d9ad6360231dcd431aa9002e0058d328c73002c698463799120ab2108c6370422318231bcc5d18e90a467b4829085e33d9c14842c79ed23db215fcf671ed902ee05d8d1a84af02ec68c400b8176002c68e422184ae340205dc637057e0bc416380bb0442332231bc2571a0918d612b8d0285233dac14844179eba105a25ccf4d097116f67a584b88afb3d1c2de42f99e4a0be22b4cf2305f10bde79082f68acb3c7c17b42f59d720bd2177ceb705dd114e75a84530aca3b0a229c4531da10bb66ef82ec858b377416242c39bb60b0a2b3cdd7056d157e17985670ad237542af8de48ad315a46f945678ace380212acda504a90a2e6d1828a850b3684142456b9b3a0a0a179c63305e615ac6cd857d1b5515ae2b58db88c673614317cd710adb356c2b1cd470ac334e42aecd2305d7343c160c20719f50ab664f8216840f13d410382eb0582330464e82ac840f081c67644f5990e122e62e8c70830f2fc40c342fb97de061a148c2fb052215847bb429185223dfa17dc2fb091615847ba448b85223df217cc2f91e72158c79742f989163d0a17bc2f71e6e158c79642f789163d0217ac2f50aca3b1a17ac4531da90bbe17785651d890bbe2298ed285db0bb4177855f1bd90bbe2b48dfa85db159c70442c5858a0bb42af8dea85db15a46fc42c58ace381a161c2c3058a157c6f442c58ad237da161c5671c090ade15b82c30abe379a161c5691be90ade2b38e0284ab095415b857d1b650ade2b58dc085170be4145857d1b610a2e2b58dbe850b0bdc142857d1b5d0a162b58dbc85070bd4141857d1b590a0e2b58dba84af095c17780bb198a0b1212bc20719e1085e10b82ed05860adc6614217840e))) (q (ReplayFast.packedGroup 6 0x16ac376862f114e1c241e089cb15c62b6c2d586ed0c5e22ac423865315ba1bc44a882b30dce0a3a384c547057603ac384446381ca239423186f48e132844503870a8dcf019406142b3856617fa317c0e1018e0aea295c0c507560e4416c82d3051d118e5cf86da81cb118c25084a315120314072859907720e9c25f8467069a1b52231c0c501ca16641dc83a715c61b9a072c0c50a5618bc38489cb13921b641ca8a69018a1abc56d84a11512118c36a813f04da155c07282448e1314ac38485a309422a24534848d069a1b5236bc85112b6066446d40e581ca097a164c2c90d6f0ca44ab43d184da0f42317c52b018a18ac1288adc8a572b8c04780c50a56272c36c821f0dcd14ae57186b5040614ac164832915c6080c35b89591512214429b81c50f3616dc2c986110b8914ae57087170d6e2a241db406b80d62bb2246c353038a0c4642888da85932e0c2d186e8832b0e9c1c840bf908222a2047cae3018a023c1d58395072216644e582d905a60a3c05f80930142065416c8ae305a60a3c062862b04a22b720cac6f50d5e29a42a5851e817f2b8c16c82d3051e128454484a3096e2b8438485a30dae1ba2047c0c5091a02fc31784a3097e1cd42cc83b9074e0e841d7808f13960e3c0ca89430bf617e20cac4a11512128c25f8ae10d8201b456e83730dca01cc164826d04ce1e24576869508ca16cc2158425060e12540ca85950a561012164c9c915b5023e06287350b320e9c57083af07420ee431784a1094601b454480bf00061b0415a86dd0482091456e84a100e616bc0628599074e2b841d783a10772128c25f806d02fa05e42d58adb0782099c1c78aed05ba06dc04280df011e021c08984fd0bf20c2c188884712ce119421584f3059114ae42384fc87a7038c29583d30e211b761288adc856b25444ab89630e6e1abc36e873900e609b4133878915da1a5415a85b30856109239cc6e515b91b7656d85470dba0aea39bc62b04a22b7239ac0bf0e6a2e7c36d473591ca1bd2399ceef0e633c0478946db91ca1c6a317c0bf15c618bc2d58adb0db6194c39846db91ca1b6c5cf871a8db7239437a462f817e03143998ae3017e031431785990772194c2bb83c10db518be472862f173e1c6a399cae10db20e9c4e5859911ca1bd2398c3c10aed08ce11981bc8e3b1a042b284170afa0afc22182f08db7272c3768adb0de2255c4b185470db6299c004471988562bb2378c6ed15b62a1454386db0a8d1bb606e80f105751b6e56d82bb01c2229c52186da8d7b0c5c19085768d5b0944274462f91ca1bd205fc0bf0c5e02fc36c89cb0d5a2b8c10186b50e2e1adc54483b68c5f18bc25146b584061b545c186aa8a43214c41c89d90c0d0fde3cd81c486031a5420f40fd8f36171205fc6ad018a0c0437686ad06022b842468ae3018a080c56e825109d22b6c4e486bd0b562a2429b80bf02e2082c104858308fa117422a40bf8d6a2e64378820d0d2a1a3c29080fd1242256442988570372107c05780bf09120fdc51c46b58bf61ad2376c62b04a22b72231c4a3097e12845448ae10652119c1dc8b99078e180c38481010dd10c06062830113960e542318adc86032b8457180c515ba118c1ca830109421c241b986e51512168c36786e914d21a6436a855304da2b6a180cae104061b9c5cc830104062b8435e85ab15121aac29b86f086030c0456d46ad818a16641d380c50b320ee457186e70942128c54484bf08ce0d3436a465385c60b74147446395c60ee437384a11512128c25f84670daa0314372826d15b60ee425184bf09422a241a685ab08c516661ca8b5107211236356848d11ca16645cf871a8b33239437a448d891a1ab406286530b322d4436c465387221c741d38652891b1ab4062848d0db20e9c4e5839116a2239437a448d8d5a12342cc88e50e322e7c38d448d818a15dc1c889cb0772123447286ec8e5f35346b047258dea2e7c38d471d8aee272c1e088e50de91c6e2a58a6911ad1c6647286f48e2b229c5cc88a88deb152c53488d48ddf16342c046ed8a9629a446a46ad818a1ab436c83a707221c52356cae3018a2b8437783b9078e0e5437a84a115121ab457186ef018a0ee41ca86f5098e1282356c6ad0b461ba437647178b460d4c0e2885108351c5638a8b5113962b8c101871715120eda38bc6b70b461b541a981c510a2106a38ac62f09451c262508a89069a1ada1e4cadb0b56255c1b483c90b8d1ade35b87018f361e3a37ec353038a210410746fb8b2624ea37bc13d09511bd606283b9078e2b845cc820315c20c0437146f18de22b82180c30115122e0c29b86ab0de30ca430189590b2621440e246ef8dde2b8c37346ef894612fc23386ed89422a241a686d48dcf080c57086e70daa119c1948b7d0c0a20fc0e286eb8f36168c3c746e395b6272437146e986520714428895a8dcf2a245c185370d56119a180c9cb0d5a1b542d181c510a20c02371cadb0b56154c2dd46a98a6a229c35480f116f21892370c5890b011b6606283a70729166617182dd0dce2d440628395075e0e8406282e315c60b7414782e116a2194c2cc862b04a22b722cccae3051e0ee436c84a3097e128403686e315c60a3c35786d9094612fc25085470dbe0d345708a89051e16ac3c486930dc2166456e837304a205e412281b701fe0212370cae10d62) (q (ReplayFast.packedGroup 6 0x3214641882b016e31bc15648a18372227e2e985890e8621f244cc17902fa06da44bcb950ec522566ac85ad1ac235da448c5650e672154399488f805a077a3e7c7cf15c12236380873d0791222e485890d037121f648685a90b010a661a1829905961e0a2bdcd7d0af635646b0443d819a17c205ec1b7017a17c221ccf091e1610e421e47b39ada1ecc6b741f995ba09440d741f583ea07e4576414d829a2b7243cc8551ddd21ce2c881c490d317b42f581b890cf042c58a810c90cb201c3c4405d80ba043a431c7e30b2a187a24ccae113361262430c8730d0d208e13c8790902f2804278402d84be00b408548158af238f2358c8ad0d7e1ac23e3c845149222b436086b1833207120fdc5df0d6107ce68f8d2103e607ec0de45098c8a1422211c69508451c7608e811f15d9113657184b7089919fe023867182fa06b2337ca6311c61b721dccae10f8e180a15ac2b51e0619fc411871c85df0ad440a88171c5a196422b86670cde19c41dc8eef1dc20bbc7528e931cfa39a42aa8e5490bf0ad41dc4635856a1c7225cc2b50971157640a866e88a7205422942fb85f618d2141c20f0ab9061e17d820f030e0a0c71442c3841e0b0a162c20f0589195e107865684430bec1104207830e0bec10340bb85f602ea2b1c18705f6083c2b142eb85f6061c17542c185f6061c16042ad85f6061c15640f985f6061c07c463b801618ea340c2b50d010be615a82f885ef0ad417b4565856a1592339c8170ce5217640b867090b7205417742f5902a3aac17a4859902e3b7a42ac8171dc1213e2e885d50371211e4da85e8854b211c1528ae090931f8c4244027835a009c0d94185830a06240db4249848e2c8c124484d906e13f23dbc5c90d9a1a723d9c7b70f660712425c73f0f3607ba424c80b0d961f7241dc603173217e241acadb0172044219bce33066e38d23e7c99f0f9d20c616982d9036d1c6e534851f0e3520be0bc8372905b2b841d383629057326c3268c98905331642e78c5a904f202c388482584d6091a411cf151dee3bf2410c9bf132d207e1988e27103b382c7094813882e15f4221881290371e2c5ca8788901b21a443781b880cf019c2f84639949228fa12bc9cb137e1162005c2fb0c72095c6858819101a002a12bc257001520660f38cf6902f3b5c1f78ed885f732f465f814d15b90ad67998a68830f061c29e82fa841f083c15a8ae0902b3abc4db8eac90273dbc148480d844202ea35cc6b915c116962ef85a50b01200e05b82710d7906ee0c48add04a206ec35e4801816e05f43f647fd82fe1fee23d84548ff305f43f0405980b200f42f84489891211f451c46ad816e1ab23f9c1b90426178c2a682148b0b16142da41ed837219f410981b90a1a07b23f8c3a707351fbe2ef85e3037106ee56e87e1008606ec09c47ed80c21f823f4ca890c191f9e53488d08fc3010c2f840ad81b603ac15d40ab815a02ac2dd47018b8e03642dd46218c8e14d435d8b790c41192e2cf87008c9319243258aee8fb323e452188ac8fab2b8442387cf8b2a13f23e3cb7b09251f163d58b790d111f06534855304261a623dacadb0c8a167c2e347b188fa11523d7c8ab115a14f452981ac8f5b16941b246898f321a223d5c7990d061daa3d4ca53114d1e9e14e87828f4b29a42a988d08f47229c0c888a48f4314f42f8878782fa2b723c2c7f7048605c456e415f8eca057c3b44783856217fa3c0c0470be103a607880e90c391dfe56d85ab07e512b625784ac8ca319443278aee897b09440bf8242817f0d4c05f81c488ff11fc46a412d898e12b204cc099010d0486090812d057504964a886d712b604940e24127883a3c4a080c12702020aea258cefd1e1d085e25e81ea84230d4c29984b081f3084407c82168efb384c71341e79a3e079c690477b95ba06f40ef804902711de6246877591ca1c92213c4231696109a3b8c55313921a643b0c9650b42255a153cae1108e2b4c1534759857e0bc23aacd1f0e5634820b0c6910e1e05843c947518d221e440b0870e8e97010c09c44f79d0a13dc743473d8f1e05143c4473b84ce09dc0d5420185c60b740db41ff83fe08040db471984ce090a384c9eb0ec91b7646a8b9f11ad1b6e2a488d48d7b09440b88242885b094412143d39a3e1c8c69043b99dee107433a8f011e261c7215acdd1054a374a159c5030849083e6e888471ba506ae216871883531e3c0d2c7970e79059e422820e82af059c0d48aee811f023c56d40e58a1a148a047c271021501b6062808f01ca0acc25186db0b320eac1d38ae1077201b44e5838f05c60b7425f81570c561b720abc6af11722b741b98179036e07440ab80c701b6150c45388ab140e20dc39d870e82af055c50386bf114e20dc1e9415783562b8404a870b01c61ca445381a502ae16542fc406d81ca0acc36d80c50b320eac1dc83a715c20ebc1d084a1094601b454482b5018a166438486af075e0e8435e88e50a9629a446e870715ba2d3434a86e5084a01cc21585ab15da099c56d473d8f3a2bba39dc69303711ce673487379cfa3a4a39ac0f701ba1c42043c08701091c5e7498ea48a3f028404980dd0a3d1c26062862b0db91bc61e08ada8db703943788b9f0db51bc607288e50de9118e138818b047d0ace072808f15c6031429584630b32194c1d383b90aee2b844e583c115b6) (ReplayFast.packedGroup 6 0x2a842ec87dc80e306e442785510a5e1a92035c40500d6100403884049027298417c881294e3154c27f869894df154c534870a94db13bc27ac4f50509299634a870694c72b740268add028e11ac0d64151908a124a0a1c151028617da19ac3351c3d29867ab8a891eb129767248a5d1c9224147254a5d95c20d04725457b9ace15ea52dcadb0a0600b41de83c50355189e528862694af1a54544842687eb0254054813d0fc61d943b5858f07e9189e3118b6f0c4d1bc62f385cb0de2116212cc25901e22e8c45543cf8eba170430f80e1079d29463b283cf0ed1293e570883f1421292e69a87451a6d291e57184b7067a128a522c0c507560e42520cae309be0cf42264a33875603145194a3d80fe154450d4a0595c62814250439787560e5a519c573072216644e58871083528be0658ada945b21e4780417b830605ea515c99f1275289629f82829447034c56e81f302460baa50fc26d01a21b9250ec3c101720e4a1cbc3c101720e5a50dc5050db920a61a5838e855b0ab4069cc5918b620a40698ada9433154c4e488dc942b21647154a1195c226bc2ca8518941f12dc1ef844d167e1832504c3a701720e5243ac87510f606e2502cb5f094d27f63a3874903710ab615680f910563212249cae11336124a4a4c3291282252438049fb947a2e9c51d462d83c618b24f9c3bb07420e4a49ec39f127919c656e80430ce127962a885d70d39277e0a6889693bb39042aa8e331c6a23d470988ed0f66275e1428d771b1525b62818422928716d44a1428b828e1002018c35f00620d9a0adc15b07b90a16339828484ab19cc31e8d6704aa35ec32b8d8f0cbe0a2c22b88590cce38ac2ae8e410cea39544b68634850719cc14149d58ce60a2a32ac6730ca9274e33982548ac719cc2b149d1896e0f6420448b38b9a22ca4e7c5cd1342265a23fc47b08fd27363b487650c3a03641e74923819e017c2f8473381a2173c37144b5896a07aa331ce131c5a155432c8e550cc639a43338e7d0aba3a4c33a891d0e6618d2048c5cb0fc61f72041c0910106154c49f45ef93b617ba490c5ad1af5208e29984a88903090c2408822825704ac49189210d6123de2a6898682c305845c187509107220c47b49bd900a22ec0dc89b98d261e4a4dac85112c212424d8c553101604fa47ace3311ea38d2371c6e3101e2b6a4d5c14d0801269605080a50d711d863b086e890e721cc570499d8b4e16ea439c8730655026e04d88c29333147c3924361890e0d82339cd990fee365a05dc6730176262c68a40bb817634b24c5cd1f1a422cec68549878baa1a724c2c33d032925ce4078972930316ac380497f87360ebc1d08aec92fb215c15888d086c3131c1b0458b8bba17840dc41e583ca078457645818b1616024bdcaef0f3a29ec3b4497992a22ea44a94975939627241c7897381a22b6a4b8c4e70316092a4b7c28f119a17da4b6ce691e2639f4780896b9d26247443c496999f20bcc56e8d291a56079c68582b692bb031412884818902090a4adc3c1040211624a1c15f038924fe109870684d709e4135878e927b0ea4576485d81a21edc56d464195b627243bf424784822c74123463d8c8218f46b68d6f1aca2d0c6ac4855919a12dc25544fb95b6320c41480f888a703c406e84fa85eb0bd422942c385ea2172142c285058519ce05d8d2e88a7215433942ed90aa3bc2162c4531d163a8a107c2c5041e0bb470e4919858a386242cc2c51c2d114e229885890b73a9c42d48f181aa23c22e7c0d30b9e2b6a2f3c0d30bce2b6a488c50d1231181e00a89108117022c30348498b96212235ac7450d6907ee47f858d03f51e9e16e833b0f4d24a64d789288fdb02d43f6493987b61e9a3c2c7e30f091e1e3f187f70f0e090a295cb410a55148643a85208d5f1b2c35743e389c60f8a2dec7490b1a16f2044c00d01111ede43d87b6918f017c463429987d60a6241dc83b15c11fe606087f883031d140c087cd047d0bce17d82f2926f09e4403835690fb1d0c43e493584f209b440d48879112221c0dc410d95b6044c58e810c9267211452488a49263272c4e489bf15b603441ca492f81a21662496c20b15c5021606480849257035c1c849298b2a2492493c535115524964228a8112752476752885a9237154c383406580ca17c248cc1b904261a4c3a085ee9223078c3c1442b88ca10ac20448fb900a1a6247cc27904e229a410988f78aa21a62479c6930bdd23c606b81b68bdf19f42f747b78a9a1eda3e0c7c10f4923be57184e3094d0d962c583648f83214c3e045e994fe17a246cc0eb01b21c4246ac2790485233e33b87990ed904b6101812c919b0f941f381b6912f225c3b248cb951212ac1ec8ae28a4f149c10a487d8b1a21f2464c3c10735044656d8111160e044a288c50d0a2115762ae885c918f02d40b987e085d70b0417584c903ce342a45cc8b90b362b82462c99f15c1230e56d811116120452460ce8f117f21647508452917b019c0db445195b601a422848bb8e9e1d340dc48b99d0a0de4743412399363264091882b15b5192654286488e2f39f438b885a8c0f143441e8606866b38cc5aa8e3486670ccc19a8aec916f271445ac55311a90c464df8310916727144cf899691632b740da8b050365228e3c78b8d0f1905562188155084d1b863a185a90dc1176e2ed8c5b01f2)))) (q (q (ReplayFast.packedGroup 6 0x28ec5c98a3e95af13246a74ad593f227d427e4ad39016246a568c4c909dd2b3e5298a388afb167c2be4acd89de2892565ce3d155e3992564cd1f1a4207cc0ea85c2958f09e4261481390f23d14409467f8cfe2b72142cd8b0509204e7808f130aca204a562c59709f91cc633a88790e6218d2256c3530959229e29a88a695870ca424681c506a62e7c41f84f09583162c0dc854f042927fe4228a4913fd1456463832c86ab14541aa4abf897e217c251814706592af64cd8877132d2aee53f8a7b15dd14061c88393065a0c7c3f0412b8756292454085b90a02163443a812a957306e42dec5a70b792ade5be8466956b0ebc57649ff8d0627fa2b3c5610acd2ace3a0874303712ac64b2883a90cf219c56d4a8f88b220ea012c02515b9283e571833d141d2a3606c861c94eb03ac30e45639ce2166c2b145c795b627242d585c694bb272c164476193921d823a7c409080a12fc547446381a2118a2c0c74f0b010f4606883d093cb03843114975877a0e7c1c948d78b2a03d654080f49167036438580e30c3920f64db899f072117be36386930bdd16062d485808ff7172c2ec8a8c8f6b24442a8893e8eb323fc164426384c6092a2b6c83d13b215b2359c83d0ad91a8e2ca8a748ac7199c2b1855d0ce9175e67c80d28a3723fc28d45639c3e38542aa8e271552205473485628b871c8c39581c48afb029405185090b862dd43da4545910e270c4cb45278a8a08ac29381b88ac739f45578e931cca15f2261c0d90c4a031c071870a81b30364075870a895b1c5429a853a88f722044594055898612b201ec03d00a9112e06c870c8893158c2b344478e52076a222ca89061910fe43b86cd13c904c606c861c804f175c297861e804b26bc5718445087e04c41048595004e0d2c24d8347067a0cb447886b3081211ec43685950e8a26bc222843f0892112c22387750ba6022c3fb878704f21ad435c81d50a0600f40d780250be1174e3cd87990d7111ee222843f0892112c22387fa88e3174c370407191ae2dd446d4027888e112c0388ae302621d141018759004e2b6c38c847b10da1114257847908de26bc21f84490f5a1dd423888ff10520e441de893d15da094c2598243119619f413c8a810f8a1bac37e447195c616543a289af0d4611c425b840d1512102416488d595021f12351cae30e8a1acc33e84bf14a2119c3fb847f91aa1ad2013c47b10da11f42ca8445087e112c2238a6b1392154c40787a508fe215c299808b0d461fdc54485370ece0534285802706a607542cf850308461e4a3acc0d10eb11eb64df89748d3b153c34e42758e861eb2098c445088e291c4d78ae300e210fc2258a6b08f611f44368a5d06961dd439983730dca090413c87f70b2a1acc53084fd08ce225c09888370d22053c3a1821304e9297652389af0946128425f840d0b2a1ccc12087f7112e0534202884514b9298625f830d081a102252ec6b317521462476c8ed03890996126826504851c661268718895f2b8c25784c10c19292e3cd8799034a23ac0e247598b9e1b8a2bece79123a3a3c43c88bf1e023bb47898efd05f23c3c20b82f70eb2110e2be8442944712bc2598aec90bf12fc54084008cc7292c51142eb94ba298433140d39496034c175425594ba298412a42b594c20ad2177ca5d14c20bba339ca6110bd18d653086348acf29742b341879496034c33981868ccb2974332445794ba115a103c0d3040d158e0698a4b0ac50b0606982c081f3034c07c44c99496132231dca4b0c75002e525800b1a86355a20bca61082d110e5308442955f29747294aad94963502555ca4b1a7d2aa652e8e54954714bc2924a95935e14f430f4a75935e1aca28dc88114e901c657180710696111421f8449088e29ac47f851b0fc6165439f808b0f321e6c4d7886d0a661b7454a85e71052272c2468774952b21b45358a95091a036429a8628952b11242238974952727242a4848c90670d4c36e408b83de20ca038c08b00e2022c5718445088e21b44d78a93088a10fc224844b088e1fea549c7e30b2a2a4c54a8aa3098e080c1864aa3867a29443ba407195c6146c551873f0b2a1f8c43689af088a10fc2238a6b08fa1dd4402807102c220cc3cd86b9154f12dc552c33d0cf906460748329038a06443024aa38da208ac42786e08cfb1024206860c80e31cfc2ca87e315021d9433e884f0dc21414038451b888a10fc224844b088e1fea1aac51b06aa0f3202ac0550be104c60af8197026229441a989cd8a6a273436e4a9595c6111c5078a94952f2b8c3068b3f09452a565718445088e131c3068775097e2942549c7490e8e27f4115884f0a5e1492548c5cb0a1218a2546cadb07820e3a528c15f065526ae0cb8a5087330e4458f8398879f065c1e7484d878203441c743f78f320fda01cc047007117de0a385f6819f011c067803881171b2c222843f0892112c22387b1011520ce3b484a9097e26aa38dc0471245022e21f844510fe0204429808b0b2a1f8c53a873f0892111c535847b15162b6c42688050e36058406883290922272c12b8393136e20ec30284bf106610040e2814d15192a3e0a68764951b1e6c3b6484d90fe214c23d8a8b088a2b8c224844b088e080c56d8a4700022b8c263830d0b2a056c065838510992a2e4e487a49507032c1c74a75933e2a842ec882094e7) (q (ReplayFast.packedGroup 6 0x1d0c488460b9c5617ae72089a481eb160454085950fc603d22dfc33d07460e622dcc347069223c458c456d865a0d3228ac595150226544c48991113e15b4109847113f6220c2a8879b12ca168c2e282151456182c4fb889681eb1eac07a87690a0a1e5c2b681b90a4e250c1948851108624ec4d4897b1496205a288c8050aa62724041869f15e914062a5851f0e0e1a4c50d429582e220920e8c7ef0dc5036e535829503a221b4575863901b62bea268c0b90a2a0e420e8c29509c629ac0e886cb0b7e2bac4ed887110ee21d42de858d15b616e450e4365943a099c55a429595ba138c53581d104a203141b28373048609e42688a6b018a09441b2824304f20dcc10486530bde1ad4280887715d60f6431c86cd0eae276414a8ae510022b6a280c98502561402268c3d910da2a043a286b50bd61dd42c68329124a20ec4cd833d00d90d96367886d15d509261fb876683a329ac27189af03a22a043f18595125203d44b0886d0a422bec427874906ca13420e8ca6b135e21145248a810b2a24a44b281d110da2bac1ec863904921d1434586890dba22bc063832884931b3c436892912ca096419e8595150212842518a8906b624c412482470fee225c34187788493276c290892912c2165454089af15b614a431082750ec20fdc28686830ec602c43fb82490efd0d9629a8626849309e412441d194d6096419e8a490f721b3443683d90a2207443e187450ca608241b2860711e22b6c44f895a8f87128c1ad8275113e24bc56d47b990da2baa07ac74701e91ece56f8aaf11ea15843d98a248f3b2b6c2a9880f0c811bbe14786e48bd717bc2828aeb0ada084a2c2cd450b5a2b320f4ce7f1d2501ee29983cd14f62a140f44049809201ea29ccd1f03ee34821eac55f0af22b7a0edc5eb07a9036e436858d0e922a044228a490b521a2437787c30f7207bc3b285850f2e1e7429989e10dba2b0c06380db115e076c29c89c70d432a1c3504aab8232047408d8b2e8927266c2498aa996fa181251ec96512b12826051809310e516062e88580927f2b9c68f463191320d5a2efc80f0c62177c3f78693127d25be68f85c31a4123e619685728be71a0c2f94757868e1e0a34ec1c5065217121e7cae10eae0f3a293c5d500fa149a32ac08100fa23e2009c017002625ba2bec57d15b518b610480130c59172643785c90d39083e32a820e93a7274c10746578caa195a20bc9d30cad0b1e20b82c6857f105c15f4665955219924eacaa91cd526965548e68817702ec55649679b22275247bcd2b155506460c88ae0910f2ba457147fb8bce1fea42ac85515c51fce44387f28d67240435946f18bb21bc23fac07d14791e9e05489a48d471b2447b46078022181a2f4c3d702ea11743d845a58fea17a226ac9090b49097626a825c8bdf1d042f742758b1209d212cc6a315c10386070825887b70f6c3d3428190ae0a0241ac32d094100e60be80388b730e9c2dc44cf867a282221dc203099d0f564cd88208297259c1ea411f823a047c38e814b144610ec20146df95b61c7441a405d95b6046c02e45438a861b7a37bc33d074e16622acc61d134a15620a2c1450ded21962d5886485570aac2ff471b85b21c6a5a5c5a90ddd05ce0b9816f036d0e5e16683ab072e2d6c50e471b82e61c6a2f4c9b30bd114fe402873f0fb90a0e29f8282969335dc27a4b479ce239e213fc33d04fd2d16101826d0ae9042e2ab810a956f12fc20148dd93862af22d3c5a10b890d962d383648f2b23942a588dc8ea72adc4d2416387ee1c3c3a981630e42055c2b78b448ea70fdc0e2832b0b461d4c3ca4b4594f607a25a1c4e30412194c1968576966b26bc5268b34967f233454b4b3d865224a259dc9650c09141e16685069673226414a4b3784da080c372447188e2244259ac7f50bd12c062718b008a8b267c2e685449603080c50f473995521ce448e4afb95f62baa0d8c1b3160206c24b4c96915552abe71f8aae95f7292436886d310ea2bea599c8790ce52c9e0d58b26899f22642674b2f823e2cba531cadd04a205e45314b2f87b2288c01a4b2d8b5a35da401c8310f0113ee27d82ad100631ba595c9c50f49020e407808287e7272c1f94b279446100a592c3f70f1d04a664d812919312c8e1098a3a8807102459484028073033401c41f583ea06f229fc53f0eaa2b42590c4bf096e13f212ec4690966097258ec271049509761d7825d03d50c16026846b075620c4182414b823a047c0a58318935712fc25b89aa9637290c4bd448189021fdc3b447738ee6130c1fb4b199132090258bc7f704812c566378cf915ba2b6c641882b01a52c4e13d810a962332140694b0f9c3e389a586caa111022baa585c2ed1e012c26126824a95d3233452343ff880a2d7c1ff466398de33e457484c9000a198a583c7eb011523b67198e3511ea23b2582c001052927964f2861e8297052c0354b0389f60ab43568c6e8ae302b42b84815902a2aba57fc0c506e52bf67138ade95f7143456c40838d26020a391c7230271041627d82ad01f231bc64281050ff12be60e68d0a95ef0b8c400467f95ba11ac33f4af58a0a23ea579cd8f13a92bc66948aaa95d728e45d68a3495d331bc67c8add0992034c1e9855a95cf122c6904ae5922216962c685a495bf38f455741f9809a07e22d2c7430b4912b64d784ac95b3) (ReplayFast.packedGroup 6 0x1d1410588990bfe103c1ff814d0b2a1d9a279c775018a0f6453588d70c4e07541a48347067a226423385ed13be12fc56d803d0069117e43b8775133603141ec8a6b07120e1c4fb86270c9e1a441ec879904a213cc13c880f0dca0d5c56d87450d9e16543b3814d029e1014386842f08bd193e35a8a470145117e2ab831908bd028e05189bf1336031435a86d50d5e1d043a18883037220dc2ca84fc8c4f0f644fb8467096e19f228fcadd07b2076c271851f062e1d5c3134037818a2b74128824313be00dc3a54627818a0c9419087f90aee0d2459c45ed90da1dd453589c9151616ac2a988d710a21b7433785930f36260c470869d14fe29ec3278aef150e1d8228fce9b01b60f6427185ed0a3e0cf425b867c8a3f036c01285ad1ab233e411080bb1a8a35446b28d7b001618fc0ed8d8315e6083c70f85790cbe342c68a83d315e2353444a8285123238ac72086650b363c6c77384e31cb62694334855d0a3d17b606d83d909c617b419e84b70cf917b606d80251a8a16b40ed8d5919f2088405d8d511aca35ec005863f1b062bcc1078e1f0af2197c74d8d0b1a2a166c78d8ee709c6396c22b85ed10da1dd41948a6b13922a2c2d588d710a2164c3cd85090b8917b664280f9056e23dc6a68895050a24647158e41134a19a42ae8e711cfa3a4c48e88791e8a19ca28fcf451ce239f41b2c96b0ce507de19485951075076e4368add09c6036c32a862708e6120c1ec8a030d9609745358961064a0c841b289bf15422a5c55e81db15b617b408f81130b5e26d428f89bf100a1e542a5885303ee1c1a28fc32907ee218c248436592c20c841d883d9064a0c3c23984831406097453586f713e60e4c59383ab00f2012456d811f06ca097a0fbc69310d104de4ab8b9f12a9012603c88050d9627242de8a6f0b56154c28f8761136a07dc383832908ce1ddc0e28a5716fa17140ea8503026e0122313c02507b2280c402873f0d9629ac31389bf1542235c55e8a3903b6164c3cd85a30dd617b4526808b150e2a144de87df10a61a92313ca6b01b60f6456e862715b6280c40286cb1332258432a84f309c626bc4c28467097e2df442f89f714c2100c35c8147065a10bc0ea81bd046a00f2352c3cd11b5147e402851f0a8e144c38580e3115620dc2c586a48cab0f6450188050e7e1b2c53584e3062e266432a899b071226fc51587e48cab29ac1ec83170c4e2b6c40286cb1332280c27189af0fca0cf425b8655099d1f9639f846716fa174c3f1808a8c4f201439f86cb1516020c4ec88530b261e6c375808b150e1f943134a738fc629ca54bcaa10bca23724e6c9830b2a26bc0cb87e311ea29440c889cc94bb1f8c39f894311ca27324b8c28f0e910e36173838d051e25c233bc7990e8219dc3b34a2b91ae12dc3f486ea840b08140ad4a1d8b2a1f8c04540ef897e2a5a076c0ed01dd280e402873f0da9267656d85531392267437185130b1527de25f867c93c3031c45549df851e2bfa06dc02501b5267640586c50d36162c4ce49d9901627242a98698932315444c349838b262ac24b0c5e701721b8a25dc5e50975256e747885a8e9302dc3a448c98172232249dc9191c551ce67208738925f3a4442d4925804a036a47ec9671d2621643058e7c91eb16543f1815e8dab1a443cc86d48df7259437d48d786a612342a586dc90fb2e0c3c9486390a626f2430c0cb119120962c88b3a81ef03dc38648178392009c1478b1690030a3c128824a8fa71cfc1fb84a88f8f16543f18896835b0ce459640ef81de16543f189df03591f0e39f83f70edd0bc64b38858857f0afc17845db855a176c35e8c6e8ef317ac73e472181b2071236ac79317061b5232ac7e914b9189e40285ab0ee2162c2a989c914de2a1436e864302d20f32238c581109e2a8c0dc4453912a0a1213fc7210add03d638f872115dd036e06d827f15362a7c3e980f486b72b6c2d589c901562b0214cc9af0a5e218a13fc0db14d6138c1ad847108a62b7413f898313221d1414c880088a7189c3a28a49132a26244c1899115b616ac540884512521f14194853508a622ba313c86d0ca911c656e835b04a2031452480db14d6138c57f882f0dca18ac36785b904f217bc313847115b9189e56d85ab0ef22b6c2d58995131227ec43e86270b751de64368a3b07de12841a68a890ee2206c37b85990d2204aa32ac745135e0964400833d0a55189e2a6850c8a2b164c2d185c488e329ac238827e86b72b742718a6b01b614543ce827f935e03441ad874504160824540825912521f14194886d04fe1b021adc0d10dca2a0412c8929067a2594436835b13960f0432a87790a42189c3e2435b872a0d6c31088ee84ff20c413f462196c6128a28ac9af149226544c88a99153a1f0c2388adb135e2a0412c89290b2a18841948683112e1fac2b78a0313fe0fbc5234471932226bc4228a4901a21b9423880d10dca09c413c8991131229ac12c8929113e0cf41d18965102e145432a850c88e31504494889f08e225943e3850d10c21a444a389451269205e16688c890032a0449487c512ca1f1a14cc7451502096449487c506521dd401c8299051d1f0e4228745150224a42ca87c5065214d445788fd01d21ee63f5856e8ec71d1c3f188d6865f030c19746b393b21aca3a4c25102e22c72345c0f9056d18e644f82128c4f))) (q (ReplayFast.packedGroup 6 0x342c68a8d590176002c6c18d450b5a354431f8d65082e35ec5798859135e16543d38e711dee0bac14288951a9a2bc41e98755159221cc2178ab685231bac222898284ff21b425642298d6a1bac25641f790a62a2a067c5ab12ad00de01b83d915c5022e1488872806f2b7457180db0b5a356467c8221017635146a88d651af6342c68a803718de0ab415b88f71a9a22544b38a6b09c60d94045800b0c7e083c0128f1b00262b8c1b28595135e1e9c72d8ee71e8a3a6c2cd8d83050a2464067898312de132406c8e151ce20bba045c9af0b2a2014365873f0fc6022c2e9816b8a6a2a32082c7250fea236c19588530611004e01288771336076c57183d909c629ac56e801314a611ac0b1816b15ba00940ed8ae309c629ac00981631cb63d142358e0b13360f647738f1b0b3633e41108d0b1a2a356405d800b154226544c48a99153a360c6a285ad0b2a354431f8d65082e35ec57988590f4e07dc25f8403085e1034564830d09562bc4105820907120e2c1a38d4d113206dc7388895050a384c2aa8e2d134a196473e84570cd63a4c161867310f2216c7478e791cca0f5406c84c9056e0ab4082842d18dd07de44f859514a621dc4cd83d90f9e260c2fc8837061e084c1638a3b03ee1d143a081b910ba150c372846704f21a44387871f04fd07de109859508d6294c18a82130b2a1e9c2358251018a08a409a81b90392150c14781f7048a09e40b04229912e1d9c30c82290f510c5635484670cee05840dc827912e60724377416b801228e451f86c70b2a227c2d282130a8a00040b5849915b61f3c5908825114a1ac40688403081a0c34255828f0d6a0e243d087ff0df20184337856e82c70f6419e84b7076e047e20684028027009443b899b03b62b8c1ec84e314d633e41108d0b1a2a356405d800b15ba00dc6a28c6f0b5a165444f8d51055a18fc6b282b71af623dc6a6889512ce083c1928a6b1e8a0f6444f859510ee266c78d8aa1132a262454c8a9d1b060a1448c80cf00261d143a08a470f9e260c2fc87a7106e257c109830f03720b1c42e852f004e150c40b86e50c4a1fac233831504f21a44544816280272a8454e8a991312265453583d90b2a266c08f8a29141a0ee420684110866004c1ec8a6b029a051c1fc88970ece19f43cc833d07160cb42338ac70f0d004e20084b71642260c2fc883712be0c3c163831500261e9c44f83ff102e1dcc0dc81350ecd0ffe44f83ff0f4e1a4c33b848108ce08a422381a487ff10fc0dc43b98b2a0f643a7840513a21fac0a685f90ade1d9c2e9853509861ca43128b8d0895047e54e8a99132a29ac1ec889f0b2a21dc4cd83b907fe2a7454c8995113e165443b899b07b229ac0a683f9112e1d9c33e87eb0f320cf423387cf0bf2047c2b78a430d510ffe20084b7164217e441b82131476290c44d856f0fd6187a1dcc3d90b2a1d3c20189d10fd62c842fc88370ade084c5218a3a864b2cd4004836507721d143a08a61064a17e441b8213037228e40138a430f710ee61ec859513360d943d38f450b5a351478d8d59077212fc201842f1592132427784f512320dfc6c180ce87730d945358009166a227c2ca887713360f641928837042628e452185f912be15bc0d28b0686ff20143658a7286cb0f64553400993822a1c4088008864b0f643e78b211549004e06b801311e10c560be8179051e20d2187c89f10ee1dd4246843f061319dc0dc42c785ba1d5a067c3d90b2a3b9c2cd84bf10be27dc2018147067a0d241a3832d085e396c3d38e7111322b2426480d91c2a155471689a50cb239f422b866b1d260b0c339887910b63a3c73c8e6507aa15e43ce8e0b15be033c5874291907e0ee20edc92515c5052e2ae8364823f20dc44e8b2281ef39c473e40d99ab21612051c59f0f2501e616382908093009450180a309061b2c56e80db006e11ac234805b14a60f6453584e3062e0c3c192832110da25841d88a39154227cc593807900922b6c38e826704bd028e012803714a61b2c5358add01b611ac4368a3915423a6c7a285791c3e396c7058cf90442342c68a8d590b363c6c77384e30176002c2d6873f0c7e1f6c5a58e7101460adc47b8d531aca35ec32b865f08ae199c2ae867310f224747498e7d134a3904715885912ce22546a28d4c81471b2c07c8511190901de37a854b01ed00de0ed80c515ba094406d84e30a3e028c2418473006e11cc24180c504a209741ec8b5105c60c54184865307120dfc55f86af048a09e42f680770d222814544881b0b5e16ac0898aab15b501de13c899b07b229ac23380d90bbe2b6c1338595023e2c9c0a5883a806f00dc1ec8757018a09441a488990486277c13c87ed0ff22b6c2ab89c30efd00de01b82450bda09e403b83ff15b61a442d5881b151228121ffc4730906266c0628add04a2036c1ec8a6b09c627dc23380370d5e091403b827915b603642ef40a38a3e21dc4cd81db018a2b7412880db09c626fc22f84f301460d241a3889908fe2bfa051cadd01b60f6427181db0a3e266c43b89bf08be13cc3cc80c504a227dc1ff86b5148e29ac27180a280ef09741ec88c90742099c593403787b21d5c2398483018a2b7412e820b051e22643fc8037063e2c9c03b897e8bdb0f644e8840d0c65177e2d589c30a8e190c15d85df0b2a20dc2b543ff87b227dc13c86e506ae) (q (ReplayFast.packedGroup 6 0x2872082c8ff01ed03b656e801303ce33e464180f905e62bc46ac82210176354c6b28921001618f45718d451a9a22544b3820f090e387c1ec8ee701ee0d2c0128f1b0af23d1433e865f096e396c22b81051d3603b470588591c5639044d28e710b3639f4333814a81db004c56e80ec820b23fc07b40ed82e2070c07640f78026121c4368ae301b629ac06c873f07b228743f185950f321e6c299874f08662b0c39240d981b2138c57140d9802611f40b5826501b221b407b890305e103de06c801308fa2b8c7a284871ab2351456e81e719f213ec1798af11a9a35846c185ad044202ec6a88d651af62bcc44a82851232387c7158e0b13ba15e47098e2715be2754005863f041e196433281051d363c6c773816301ee396c3368e650aba166c749891d10f20ad477688bf1d1e39c473c40d984ca041456e801308fa05ac0b88ae3069601d406c8ba912062a040728845039217245088adb0b7e09c406882d30ddd03667a285951d36360c2d68d5919f2088405d8d451aa235946bd8af315ba004c0f384fb05e62bc46a68895050a2464005863f041e121c70f8e2b0cb23b9c0b1841d1cb6115c77b856301b22c540e6873303f21d143724265820a004c23e8ae3090e036c773859b1d36360c2d68d5919f2088405d8d451aa235946bd8af315ba079c27d82f315e2353444a82851232002c31f820f1c3e38ac32c8f1b1e8a058c72d84571ce2199c2ae867310f224742bc82ee820b23fc009847d15c6121c6c185ad1ab233e411080bb1a8a35446b28d7b15e62b740f384fb05e62bc46a68895050a2464005863f041e387c71586591ac23c6c06d8ee70b36041470585791c262774713866515be27543348f4501ee058c7498e5b05863994339887910b63a3c7388e78820b004c57180db07b2121c4df888115ba11ac0b1899f113e1654148874514c213f4449810483b729fc4bd401b8036076a12acba91421076e00c801d0ef50606720866482d705ac4808903042505ae6c18add0026079c67c8ae316060bcc5788d59044202ec6a98d6512422bcc6a28d4d112a0a1448c800b0c7a083c2438e1f1c5619646b085ad08fa3c6c242847502d6138c74d817101b63b9c2cd841d07b216543ce80d10302076c13281f904a6382c59385791c2627741de8e270cca2b7c4ea86690aba100419e8e5b1ce23d1477b82548803166c2718e9b072a0e7472d8e651cfe3a4c48e88791ce239e474788bf1dda3d1415a41eb84a607aa0b5c16b07f3138c571416b91fe05aa0edc0d109d105ae012859b1b062b7400981e719f205ac1798af11ab2088405d8d531aca24845798d451a9a22541428919001618f410784871c3e38ac32c8d6107f2382c4ee86650af2384c7138adf13aa19a40ed8ee701ee3a4c1618ae302c6396c7328f451e3619cc43c885b1d1e39c473c43ff818a1af21fcc01303b62b8c2ca82910f3a0606068818085232b743ce81f984e21c6c068846b07b21b943c2828f0e9e0d1c169840f05250606138818082d703e42ed8271190503b60fc8adc8193211445740278fee09442ca802680eb138c2958afe80d7082c06486e4806f387c2bc856680272b8c271816b0e7e05ac035803700262b8c1a58a6b00ea23fc0094075864a03b2035c03702d629ac0098add15c60d2c47f802507f20f64235867d096627dc07685950fc6034444b874f0ae60534207840d00ea0ef403584a1049a19fc14843f9900a2404481869b0a02244444287f515d62a7c54d83b9950216543f1894303de0e2e4748a4a864b0f04068857285e321144d78a4914762294297850c84530f040688653105100de01b801315c60d2c18b832111fe1ccc1c740ed9202267201bcadd002605ac40280ed0d9621b44c883251d363c6c2bc8e1f1c162b8c5358cf90442342c68a8d590176002c6a285ad1aa218fc6b28d7b0cae197c738859b1202240c01b8911190a3b9c0b180f91cb60adc22b88f70cce35342ae889505e208a2192c907117629ca076c013120205ac481869b01da1d3445d880d132103b64d78013120205ac481869b17522b745b08ae3069620145358161064a240c4808add02fe2d841a58a6b01da21b434d89910ec606e2076c45d13ee21b407687e30b6e24c446b4325864a21b448089030d3626443b181b8864b058c22e89f710da1654187431587420ef41ca430f949e2972184c3a103550bbe3bc8e928523082c104828f106217fa0b5c01315c6009478d84e319f22b740b58ee702c623fc74d89031202166c2d68d59044202ec6a28d511aca35ec005863f1b062bcc1078e5b09c629ac6858d150af21ccc01b8c8501f20adc47b8d4d112a0a1448c865d08ae39c4333855d052208a2175c27912e61b92148c317064220a2114c57911fe3a6c2cd8e5b1e8a387c7158e41134a39f4749891d10f219ca0b5cae300260d2c5d489011206292442283d909c626bc5408a1110da244452383b7039214bc20c828f114a0b4c2ff40f3887e03ca024cd4d112900de3db80830371004e009873f15ba00dc57180db08d626bc00988050d9629ac0b084e302c60f6452987e3009216540b586b905222b8c40286cb14d605840b189af0d962014436822904fe2e0c3cd88250f2620dc349847080272b7401b8ae301b611ac70584e302c6396c20e8ee707b23d140128f1b00263a6c2cd8cf90442) (ReplayFast.packedGroup 6 0xa3c20884bf096e1bac2ca89af149e23d452e8a0b04fd158e0a0817f09ce2b8c2f4887107ae1f443de87c905ae0b8417382e9051e158c20886eb0b962b6c2aa8595135e167452384a704fe1e9c25f8a0b14b9158e1a4832d02b20f822aac9710a9b0ba4463454585ae29121a8cae3051e129a0a0c14104062b8a0a0cae30fa21ef427083e9098e0d4419e834915c216541868765029a05042c185e886a313841a8453d8b1e212a1f0c1b707c217da29bc8e50db50a6657184b707b20a620aac4c707b20552293c89906e510667328e7f0cda157433a84190c69149656d82790b5616ea140c5ab0155041601d81050501147e43f86b2894f2b8c31084a686cb0f64150c1bd0a060a8217fc53d05fe22aa008c011001e155c2a98a2f0f0109ee19e836483bb09ec03481dc88831104456451182ea1ec2287c0d315b914063fb87e304810f3e05d822119f104ae0958ae0871b1d7c1e7408b95c226bc045416b82d62b821bbc2e907190c9e1bb8ada80cb00440324095812a0c9a013c99b004d004e03e801284cb02a413244fb96b616e227ac8ff11b910c654089fe82cb01f4218414982920592114cb41045112863648990889f260c570437f8e7e0dfa165c0a514110666571844f094102ce1658198810f02cc04344f390fa1e420a8c15115c113c617186e6858f0fac16344d992061602261c9030b7912ce007862c878f26dc1e3423384663a120f9c4df05ae16fa00cc01d003207ca258cee71665124e2498ae089130b7417181ff05ba080444c815a890b1d1425f84a289032a2429b447f8e8a2a24250447583ae0b92238c5d715b90dde1e08376885310a4598842485430a8420142339d0e22e4119446995b615342f0850e88bf2b6c1e080690059112e2ab8a5a85730f5c27382e10571111e5348832888b0d4c43688a70df901c61a9807088832dbc45444378b1e16d2218c87b0456261a149c8ff152d06661588292831f063c0cc88d2885b0abc1b044199e263c0443c891d168e3a52208ca890941103e06286f685230a440de4035837a0a7c01a440d937e124204bc9bf0769021e04b808685330a645714405908a2924220437584a213620c2c1b706ea01960c28064880335346b3892087f3094431843c98b2a267c31143b98b9e0e3a1bbcadb036e032c030802c8367294c0d94365874e23221adc8e5124d0c9e050853515210c3e56d809d162506c60d88adc806f382c01b40cf9386033a0f9c1f315b9085e234821685e30b8437842ef88c21ff215cc45d0ff90ad656d8a890b560782154c69510ae107a153c73d0d6d0a6626383768523140c157842885130da41fb427d865a036a134c4570ccd096e13e822283c31c041e4416582ca21f4361415191fe29dc4b18150820b041415341ad9dee1074258416b88ce0ca4554416386062ae20a9c437092904760a981dc820b0aa415c405780a2015c193409b95b6046404d40ed82a610c421340db87822a0a06ccd451a9a06b203dc4e515c5016e6bb8966809f0fbc51a40138d362642003c3f910da004c2438add01da11ac06d890314d6009452980d915b21cfc08e80db14d600940768a5301b22b641f78ae306962b74009846b095e121439f8469120624041158a3915362a7c47f8ba900b6013c4f489e313de041405c871d062a2bb40f2800704b609a4144807b0f3e059c4898766809f29ac00980d901da016c06d8ae3069623fc56e8469004a294c2428ad907de12bc39f8b29120624041158a391d360a4405c871d062a2c9c0f2825b04d20a243cf817102d61f6c0da84a9009e05dc292411d839a26bc3f1859502ee208c44b89171159036e5718a6b01b22b7407680db08d60474738833d1cb6009428d8e9b0af2382c7738e1f0b363c6c00981e71ab233e411080bb001635142d68d510c7e35946bd86570cbe115c333855d1e8a058c5358add01b22b8c06d811d0a363a6c1488347002605c41288971008604e40e1416398de0ab4179867315e221e46a6891d112a23f208fc8590c15047653580d915ba03b457180db004a294c56c83ef0e7e047c535802501da294c06c8ad915c6036c56e851b1d360a4439f84691652004c24283ef00b602e418a8b2703c2096c08e826905121e7c0b8816b036a12a4021813512e200043658470823f058c4e684bf023e1832148ce1f15ba03b423585791c16356467c82210176002c2d6863f1a8a35446b28d7b0cae197c7388ee70b36009478d8ae30026079c64180f91e8a058c1798e5b15e2115c6a68667112a15744b3867310b221e4715873884cb025434187c281ef29244368ad881db03b407b802514d603640098763175224044818303090e08ac39f87e30b2a2a043b487970b6e23d43b185050a4e2bac0e28a9f1536210c42883b911b613c44dd8a0112f503b64368013090e03b20fcc7d70fb628d2076cae314d6036407680f706962ea42ca89af14d60f641b289f7061d07362ea8298820b08ac4ed81cd0a1903b653580d9004a03dc076886d1202240c11582f114d6036401280f701da041456e886d1202240c11580e50a46276c0e681c900262b8c1a583ab07320b4c4b841cd95b6201c1ad416b8f7e1eec2444105920e24241158b0c81db03b40098ae314d6036439f80f706962b74082825d01720c5423a848507b212bc5938aab03ca096c13482890f3e))))) (q (q (q (ReplayFast.packedGroup 6 0x21c404788710e8a0b8c085408f851e0b74085405f8092347c690872d002e029c14784e30392032c3aa83d31a3e036c19e834b15c2023c1e0805e811f0e4c4db808f00c217c4233816b034e067c06940db81b6017a085c0191392201436585d10aa622d43d288fb0a66215c0ea859f064625b2069c2a510bd023e26185530106023a053c6cb100a1d141a385ab16820e644db80a70fc602442e580d10d4e2a6c54f884d071e25bc4e5855310a2190c0c7864912a5029e2bb83c100bd027e261808f8a0a058a02fc8050aa627241c0885110a625bc02f858b0d3d017e3628512802f003c00b828e80a712043d5402d89021daa015c2e705d20a3a011c969009208dc06989690092080c53483d9011e034c4b4804901b2080c53483d9100a160411c82090b5e1aac3f18cf915ba017c2d78745100a1f8c1168225041208e40158201005a07542c7879b0dd610dc04f832309e61db424080a70d2a05341a3832d057a014c01181c30369017e22c838f10520e14570832d0b2a017c46387a10f4e31bc1e5855b1621023e40285810e8a08e4112822d0fc6042c3f1822d04122014196833d0696017c570808f022e26bc2ca86b5012a19343d380c082170e3c43686130d6a082c1048201005a111c2d5810a81f71c6c47c402d90e21dd4355820915ba1d1430c8447038a27242ab86ff000a00b43c481df1512250407384ab065a008c09c40e7838a12fc24d83b7149d034e4b4804901b2080c53483d919f22b744e580d3139625a402486cb100a1d142e5809115362a7c1e085ab1406154c321850910a2063c469895311d61922069cc8501ce326458f80d3022a31bc2d7802b01f60f040e3807b100a0f043a289cb04121aac3df886d11ae1bac21b8481068e0cb41c180430179071e40286cb0e8a1aac3f186230a7d04564b48049045a25a46428a690406039c4e58049100a0f643a288c3022a155c02f81cf038e0a3c501886d088e25f43cd85a30c3d18963cd84f28c4721b446b879b0c461bfc279462390da1dd4310838110a6106c427462190a221b4468461f8646107a268c32d0a55039e4b4804901b21b2c3a2880514e6280c1e087e313960f6467c8add04720824073865b0cc21842073cc9b01a631bc07384d110e20e0c30988d68c3321b446b4613886e1204375461190da1232038c8c705c621c4038460b886e120432545ff87822d0a10eca8904391606365874514e5097e2ac825e876b0cf41db42859492172c3a288070c86191c30786090c22184c3d183f703dd01266c18049050906365958a69031a22da0dfc1bf111d09f668a8af0843f01244b340d99a8a0364101858080430d1c13e401f80f6087a00ec01f0042007425b8364852b080c14a4309875e0c220b1c9c9076a058a2fbca69110228e22f6c9bf10a625422d2c55f0b490a060408adb101e1fcc4e182808bcf203c2d5881a8bbf35946bd45db95c60cf425b83db06a1175e20a8406849321044f582488bab387c2bc8afc8b4b16943d9419995c6080c0cc45d194d2246a2e4c2a5000d087634a821d10c916f606e88da86d316ac4e183688b4f1f8c29e4591913e08ac539456d900e16ac39e419995c6131c0cc445b8ada2b8a1b7ce8506de3a1a1f2c5910b4d08161028ae307ca0f9c478423d838a08ee28485490c8508c641b89fc840b0814570823d046e291a113c6d30b91081611d82370462089c57182050aea2b6a155c45b004a115214bc2970555169e32289650b4d08162de823d046e035c571823b15ba0814196834c8b7b03445718add047a1cfc2ca8807046e179c2de84bf096e23d42e8841112920d2c41d45d1818a1f8c2ca8ae315ba16f425f889709861cfc11d823710ca1a5409985f711e200040e681b88b7b08f411b85bb0e7e035c11e823b046e219434a85f7065a128a2ddca890c3516e60e28329149d16de444821489ff26c4390428d8372203425040f189fe0a3407881c48b4b0cd456f418383060b6c3c045158f2611fc3c544f987b206ac20340c187ee0ca428a81c480cb0304022806485772b6c2a989c9101e16ac15d444d8a0a28ea024c2031a8a012220dc693100a0fdc279440d82fa2572178c85112f10b864e2886b139d090e13c8805048507ce194885111fe10320d4c2090bed050657184e10282080c263833d09f105062e8844d09c21f443eb81410b9617641788adb03e623cc3e887bd0f92213c406885310721a1c29e8a0306a6110420d8a5514b2271c4dd894d129606a20b0ca89033105061f484b705c2117415081d509c205043e885e70f921f5c1788a6910da058446b825705ce0ba42b7444d87d2138417085e705e20cf42d2844d0412082c2c18a6904ae280c2db85d50ba214322dbc45d096e0a8443681d511ad113619e84e1089916961f484e104060d322c2c9e70e1116066ac85ad14d90b862f3817f0b962b6c17082e900790b8617085d909ce0bc4436814114d2000c3e885e70f921f5c2b782e706760e3c4e58a0f10aa2a241d6456f89ce2b8c19e856285c30b84571456783de0d5453e8a59108d158e571828f08990eb63a8833f8dd61232170c015051e139c19f844c8283139c2f482e905ce050457082e115c60cf41a842a1875a0a82170c4b715c505062e584e70bd20b8416b82e905ce158c43883d702821f443e48adb1752241457183510aaa) (q (ReplayFast.packedGroup 6 0x8f617182f30c7a08e411e407b840a01ea103c23b040d0dc672189a486d7390c4ea43619c8619921adce4113a900ce48c803286732464716430f90b200ca17fc3cf1aa10bee1e78d5280170f3c00540bb81763542179c0bb1aa50b8e05d800a85b7143c19c42d18a1e13ba15ec50f1a9d0ab615682f284930ab417d40f981f20bca095c3a7025507ce4f382488057173401541c18e7e16420dfc75d071904f644c813c836b07040df401185b20042020c747083500ee020803b08261022079c5cd01e50636166818c8353242c2f6419387ce06a2054c0a903e505be138852480cb0b44032415982de05620b2c5a30369041606682db032600f201fc3b3007d01460288104810302040b242b790de1282143c86b1041011602284e30e9225c41a3852a84eb0c34233426594d222da06dc63d01b508ce1e78d830466354c4e98af31a8a100211ecaf313a5036e06d89d2831329a42914045808a062416c8922847703e417d42399ab216b42ef42338016354c31e407b8e7e202c2e5823300f62122119c287072508a61528518844f2014247415982b20f72111ce1f1c4e20520ffcee70cd2157438b84b083cb2b6c1e081e4826325940838136818f031c098410f80c2043a092c1c7024907f6271840e83cb2b6c034830e83b7048c094857f0ab505ee0bd83e0816f132c111409b95b602dc136809a839f16ac4e18950838f16f446841c390d6235a0dac5930f3625942e241a7953e2a6c1aa41a39102243c19e88c5132d063e56f8aaf066a15820c6c3ab119106161588360808f06dc023818482c726bc1ad415b86e20dac0f2414b85ae137c22a413d83fe056c0db41358696128a08acae1022a009208bc2a51149045615284fc82171d6c45140f3901e154c4e2869e81cf22040c640db88022bca06ccd450801034e5248839099902d64db8598814f099c584409195da288c260861a811f11bc23c8aec80e30a9417f406388e213ba02fc475046500fe12984d708da12d2019c6590cba0cd4715402d840209ea009c0130f39008e6a2840080330ab415b401380262b740be828f00262b7400c802d10da008a016c01312d208d4024402381f2321400086cf14d2154c0b885130a5227242a9880f004500ae2a9880f138a2204011c69f0d310066009803319f2088456e820b113205f411a81710092342c4b48d1500322bc41568c6f01f232142ff83d31682194c19682c704f623241528ae114d2020c07989a302d5007e2d589c90c85006667c822115ba01245818d0b0eaa09f2009c01316820ab463780f9190a29a467c822115ba02e400c87f70fc613a449b8d0b1a2a272400f4019802603e4642880f00260ab463780f9190a29a467c822115ba008c009886d15ba2c0c1568c6f01f2321453487450412080c00c80f9190a089c5398aa113421b4444584ba803316ac4e48019065a0cf41a588c705c62b8429b8595135e26d42e987d30f260f9409e848c803303e464289c90b56080c1ec87450c1600641148537091a1e64106873d027a00b200cc74507b203e464282ad0406182c4e485ab15ba2c0c11385cb18de09d40158a9b153e00fc4e483d915ba1d14000885300320a3a01fc1b9007e214402f868f0479017e10180f9190a1454106823b07ed00fe2d582030e8a25644a88481034600fc3bb81330ed500fe28a820d0f2e01c42ff852c805703e464289c915ba2c0c1568c6f07b21d14048822b0002214c00c828e8047342c68a89c9003e172c2a985ab0c86182401188df10a221b450c40238c8e1d1428483f70a161db200fc04915e225743a2801f15ee277c2ff80830f6e0004450401f90da0f4c2a988b511a20d4c29982110b3e19142c789450b8900664a8807109020fd410640178fc616545408264802729a41ec8cf9044202ec0058add12d2354c06c80490c7a008c68582b70992017c64286630026003401f82e306fe21c4024875507a6005c01588311e36382c7a285790d963a6c70f8b410fc620143a282031a8a100410f865710b2197c7158e410cca39c400c833d099e272c30883ad0b1e007a00ccae11cb613dc4d28669003239f4773814a807f2d0405a81c90fc6201468f8d210e5a1c9c3aa83d30e8a1f843f6855706fe2614570859509b20ca436580630d26141418181b910a623444e589bb138e076c547401392d2012406c8cf90046342c15b805f190a198c00988050b0217fa009c969051e012406c8cf90046342c15b84c900be32143318add002e29a41ec8012803f12042da401995c22a0442283291421004e4028d1f1a421cb439381fd0a721d541e980190b020cb4268808f10da000400a87e30b0600fc00f886d100a160405c86cb0fc61d144e58013014e09744e580b90fc61d1403d8a9b153e0c542678b2715c213142ca860d097e10dc4bd894312ee039a053c7dd146a08e436c86010bfa213c09a8ae10fa6208c41f88aa803f007c29e8610803f20142c080b90fc61d1412e80a700f62a6c54f8315164e0f1426284cf0c1a2b8425f8595003d029e36587e3100a1d143ee8a39045a17ec4278a530d261d3c2258706811f09745a080b90aee0c541e284af15d9007e4a1897b12ee293a009c86d00261b2c3f18aeb01ca007c2c4884b0df9017e4b4804901b233e40118d0b056e132456e8a6907b21d1402f8969009220142c0405f80be) (ReplayFast.packedGroup 6 0xa161768f02850321e433c425b90f23c0a115ce7f1d29081e73e866a83fb0b8c31f400b801618fa0f7c63b0c7d06be171863c834f3d1434041959e8a0be20c9cf450885003600688028317176425d4185876a2b8a03fc4db04b501f603e807f0501057619d83c482a711940a9414581da0b6a08cc179032502a605080a881ef0dc421840ed855a0af2014c02915c5017e436805f0ee900a601483e315b901160258f1a8053138c02285ab100e1cfc01489c901ee01144e485ab100e1cfc0148a8906460bc407683f681ef0ed407b8905136a1f8c2e5801f07ee0f943c98145038903de1ec860d097e201c39f87e30b96007c21b88f50b71028e1ee82a9014503b640385cb003d011602283e315b901162718adb15ba01142f482e70aa9011656e8adb01da0d1c02284f112e103b656e8adb008a0f04278857705ba25c2022c0451d3635146ac8c8504760b8c2d6863f1c1633e407c82f30472195c2bc8e1f0cbe3c6c56e801715b63534057818b03fd032e24380ec808b2b6c0228adc809711742c18510805300a40fe8ae0805f2b6c05c8ae102320234088802f105900a62718add0052012c0148add0bd20b9c2aa8ada80532b741f18ae1074e0cf4062839513960f6425b87e909de21b401485cb100e15b400f86eb067e1c141b640299ab216b4642823b15c203144c280171e3633e407c82f30bbe0b8c179863d15c212dc19e8e9b094e00a400980231c160326107830f03fd014e1038af0802f2b8c2718ae3018a005c438825910ee261200bc053135e292400b84d90a3e169c3b18353037214bc0644081830a13c456d80cb01720fb40ae405381ee014c44085d915422684143890b121a08ac267873f0101056e12e825102e22b8419e804d08d6056c0d740f7818a06540d3886d0e7e03dc5d687e3010214342c481ef0b0a14cc220419595c6138c5718ae1067a065401441a795c62b741f181a70b56201c1aa8ae1074e2b8c19e84ed072a272c07b8a27142e14dc39f83ef067e1204208835f0b4e0a143e28a9286bf2b8c19e852a834f2b6c39f80f7144e2a7c54d8bad034e2b740228ae2834f27a44f681a6830b0fac0c2435595c62b84276840e81ef014c07b8a6883cb382c29f41dd8a6e1232029cae315ba0f8c02984df15c5014e0298ae303ba2b6c56e8513149221b42af41dd84b221b40298add108a144c52481dd0a9a02e41aa82e712e10776540873f11fe266c1d986fb0f8a0d4a029cae303ba2b841f48add0a2621b45248141067a2b6c4e488070e7e11c42e386450c1e1f8c02980be83bb2b8405c81dd03ca0d564c28ae283cb0b9c1748ae115c60cf42b141dd95c62b74402854d12e200040e0405380a615b20dac73f06a9062e009874882e7222c29081b88097172c3f1873f0b56201c27389c9003e2b8c1ef845d0062062c17382e90ade0a3c196835115c2104425f859505e2250a00fc5490c8e007a018c20902b100a61698ae115ba11ac15183a315c60cf456e84b707b2291c1af8031005220c40b981470096102a057cd590b5a0eb2040c7e301021c0c057415d890e2b6c1e0842d030a05740f281b502e607720ffc5791c3e28540c08ef7083a3b9c7a28e130baa0cd41f3859b1ce207fa1b2c12302520d9208fce0b1c3e15e408f455f900e172c00b857d095914fe70985d486d72a24502433586b60cd41b5453d9936198464c4163935e058c4f2414387da050a296c6cb14d22baa0d3c1a7088110c670f893b086104b6271812c8a531b2c29f45259c2a389c40a44498af21122025c04b0a05145657083290a2910c62bc85ea81bb03744f0402385e6008c10f4149829210c219fc56d067d028e3cd80a28a4724747a2873088e311c456d451388fa0fa428940b18b5e228a057c0b1015e1f7228ac58d120620ea289c17508c1143e18685a30645142e40181e28a1323fc59e416382c6141641b884e89ef28942d2412d87b204b20c7c18f1cc90f8668a83e089df1d145234355834a13ca065cadb019607940db415b95c20e8c0ad425595c226bc15282550fa9069e3f18355034e1dac2c7868306a504b619e84b70259135e56f836a89a32b8c25b8b3e899f29242868a3681db03b414844cd9a8a10021e2c2d30d09096e26283c504b500c615184b700610dc649d837086cf384c20c415b95c20a8c25b83670062056a0d3c7e303de069c2b3441b95362cd220cc33908350f9e72e841885170f9c14544cb85aa11521b3cae1054612dc1b3435f95c20a8c25b835e8993082c10482de897726fc0d14409870a10221b8c5eb103e0dc225ac8ff08cd12c626284c115d9128643a8932840b081422843cb8aae0f2a24dc4e3047d123e2c185e88317062c3d844759c2a157a210c42116c61092238c807130107c61688ad1024624fa0a9c1f102a51186230814a88db060419a836088970ab467c43859a160e1220dc5eb06e20cd619a8e2680bb2b6c1e0805c80cb01940db440999f20af21fac4e107be1152156c2ad15e223dc4c58018847f0344138823e806b13ac01a415b82b6077a092c9bf02490f86578881901f10f762d08a3c879f2b845408602879701a4383438b87160fda1d9c845133622b20e1c9bf03850eb66b0805a871b22043f340f981f22bc447b898b0d150e1611d8d1511ee0e0667c868a84b32b844228a8104aa096206dc63b01b5))) (q (ReplayFast.packedGroup 6 0x1734407801e81bb387c22440d794e22b6a015c02b1909035606a80d7110d030e571833d094d005e00b8ae2817b239c46d40b985fe08e205bcadb04e2117a059ca63106102c64e481dc81470efc26e80b681033c6c16d407f9dce19a44ad82c30051019647f816a80bb09840e2404b9e36159200bc4e3002d00760d288a2802f012c00e801715fe2b72025c17115b9011617b80f6803b01141048add0102005c56e82510d5a012c032801d133623fc022820b00ba21dc05c85ab0e8a270c24380c509e20ffc49b89df03c60ac416382a500fe05b454487e9083e0d7434a820d02d50206278832c80ff1bb431780dd01c215c200ecae115ba007402240758bce1a4c4454065841201141058065068e02ca02ec17115b9012e025801709c60314315825115b9012e05c8045002e031427184870406194c025849707b201741a588290b320efc18e830909a6109454486950bcd01761ec801709c60114025886d0ca608243a280c501722b740dd8251065a24dc036404b82e22b72022c045009623fc00b890f07b22b8425b84ab098e2b7405c85ab151209440b880c506ea24dc08e881b11161a4a025c04500960b8405c4045802e2b740b880b909c60ffc57f83e304f201fc03a85791c3e382c00b8d8315ba1ab4641823b1a8a02ec0d784170cbe0f8c2d68d590bbe2bcc271817115fe082c10483ff04f2079c43680b900ba011456e801710da138c0b88aff07fe09e43a283d900da0cf412c4045808a028a03fc74510da2724061405d8e8a138c570833d07b201b2022c3d90089012e03a886d0172272400b807f018a2b74356837504f216ac025853711ca18bc5038714809701d403f805d133623fc2728017018a2b740b8847706ea09e405c811d06e61d140fd80f907b21074773859b1ce215e470f8e0b1b061ab4641823b1a8a02ec0d784170cbe08e45798a150302199c10582091dee02f4544801303ca02c439b82c30cea107477b804b030a3c6c72d808081f321b45408a49108a1b0428686fb029214ea03fc07f15c213941ec8a4680ff01744c6801715ba1ab4128817115c2017405c89c907b212dc03f40bd8b560da4592407f84061d142d584e5018a265419e89370fd2223202ec07f07b21074773805d0b36005c6a280c51d36139477b80750af2382c70f8e711b0616b405e84771ab207bc20b865f01f2387c03a85791c16005c6c185ad1a8a139406280bd08ee35640f784170cbe01fc1ec8e9b0412082c56e86ad0096320c78d823b017608e457981ff002503e611f8aff190633dc523823b01f2396c05d84011a9a115c57984530cce047c0f2855d0e6e399433a891d1cf228b44608f131dda06b417b80f681471d141ec8e9b10da2724036849d03fe012413e8af914d21ad4051861881ef065417c40bd82e22b7203fc01709ca02f407b8017041608243a28e1f00ea15e47058d830b5a351427280c5017a11dc6ac81ef082e197c02e859b1d3602e47388add0d5a09446418937047602ec11c8af3142a0604333811b00fe2a044368915123e1b040b386890a66237c47188e1042203043b48a85150e055a03fce5b00fe3c6c1f4804a80ff166c009807e8237005c27280c5017a02e456e8251126e1d1443683d900da0cf412c40f795fe2b7205ec17115b901762728ae101ee005c27280c5017a11dc05c85ab15c20cf44e48745096e232c56e8251126e1bac39e805c81ef0f6452340c38f4a154c53486b5129e084436e407f9c3e01fa05ec17115b901fe0f2807e80eb02e40ad807511fe02f423d40758236138c03a40bd802e139456e817115fe03142728add002e056c08d8075017202a44e48375023a02e400b817104a224dc1ba820b04121d1426a88ff09ca0a5402685ab132a20c42ca816f0e0222342ab83f70186142c05e8793065a000424081b902661d9a03ac01715ba09440b880b900ea031457f8349126e0824418832f0aae190203fcef71ce203dc39b891d05ea399473c807e82b7138c0ad417587160c420b6c28904d5056e00b8add07fe09cc0ad411d9392178c2a7816e8103069c73280808237005c3568adc82230eac418839a819712dc17e84a68173005c56d86ad15b902c62bc835a80ff2304585841d00fd020615f8e79058901fe33a82da80f3202435040299dce3bdc20e82dc802f005c28d802880bb29a430c403588d600d2017cadb0172017200ecae309e2138c2ed401795c200a400b89c315c6179455081a3096e201c2d581c1119606a200bc01707b22b8a00bc73f002d006e0ef811d0379005e56d801b090e2b7400b8ae115c60cf412e80b9078201fc040802f003a046c228401d95b6007425b80cb054206f454484c108ca05b438e879f0162044200dcadd003605d45718adb08ba00a423e825104e20ddc1fa405f94d2070a00dcf1b15ba05c400b8251003600a4550805f0af22b847388adb04e22b7412881711c3e2b8c67c8221190a03e417981af083a3bdc72e8ee7025a138c2ba8239030a004c10f84c5086224ec10782a902b61cdc0c08e0b0cce384c16185d50cea39940d38e7900f20b164ad82c485f3064c15f42f18e060e32046cae1011a0de41b142ed823e0b8e33387370aba148a16dc1a71e260b6c15f42dd8502204a16dc56503250b164488192857b1074140425b9dda096a154ce1f0af2197a143ce8f0589) (q (ReplayFast.packedGroup 6 0x5fc00d84e5048e1fdc43b8ae1004e23fc2ca89a1153a2a645108a31142611741ef824d04a603d44ca801a81eb1aa41e489bf05d604a425384a50b760e2426082c908aa1a4404781150e1e076453d80f481d703e400d84e508c61e7205bc0f902fe360c00d84e51c1631bc1248e9b0f3a0f446a2844b017603ac06d840108a62bcc709830f067211b45208ae11cb60d9c12c859b1dce02dc334855d03ca39940f4891d148209647738ae10b3610741408e711cf223047768285024e06b402240f995ba1e745808ef7003613940b68e5b1b06382c2d68c6f049235640fe8417003613943ce810f13422b840b9844b05e6177c579830f08ae342c2ca88ff0f4e0964773859b083a3c6c6a28e7119f23534333801908a6384c1b38737058619d40d382bf032615947898a2d12b639e473284f7034603e4568417382e2126a087cd831c161e7400d84e5143e356463782490b5a07f420b844b05e6177c579830f1e360f640878a471dce2b842cd82b082db12dc19e84a682c7382c5708e5b04b2166c1b38ee705c5056e57083d9098e0f0c13a4145874a094c10b4129964226ac03fc837156500a62d1879b1145006e271886d005201fc5208ae1039a26bc2ca83df00360514501401b80fe006c0b9802900fe290457081cd135e16541ef87e3100a056c03f801b025200a20adc15b0a6a058c30e86c502d905ce5208ae1135e16541ef84c707860c343d3887311ca152c53486dc82db1a4c46c415b95c20ca40618303026a01040acc4bf149d051626383c3094a0c34590823111e904a65208ae10e7e26bc2ca825907be1f8c56e845d0bd20564174832d094612fc12a84370e9e0d4c256843314162b0c06386dc81db39c4171407f8052006c63782491e3621b4738815b14d21dd43658ee719f2013c1568a4705e62b840d7851b1d36291c570859b135e165472d82b70fc63bdc03f834b0186131c252830d164208c452840c395c216544d787a71406010426c816b106e0a3203fc41d0af2387c70584cd069a195c6a2865f1a9a115c05782ec80532b740148a411cb6006c70f85791b0631bc12484e10f3a118c225817f07a208f432f845715c2166c6a280bb0802353405784530862043c0f28e6503d2356420e8e711cf2166c3348ee70586256c14085ad1a8a3bdc5168f13008a06b477688c1050e3a6c2b481ef006e321451281a28053138c01484b7018500a6738801b1e36043c7738d830af2387c7058c6f04922b8472d859b00fe2c0456d8c83105607bc67c8e9b055a03b4179857b035e195c579865f023e115c10387370aba2474014407f9cb639c400d8d830af2387c7058c6f049235642d681fd082e197c22b844b05e608e4579811f15c2166c39b8e5b1e36043c6c18d451a9a114c0f28e651cf201fa087c3d909c6291c12c40eb98de353422540d58bde227c21f8172812b131c1ec8185061a07343f189af0b2a0f0c27e883713fa1da447a876514a206fc29a80950b9e213c2ac8adb03a60f04087845a80370354135801b09c607343f189af0b2a04b426383d9061a12941e18b21106e27f452888f50eca14d404a89e5018e156430e8adb0fae1f2442780eb078204cc102871081ab2b7400d8b0115b609ac0f7826b00362c0456d8c6f1c16166c2718c83105633e42d68e9b1ce2035472d82591dce092415682f3035e03b42bd86571b062bcc18784571dee0ae420e8d451e360b8c0a2816c81ab138c06a84b7067a1b9410d88ee8037006c15c8adc8037006c1bf84e3003609f41358add03de2b6c06886e504e20f642cd8d5918de09242d681fd1c16360c20b844b05e608e4579830f190a3c6c5238e711cb6115c6a28d4d08a6384c1b3873700fe39e473283d5144a068a00dc0b709c6006a05bc2b915b9006e00d82891c16356463782490b5a07f41358cf9055a0bcc11c86570b363c6c13e8ee71b062bcc18782b080372b7413582c504fa39c420e8ef70b96321411f8f1b1d363b9c094826b058a09f4738841d0b962b6c77b823f1cb6321450185cf0b363c6c74d8ee71ab231bc12485ad03fa382c0b8827100d202dc2438d45017608e432b801b18de0ab467c401b9a9a3584057830f08ae0b8c1b38b490236006c1608cf88253382c6ac8c6f049216b40fe844b05e608e432b8d0b1cb6166c67c8019052a3584057830f08ae0b8c1b38b491a8a068a00dc1290ab6001400d42c584d609f47738c6f1ab209242d681fd1c16360c20b859b1e36112c179823915e60c3c158cef71b063a6c1ec841d148e39c472d845705c60d9c2298d451a990a56637844b08122b5c64d8c990246196c49f42898fc614a213ec4e304b20cf425b84a684e709c42438129003509ae2718ae1067a12dc2534261828e13e211fc4e307b2291a115cb4704550886738820681a7034c0dc408b81162b8201ac1290069062e550818a8423201415b81fa841b0cf41ac839883830ef40e041fb837222ec34984f283e3321416841ef8b9a13d20f3c0bb035d077e2ab871083bb03441e0845883830e741cd41bb86b20d3c43041a987760e4a09bc329026d068e6858c6f15ba33e400c811a82df06042368331103905b64eb836682b721b4296411b99f2046a0abc6cb14d20adc072414981ba15a2045c3290115047627185be823731bc56883d305a207c4052855a81f325bc0798c84803f) (ReplayFast.packedGroup 6 0x1c6423c80250fee094c15284a902be053425f8a7f14f613e41e681d916361102031c3d91dee3b9c6c18ae11cba0cf425b81450442399425783651ce208ac73c80630586289433a80370ad224bc5168f13008a03dc0d685651dda3c6c143858308ba05fc1b783f501a71c6404740bf8ffe20443488a6910da1e643e28a4914fa29e41e686dd08821bcc4f885f280d30a9455b401d803a2b7202fca9907990076069805700be09fc5268a430b2a26bc436801b15c6080c3a280690eea29a430886b9138e26ec4a5894d003901a602f80570af2387c6c18e0b18de092400d8ae31a8a079c20b865f040602ec11c8af301a6004c05f820904162d0425b833d119603ac78d806910da26fc47f86e90ee901a674d81fe80bf015c6c1801b15c6080c63782491a8a02ec11c8af315c2034c05f85791c3e382c0f384170cbe08241058b41067a03ac78d805f1d3601a40ff405f80ae034c02f40eb87be21b422e817f0b0611543d68a6b11ad034e00d874515c6080c06980a50ab6024c17280bf00ae387c6c18e0b18de09246a280bb04722bcc50a820904162d040348e1303ca0cd4075879b07ca2b6c4d7809307be11740bf858308aa009415280f301a212dc19e8257041a232c3ac40f384aa05ac25f834b119600a2075cf1b00ae15e470f8d831c1631bc124801b15c635140f384170cbe080c05d823915e628540c086690f360f946428ee70b5a35645a08ef701d600dc51282d119f1034e00d8ae304061d1457084b7067a232c01440bf80ae292443680bf00362b8c10182590e8a034a05fc44516de02fc3ba40d3896e0cf44658028819b31bc0794071824e3212034cae3022d009e2cf802680af2b74571801b1682015a030c9bb12f5015e02b8ae300e21f8c2ca89af003608dc11682030412194c501837f00d2172c3fd86f115b60d2c19683c100c21e8412f40698036015c5718e711d36080c7058c6f049235140f380bb0472195c3298209041608d411b87e300e2165454a8cf900260ab4709802306720c3c0b780691d3616ac083845901a6272c45e406995b6077408340578036015c1018ae280af015c5718069019a360c7058d5918de09242d681fd082e006c6a280bb04722bcc1878e5b08ae3a6c1048b41125a004c7388106819b006c3298b4100e216544d780cd067a2b6c2d5880f0d76151c1f983b880d331bc0388d831ab216b402b853d00362b8c6a289af0b2a049c6428e0b022e384c0348249017608e4579833903fa105c187846d0a6a10147738209168224b42cd8ef7083a045478d80fd00e2006c571892d135e165402b812710ee14d42028adb01a203e207ece5b083219a473281e9058619d40d382bf032615947898a2d12b639c473c40699c160f5451282d119f1015e6c18e0b1ab231bc12485ad03fa105c00d807115c6351405d823915e60c3c07e8e5b08ae015c0348ee704122d044968e9b0b363bdc009841d022a384c20c8f1b1ce20b8a083cef7083a045478d816281fb006c02b8ae3168203343ce406995c62d042ca8745150217bc12c8689019a0ca456d89290f6e0c0a02bc0710b36006c7388d8318de09245718d45017608e457989af10ee04a464281171c16384c19c8d590b5a07f420b830f08da199c56d8745020e3b9c1048b41125a23fc2ca8ef7083a0f6408a8f1b00ae006c0388ae310ee04a43a28107125a1ccc07c40579cb6106439b82c30cea069c15f8653078203440c985651e2628b44ad8e791cca0f54512812f097e03f40d1842f090e01a402b8402825f351452887f709d2068a07ec1a302e201a407e40f9896e0f6456d8209168226bc32983db028a0cf40e080f903760c9c39d840282532b8c5a088ff0b2a26bc3a285ab101e270c35582a706522a2401381850d71049e2e686ba81e703cc0f841178026006a08ac2df0129043e33480ea820f16544d78a810d121b0428440eb883a399c0f482c30cea069c15f81930aca3c4c516895b1ce239e2038c07100362d04571407195c61e740388ae100360dfc066c65303b901c656e801b15c608241058ae100e203ac3ce407195c61e740668071003503f667c8c6f05a2068c091827281f30f6425b820b01a60a3c44c8061007a1e84150850314a6045c201407187b22b8425b88771342082c19e865301a205141ed81c1051e2264030843d0e32061425784c5096216cc0d5842b08ca101c038819f06661252066c01b15c6227c104820b15c2194c52480cc81d708040ee40d3868624e2066c9a10bde03ac0e48061019a1e8406940eb85fa06dc000860712220a942a0409588ba0f5c3fe401b80362b8a013c58f0c8a03f200dc027012a006c1ec8a030fc613945238ae10b2a26bc0e684c7078612941868b210462057a04ac0eb012a0cf414c409581d6009c00d84e515c226bc2ca87e3012a056c04980c701d221b413f8a070db903d65708595135e1e9c07a83f701820cac0838323061903ae00d84e501d60f6452340eb8036009c3e587db15c226bc3f1859513ca0734075834b0dc2174c0b5883703f503ae00d80270f961f6c2728ae1135e17043f1859513ca03ac25f84a681eb2b8419489af0b2a1ae40e28159026903ae57089af0b2a1cfc07583f7038a04bc08385f90f1e0d2c1b540eb95c226bc2ca81971752293a05bc14d09f1009e56e80f9148203e43ce80eb016e)))) (q (q (ReplayFast.packedGroup 6 0x91c78d825305ae0fd44ba808e80ff396c571801b086200e601c828f05360b1a023c95b145a3c4c02280f7035a15947768f1b050e00dc0a4403b9cb600846c18c6f0492351405d8ae101a22b8c56e8b3704722bcc67c82ad01b63534229803308ae3564534859b0b5a165477b803b0e8a011c3cc86910d6a19dc46a815f0ece09e44078ee70fee1e140a78787190a1074121828f034605fc3678001144a3c6c3868e150aa210640dc889f1d3603b2023cae3004200ec104820b1cb6360c63782491a8a02ec57080d115ba2cdc11c8af319f20ab406d8d4d08a600cc22b8d590b5a165400d83d908d601fc4cf889f0f9e1f540cb82cb0656001c2ad88ed12de007c64282d1144a385420c8e71008e030c78d404795c2267c57183d9083a166c2ca8e5b1dee006c39b80911cf2399457182090416006c5128e1500e2088c68582c7008d01fe57183d9083a08241058e5b19f22b74570801b1d3620c403c843100fe3c6c0bf82550555030e0bf84ca80ff396c63782491a8a02ec15680db0066115c570859b1ce23bdc17182591dcd01e601c832d109900ee5708add00420344372827904e200ec3488ae3166e1b543a180791b0635146378cf9055a35342298e5b049202ec11c8af30b5a342c00c8d5907a62b445128e150832036c01984570b36165405787cf15c210fc03f40af803611ac57183d9083a3b9c372827704ce3bdc74d8e7105c63c6c0bf806305ae091c280846f12ea094c44b8a23016d01e6534851f0f6900ee67c8c6f00422b7406886e504e2342c00c827704ce360c1248d4501762b8c59b823915e60ab406d8d4d08a600cc77b801b07b200ec57183d9083a33e463780191cb609246a280bb04722bcc15680db1a9a114c01984571ab22b74570859b0b5a165477b801b133e227c44087cf137e1f540cb82cb0656001c2ad896f11da2b445128e15083201c473281e91ce239e40488f1b006e05fc05786f4807700ec78d817f00c60b5c03c403b9ce2034459b8d450b5a00ec12c8ee680773a6c20e8e5b08ae360c6a684531ab22b842cd82e3083226bc01d8466815f1404074409195c2166c3348a6912b60bd433a8063034e0afc0c985651e2628b4773851f15aa27b410989fa80e331bc56f8071030d01e64ba824708de094c048403b85063852018c46b07b21c6c018828f0c1a00ec29840318e3600c419640218e7e2b8428d80d114d22b8c00d8021069615cc19289cb00f20f640778481140600a430c407995c62b8428d873f003600841a583250fc603442b989cb14d2165447a85b50c31008663782491a8a02ec67c82ad08022b8428d86cb14d2079c72d8ae300f2087c009820f0066115c0578a811dce1074571801315ba1f8c4028e9b15c2166c2ca8e5b1dee006c105823504121ad47388831135e030c78d82e308620c9401c8020815f2b8c03c8ae10f8e053439f85950fc61da42da88f515ba0074365851b100a034426c8a690036082c11a8209044a20c445880c7003626cc4d4883d034a0cb4396871b015d031e0cb8a510322170c06387130e1604cc07d83c11435030e571820b0036082441883d915c2144c15582a5053618141478329002222ca057c0110e1501e66a28c6f19f20ab46a68249017610043f1873f15c2146c40280d114d2166c2d685951cb62b8c03c84bf15020f6418685bb098a131c26080290b3a356405780a680f32b843e3814d0e7e1f8c2ca85b511ea2b7428d88050d9613645348ae3003601e44d78ae080f329440c880c700f21c4c38581330e3612cc50d832d0649029e00d8ae307b22b7423584eb03b6129c738841d068e0d247738cf91d363bdc6378899014e01040618f1b05ae052c4ba846f011e24f40f5404188d6141c02080390752098419640c3849202ec156840103ce083c6a68d610552115c171843116920b4405fcc8510da02c203cc0e314e9007654f801c80c705fc23040619a3e348429c851680af25044a288d080830b341cf81a8806b048c01a4037859e0bba00ec9c700f1006e00e801b04062b8a00ec01d1406015c01b801d15c2073400d874515c2106c43684d90b2a26bc3f18a690eea030c181890100820844052883f0f2e235c3ec89c700c100de571801b16822b8c00d8057003a00dc501886d0eea018c365886d0e8a055c0c48a490b12169c1a981f30881018e1bf8e9b1e3616b463782491ab207f47058cf900260ab4179823900460322029c86d11c6297c36e403790da29a402b801b0e8a007457184df07d20cf425b87e90052280c3ce88d7006e0ba4173828e806f034412b401d95ba3bdc00e801b0e8a015c57182030d6a02fc20e8ee7101e32143ff88110f3a21b43cc81d70af2387c6c18e0b18de09246a281e7082e197c05d823915e628540c085ad1ab208241058b410e66018c02b801b15c61ccc00e86b504f21ffc4088a6910da2d043a287030f0a19bc36e88e1006e165455d815e806f006c3a2805715c62d04101820b0412007435a80bf091e3c6c77b8ee7101e321434883d30f3a1e640eb85791c3e360c7058c6f049235140f384170cbe02ec11c8af3142a06042d68d5915c2397419e84b7023e232c1b2878d00a601240f281ff1d3626fc1788cf9128e0b447438a25006e043a031c44b0092384c0f2833500c616542cd81a3144a00dc0878f1b0b0611740bf83f50486) (q (ReplayFast.packedGroup 6 0x111a03ec20302b501d603e898f00e903ee5348321063a0c0456940f9849e098a054c0a9018a0eac52283930696272c4da40dd94d22b6c04180dc81ef113c05840f38052121422740ef8e8a1f3457f40ed95c2164c4b2851881d700a40e140e995c21e6c287844e81bb2b6c37180dd0aa6264c04b405d8ca2017206ec1d115b5036e0ba83f681ab220c01c407794d226645c6807681a71b3c5828212818f031c570402b94d200aa068c06b07f101960328ae0819b1afc0b5409589c2025426485b0817f090c05f40bb95c60bf425b8031119602ea065cadb103606d42d781130796067401a40c9870a360c4eb8d450e5d031e4cd84b48173360c5798d45017101a6281806880f319d403c40698c0a01a441d40c38eaa1d4c4b7402b80560e1205fc6b50481022657186e50a4e02241a28219140902ee3a28028806f387c49d803680af015c17d4081923a2c2c04040378af200da05bc2d9125502be23a818e814f1df45658e791182028e773809184b60af402282bf03261074023407986ce01e2047c3d9061901c653489b0807728543be84d7007e00ec2ae8e5d0cea166c03c403b959600ec115807081030bd4040407595b6203c4e184b707b2066404786b5067a061446580750569023e56d880f0b56129c0b083410bce1a440f0403b9ce200ea038c55d00e101fe2ae807e80e319d403840818cf6020200cc0190f3901fe33a80798e6e01c6022891d057e28b4023819280c7120c13780a280af0e1411d83e080973c4c0ca40479e26012a022cf1b034d010678d84b8807f0604103403b86c2081a01bc1810ccd00d613c81cb03bd00c60658ae2801f2014175400d801e0032004ca9d0011006e06d82a88013299c004401995c600ec00c801b006e0dfc01a801b15c600640188add07b20a8c25b840308d60a2c01d820b0e6600fc1ec833d030a20c42628413038205740d588990e3100ee00c803115c60f645234039937e1b5c09281c510a62acc014403595c600d400d801901aa00de104820b1062047201ac01900622b8c19e84b7094d00c62718ae2804308a4003401f93ea27a451d401995c6138c570802101a2360c2cd8c6f0492351405d8e5b15c63bdc00d8add19f22cdc15682391a9a036c57984530066115c00c834b11fe15cc74d8e7107820ef4218801f15020104773820b041210741ec846b095e20c417183991e360ea40bf80d30295007e570802101a22b8c56e8b371b0635146378cf9055a35342298e5b049202ec11c8af3003223fc00d834b0ae60f042188e71120624041098e9b1752036c019845714d2166c2ca8ef7083a0f6400f820b041220c441e8519054a001c0318f1b05c63b9c2f789ed13f2113200fcae315c20d2c56e8b371b0635146378cf9055a35342298e5b049202ec11c8af311fe006c2b983c10862036c01984570b36165412c80ae8033396c0108d8318de09246a280bb15c203445718add166e08e45798cf9055a036c6a684530066115c6ac8a690b2a3bdc00d803b097e2a0477383d900321a441e9801f113e220401a804500fe1d1410582090d6a203c64282c1023600c478d803702fe0b54155824305361fdc14788cf0392060c04781b880632b8c56e8b371b0635146378cf9055a353422985ad144a38546428e5b049202ec11c8af301b600cc22b8d5915c2166c6c1801b15c60f6401a8ee71dee31bc01880391a16088c06e810e808b2b8457183d9083a396c6c18c6f0492351405d823915e633e415680db1a9a114c01984571ab22b742cd85ad1dee006c2dd81730bce39c46858c850cce068c5128e1508321cdc1618675030e20547328e79008d007e3cc8ae1150211ac20e8ee7097e166c72d8e9b1ce201043a2820b04121ad401c8831086225d41718f1b02fe0fd438c824308f21fdc12980b70ed90066570803b15022b8c1ec84bf15ba006c23584eb1dce00840688b371b0635146378cf9055a35342298249017608e45798d5914d216540ed8337008a267c44089bf00321d141058209003e3c6c01b817f05aa0aac15286050652152c39281c700ae03a44a3810a803f2b8472d80211b0631bc1248d45017603445718add166e08e45798cf9055a036c6a684530066115c6ac8a8107b212fc00d846b09d6076c03f8a691ce22b842cd8667083a3b9c2d68d451cb62b8c77b801b0e6e0b0c33a81a7057e064c2b28f13145a256c73c8e650072387c2928a25019a070a00cc9bf15c2267c57183d9083a396c6c18c6f0492351405d82ad01b600cc22b859b0b5a165477b801b0b7605cc1648e711a161d5400f866700322b446428a251c2a106403887371cca0b0c73c8675008d0116570803b15022b8c1ec84bf15ba006c23584eb083a3b9c72d80211b0631bc1248d450176034459b823915e633e415680db1a9a114c01984571ab229a42cd85ad1dee3a6c73886670aba19d4048820b041200c44188d0b00f2006470f843105c61cdc78d891d02fe28b41558f1305360a7c022828f035a041477681bd1182075473c8e650a4a289405f811a812300845718ae100762a041ec84bf1b0631bc1248d450176034456e8b3704722bcc6ac8a690b3616b472d86e5061a16ec13b84c1014e04c40b2408f8aae025a020ce711d362b84540846b07b2107477384bf1cb61b9418684a704ce09dc2608041068e0d24218889905c6) (ReplayFast.packedGroup 6 0x7dc4ce401b95c6131c5024013846a131c502401190da005c0038ae314d22b7412883a7126200440098b450e7e18640148a89076d004e3658a6915b604145698a8b028217840fc85dd02760fc2008c3a712622b8c0038a69046a04b439f861900522a24502400d86fe001e5718e1f15ba09440628d83020e35642d6800b00221b3c35780ef00260d5c12180b90412082c4e982a900360cf424f849d065a39c45708e5b017e166c21880370e6e001c56e825100221b3c0628ae3003602fc19e886d0055001e77382c3000e1b3c53480c511020e243f08557012e18e2003ce9b123a001c06283ab1062003401c83930b56040c56d40079c1615e4436877d159639e446080a30b0611741fa87e10ce2001c2ab83fb00a2111c2118624807309440628243075620c4006803b072500ae5708a810eea147c28a8212803703144368d83020e16b46ac800b15ba2b8c00886cf0172274c154825104861abc00980ef0d8e1b3470f8e71017e006c5708e5b0b360c0c21880370e6e00ac00d8ae115ba094400886cf018a2b8c05f886d0a3e2a04027821280573b9c161802b15c6031400b80110d5e082c1048add04a21b3c1ab81110a560374081800d113e034a015ce0b0af21df45658e7912b600ac3ba8a690072031c1ec848080573a6c03688c107be028a00dcadd04a2041c00886cf018a2b8c05f80ef14d20e9c49884b7119600a430c4011802e041c2d68d590016360c5718a691c3e2b7412880c500360d2c19e8349068e39c45708e5b07f2149c44c89df0b3609e4104849f017202fc4e982a904d2017c77380111c16047c2bc886d0e6e0b0c0158e9b123a01a4571801b1ce20cf4570859b002e2b7408380c506920d1c44c80b91cb60d2c1fc89df0a4e082424f8251017e017c008811f0e6e09e40158e9b123a360c2d68d590016274c15482691dce0b0c43680a50b263bdc20e8675145a012c15f8193008e160c3f0855700c901a622380b10aae32143fc83850b060124053402b95c221b400b8775065229a4062899b00560e240e1803d0b2a0754034401195ba09e45708ae3002e03141d58831002200342ca80a900ca22041c981030f390196534870b15c2266436e8329018207140d0819b107605a40988a871575017e0e48ae10a3e2a040f6886d009f1dd428a403b820610d2015ca6915b6020c2a980e704ca271409f869901e2147408087ef131e126200fcae113361ad4032401b95c60f64062886d002e1dd42bc802b1d3639c408385ad1ab2002c6c18ae31c3e2b7400f8ae11cb6166c00d803b0e8a082410586b50a5601b46a283291c16240c48082ff082e177c32f8af304d2047c39b891d05ea008c77380210122230473c8acb0efa004a01dc01f15c2166c72d802b1d3639c406281070b5a35640058d8315c62b7412885b1048a2814039803b003e096201dcee704ba351417f85df15e6083c15482690aba1e7418a8267087200ec773802b1d362b842cd8e711cb6360c0838d590b5a005c17f85df15e6002c10782a904d215740628573021232141c2872f13ae10c439b891d0502011415f8193008e3bdc516403b823e1cdc48e8281008a0afc0c980471dee28b2010cae114d205fc2c1845d07ea1eb41c88619136e1bac2c984810041008e5708a69108a2a0448887f50aa2237c1a9870b01821bac0768169150e2a144d683cc80372b842cd8e5b0af200ac74d8e711b062b8c00b8e1f15ba03146858279101e003c25e8c850a56351411d838500ae382c011801b0092047c134877d0e6e2b2c48e8e7905ea230412c80a2803f041c5718a69074e24c400f8a470e8a1ad430c86eb15120eda00fcd83020e35642d680171a8a0bfc2ef8af30016083c15483a712620314436857900563a6c7388ae31c3e2b741288279101e003c12184bd190a1d14104852b02fa0324705801f1dce107477b803a803f29a4083804f003e1f12027ca690176186201fc01700ee29a42a8813f0c42030430785f5042900ae571802b007e23fc57083d9020e2b8c53484b7148e1fa43a286b501d500fe57183d90056005c083886d137e01dc5718a69007e00ac00b810701ba031443689bf00ee2b8c5348add0e8a121423f8aff105e128c0be804f000210fc559404f836e12dc57080c7089e266c348888310362acc2d78837158a021201fc6d5007e070c5448481076e113a01fc6d5137e00a406a402b802e03144368107137e01dc00480dd15c629a456e825104f2203c0078243097a0344035874502fa00ac47f898d15c2013c57585f7096e215452687e901b6228c2d7806e80572b8c1ec8107002e1ffc0628ae304f22b7425e80dd01a201ac00782090af235640158d830b5a0bec2ef8af31c3e012449d8233055221b40048e7114d202f4705877d09ae00fc02f810715ba031413c84bd15c6005c06e80d100d6003c3a28251048605f4407886d137e01dc53484b710aa1fa401486d7038a0fdc45185af0b5201bc534801f15d61a2407289950c2a15442db405f95c2396c2cd8acb0e6e39e44ad82f5083a042c570899b15d6054402f816682173b9c1408045057e064c0238ef7145901be14e84b7080601bc12e84c50856104c36f83870c6d02f64df886d14d22b74298829b060a215c05e410795c62b740628203081a20bc19684c71409041656d880b01ad03f64368a69027e))) (q (q (ReplayFast.packedGroup 6 0x15423986df013a10ec24482968003360c571800715ba094406280171ce200442cd801b1ab216b4005800f0412082c3298d4505fe08e4579820f00020d2c19e8347065a396c44c8af70fc202fc1218c830aae0e1477b8049012a1074019826900122b6c4e1877e80133a6c00483ab001a382c773836700fd00262ab839313961dfa000c01b002e2b8c0078d4505fe08e42d68d590016360c579820f000e194c008859b1ce22b74062801515c6001c0078653003a09ec72d80110b3639c46c1801b002e351417f823915e616b46ac800b041e0634705830f04d2082c56e8af7119a0a3c14b8001018a266c47f87451dee025420e8783054a124c4af89650026002443b8745101e16ac4e186b5003e03342a380e11486293432181a513721fba009cc85070a01241b387370026075c3cc83190daa1e0c1528279171a230c2d7878d1196165459040159d361bdc295884d1cb600547058c831dce0c3c1c282691dee01242ae8095083a01e200ec01115c6003c00d8adb101e270c35a801d07b2061430684bf018e151c3bf400f803600447388d8315c6001c56e8251018a16c457f882f048a13ec502817d00e600c472d8021002e342c00d85ad1ab2002c6c1800715c62b7412880c5105e13ec0088a05001e00740c68e0b082e23fc57f817d0062396c54485b10b3639c477b83d9083a129c0798d4505fe08e4579830f04d2008c5718add04a2031441784fb094e004400d8a05001e007443b88ff0d5e2a2412280ff0bce13540e780cf0d2a1a4434988570652000c012899b010e021428185970842172459040258a4e00040dc87ef0a85008e64283850e5e275c1b3873700260f4c3cc86910f1616bc01184bf04a2031441784fb0d1a0ff42cb82c7010a149a011cee7058619d402282bf0326011c516895b1cf202bc5128ad119f21a2a010ce9b0b32008c4268201010e099c00383c1074201cc54480c50d5e2b74571825d07b2130439d85b30962119401084250d2a179c49a85af0b46021406f810d061600d424584948047005c68585ad1ab2002c1d58e0b082e0e8456e8ae304ba166c641838500ae3bdc11c841d09822bcc6a28061061e1cbc13489d706ce1cdc04088c11cf202bc5128ad10d1633e2010c465055e0c1c24a815303e9004e2d68017070a1cbc4eb8e0b133623fc72d859b1a16004c0618ee7058619d402282bf0326011c516895b1cf202bc5128ad119f21a2a00ec8ff15122b6c2f389c30d22173415a401b95ba2b8c12880c5040620bc27d84c71409005657180070ca617bc0628adb101e16ac35a8013016a1664295838f001a272c481830301561282009c845150223fc2ca856a80232b8c0038add018a2b841d3833d0dee004425b88cb002608241058653005a1fc456d85e70d2a0f641ed8075113206dc0e780cf00b21f8442b808d063e0aca009cae115c612dc19e84a680232b8419e80c5040610342688015011100362f7812a800f001c0088a0310da005c68580110b5a35640058007100a1cfc571800d067a2b842cd8e5b1ce21b2c5348e1f1332062c74d80210af2008c0098ef71dce321420e838500ae03640128ae3002e29a400386cb0022201400683d913321cfc56e802b03160d1c1a48899018a0eac059801b072612fc00e40259c16195c32f82690aba19d401280171a16004c642805715c60034003838501b229a43658805067a0f644cc873f0696087c07a4025823e1cdc48e8a2d008e01040c982be8043005c5348007100a1b2c571800d13322b741a3834911320cf4570834b08ba00844db837d02d60fd4152802480432b7400b80070d962b8c006833d14d2004440289990e7e008c22e83e90056062c1a3834911322b84062801b097e00741c982e90b060a3c0bd81470bae023a00ec33d15c20ca41a3834b14d2272c1c189b50592124430c83f7151216ec42b81d509e60a3c211803d0a05006e19e834b0115004e571800d000e007400b8805067a2b841a586cb14d2154c3b880f7139202c43108053150a29fc02e816480232b74571800d068e0d2444c833d15c2005c00386cb14d20944062843b006e2b6c442855315a61a4c04f400d802e001c3658ae314d22b74128800d1362280c56d80131689003673880c510da005c00386cb15c629a470f8add04a2003474d801115c2396c2cd801b006e35642d6873f100a002c4cc83290072382c2bc8ef700463b9c20e8027002e001c365800d0022031456e825115c621b4570801b006e1cfc4028a6913320f64194803b0412082c010403b95c6005c53480070d96031456e825110da2b8401b880507b22664194873f0822129c01484bf0c3207141e3883f0b2a1462013cd4505fe177c32b865f04d2157433a8045057e064c0238a2d123a1cdc08f805b0e5e0e1464284d91392009c3e0402395c2147c5408515004500e600b8a6910da001c365800d00222b844028999003a1cfc1d580b70a8a291416989310b2a00fc3f184d906a212fc3e389430ed221444da8a3302ee0e2c54d8696806f1b2c5348203168a092c56d82790aa62b4c4e48a8b09861f0406b810110a604843e887bd0b16131c099808f0edd006e0088ae1018a21b400b80070d9629a411782350e7e20144cc801b140a2a242538029097e0d4c07e80b10c321fd42ab89cb078e219c23385af044e0c0a015ca6915b6) (ReplayFast.packedGroup 5 0x23c2dd84150196101c54f8a67159d003657083290c2e20ea005c00115ba2b8c00183470692226419e8ae1001e005c365800704a20314261800b00262bdc1e0832d03a604640a388750d2a003400885870e6a0ec439580e30f5206c2009c00f0002005c00680930142006a008c6cb10e2080408c81470d2a161c39a872b01c606cc38a400d95c60f64001833d15c2000414980090b56130c39f8a030696003c003800d136e0dec233816b16fa20dc35c85d301d226f40e48b42801b003c00080090e7e2b8c001801714060f640038add067a2b8414983490696031400680150726194c100808f043a0462006cae3000600040048a03067a0d2c045400b95c6000c19e8ae100020a4c0048a0315ba0d1c1a488990696003c00380c50756013416685950726272c005854700f5002e2d5873f15c20ca4153883b1512023c14785cb00cd002656e825115c6000c1a3834911320314101824b04de10ec56d80f9067a2b84007801700021b2c00384c7052609741ec8489027a27cc02187e10356155c21386950e0e209c535842906360ec4004807d0e450026395813880072b8c1ec800715ba0ae420e8ef7018a004c2cc83ab1c160e841d780b51d36004472d8ae10002005c685859b0012356450185ad0e7e002c0018ba9095e351417f82390cae0034571801115c2000c1ec800f002e00040048007018a004c00e85ab0d96272c1e0846906061a4c2e8401d871e21c432984110bce1a4c3518302801b2b6c6428af70bfe21b41c28135082228143978e71097e00a4262805b00c20c3c134800d0d823b9c00f400d949e0712001cae307b2003c00b80010012280c00380c5002616641d5873f1a1616b46ac800b00222b842cd8add0572107477b8e0b016a3a6c72d800d1dce351417f82390cae00541c7865301d239c40618021000e03140098011016a005c000800914062b8c1ec800f15c22b7439f8015071e194c25184bf08ce000c0508a0501d2087408c82010036021c281801c804332141c2872f00b60c3c134801f8aba19d402282bf0326011c516891d0e6e0d9c5a48ad10701007618983170849006e3658a6909fe0aea00ac6cb13960f0456d85ab14de03ec0568a89026d0026571800715ba005c00086cb001201c400380c500262b8c1ec80110406131c56e800902aa02d4007801700021b2c03e80030a8e00541c784890132140c148842714d6299200ac007002e2b8c00083d915ba002426386cb01f5004e000837e8013080c56d826d0011004600080c5000e2b8c37b837e801f2014000400984ba2b6c57b8251168a05e419683c1005e026c0628155098e018c1ec8291037a)) (q (ReplayFast.packedGroup 2 0x74c570825110da1f8c4d785950a6a1ebc282862880132b8c003800b15b600041bf8396800b2b745718003000e002c56d8af7065a046434a814705720d1c14783491132050c1a5833d001e0004004873f03c603a406288010782280c57086cb06520714002883f063205ac30b89ad134e00341e7886d097e) (ReplayFast.packedGroup 1 0x6400084e315c5000656e8ae300060d1c1a48899002e002c56d8009000e2bdc19681190d2a0004365800f000a236439a8147067a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408400080a00000a0900020000000000000a0084000000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408400080a00000a0900020000000000000a0084000000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408400080a00000a0900020000000000000a0084000000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 86, 91, 101, 103, 157, 172, 175, 181, 183, 205, 207, 215, 230, 235, 242] 0x408400080a00000a0900020000000000000a0084000000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
