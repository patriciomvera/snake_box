import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x18ff1862e)) (leaf 0x1de2bc4782f)) (.fork (leaf 0xba1642a845) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfe1ec3986b) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1d236464889)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12681c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1021842f851) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ee39c638a7)) (.fork (leaf 0x16228448889) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1a233c48851)) (.fork (leaf 0xde1ac3382f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x610a212422843084)) (.fork (leaf 0x1622a453889) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1722d459835)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ce39471863)) (.fork (leaf 0x19623c45883) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1a233c6588f)) (.fork (leaf 0xde1ac2582b) (leaf 0x1298a2))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15629451883) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ca1a432825) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b22644a889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be35c63857)) (.fork (leaf 0xea1cc32855) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x7a0d416825)) (.fork (leaf 0x17a2b45282d) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 63 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 90 [89, 92, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1622bc48831)) (.fork (leaf 0xee17c2c857) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1be36c6789f)) (.fork (leaf 0x20220430841) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a23346284d)) (.fork (leaf 0xe21a432849) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x14227c4c821) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1c61ac33863) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1aa2744c895) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e635c69893)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xda1341680d)) (.fork (leaf 0x1762bc5588b) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xc21742a81d) (leaf 0x11b806))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13e2444788b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1da1b435865) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023f460881)) (.fork (leaf 0x1ca2b452825) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ce1dc34867) (leaf 0x124818))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x114a27)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xfe1dc39857) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x20230440841)) (.fork (leaf 0x1622bc4782f) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x63e)) (leaf 0x1622bc568a9)) (.fork (leaf 0x1aa15422815) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d21a433865) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x17a2b44e83d)) (.fork (leaf 0xe61ac32863) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfe1bc2782f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x18620c21803)) (.fork (leaf 0x15e2b4558a3) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f22e45a839)) (.fork (leaf 0x1b21642b849) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x19a2b44688b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x19e32c4784f)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x123816))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1d42a835) (leaf 0x107607262))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xda1ac1682b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(finish h)⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1762d459893)) (.fork (leaf 0xee15c29847) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x820c416811) (leaf 0x116a2b)) (.fork (leaf 0x15224444809) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ba3346284d)) (.fork (leaf 0xf61b435863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1422744c821) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x19631461883)) (.fork (leaf 0xea1a432863) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1e23a472869)) (.fork (leaf 0x1ae27c4c897) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ba35462855)) (.fork (leaf 0x1e61dc39853) (leaf 0x1308b0))) (.fork (.fork (leaf 0xde14427847) (leaf 0xbe15c0f817)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1822f45d89d)) (.fork (leaf 0xc217c2b84f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1a233c66851)) (.fork (leaf 0xda1942682d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd214424809) (leaf 0x4e01c)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1a232463889)) (.fork (leaf 0x1ce1dc37867) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227c4b81f) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1ee1dc33837) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe615429843) (leaf 0xde1ac2784b)) (.fork (leaf 0x15e2ac4782f) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2b9)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x1aa1642a845) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3746689d)) (.fork (leaf 0x104a07) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x19e3346588b)) (.fork (leaf 0xe21a433865) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1e638c59873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x17a2d45689d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1a625449883) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1101d1)) (.fork (leaf 0xde1ac2782f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xa213425845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722c454889) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ea2d44a835)) (.fork (leaf 0xb215c2a819) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1e639c718c3)) (.fork (leaf 0x19a2444688b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x19e32c6384f)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xeadce252))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1662ac51883) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ca354648c5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21d432835) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1da2b44682d) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(start h 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1e22c456891)) (.fork (leaf 0xb215c23817) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1be35c6789f)) (.fork (leaf 0x14624c41803) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1da3446688d)) (.fork (leaf 0x1d21a432849) (leaf 0x128820))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1822844f821) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x2023045f8a1)) (.fork (leaf 0x1c61cc35863) (leaf 0x120890))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1d239c64869)) (.fork (leaf 0x10f195) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1aa34c62855)) (.fork (leaf 0x1e61d439863) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xba1540e815)) (.fork (leaf 0x17a2b45582d) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1ba1742a84d) (leaf 0xb956b236))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19e2bc4888f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1a233c668c9)) (.fork (leaf 0x1da1b43584d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xa212422809) (leaf 0x5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x2023c4768b1)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xee1cc2b837) (leaf 0x10c611266))) (.fork (.fork (leaf 0xae15429843) (leaf 0xbe15c27847)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1622bc56831)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ba3346584d)) (.fork (leaf 0xf21a433849) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c22844f89d) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x17e2ec5789f)) (.fork (leaf 0xe619431823) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16a2744a893) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021c437869) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x19222424809)) (.fork (leaf 0x1762b4558a3) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17e2ec5983b)) (.fork (leaf 0xf21642a849) (leaf 0xb5563234))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1d239452865)) (.fork (leaf 0x15a2744680d) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1de37c6784f)) (.fork (leaf 0xe21b43582d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023fc7e881)) (.fork (leaf 0x16a2b4548a5) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x19e324638c3)) (.fork (leaf 0x1ce1a433863) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1de39c678af)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1b23544c859)) (.fork (leaf 0xf21dc39857) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1622b41882d)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 88 [87, 86, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e62ec598a3)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1922a444809) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ba3344684d)) (.fork (leaf 0xf61bc35863) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x340380600a113826048020) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1a632c61883)) (.fork (leaf 0x1ca1d432863) (leaf 0xcd593242))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1d239454869)) (.fork (leaf 0x13225c4a889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1da2c45688d) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xfe17c2b81f) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ce38c53867)) (.fork (leaf 0x16224447889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c234467891)) (.fork (leaf 0xe21bc3584f) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x72064)) (.fork (leaf 0x1101a7) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b232462889)) (.fork (leaf 0x1ce1dc33847) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x17e2844f81f) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021e42c839) (leaf 0x10e615428))) (.fork (.fork (leaf 0xba15429815) (leaf 0x20238440861)) (.fork (leaf 0x15e29c4782f) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 49 (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2b5)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0xea1642a845) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1c23746689d)) (.fork (leaf 0xf61cc3583b) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x19e334658c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1e638c698b3)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1021842e851) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee39c53867)) (.fork (leaf 0x1a22c448889) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x640a813024043084)) (.fork (leaf 0x1722a452889) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17a2e45a835)) (.fork (leaf 0xb215c2a849) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1e6394718a3)) (.fork (leaf 0x13a2444688b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1be3446788f)) (.fork (leaf 0xf61ac3182b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16629c51883) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ca31461845)) (.fork (leaf 0x1ca1d432825) (leaf 0x122894))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1da3946686d)) (.fork (leaf 0x1b22844c889) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee35c4b857)) (.fork (leaf 0xea1cc2a835) (leaf 0x131832))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x15a29416825)) (.fork (leaf 0x1da2f45688d) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(start h 2 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1622b454831)) (.fork (leaf 0x1ae17c2c857) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x14622c41803) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ba3446688d)) (.fork (leaf 0xf21a432849) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1c22844f891) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x2023045f8bd)) (.fork (leaf 0xe61ac31843) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61dc3a873) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xde13c1780f)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xfa1742a84d) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x15e27c4888f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1b43582d) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023c460881)) (.fork (leaf 0x10f1a5) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ce33c638c3)) (.fork (leaf 0xee1bc33863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023c4768e9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xee1cc33857) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xda19426845)) (.fork (leaf 0x15e2ac5388f) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1622bc56891)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021fc3b86f) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1a23346584d)) (.fork (leaf 0xe21a433829) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14227c4e891) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1822fc5d89f)) (.fork (leaf 0xd619431823) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16a2644a893) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e6354698c3)) (.fork (leaf 0x10616f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1322240c809)) (.fork (leaf 0x15e2b45588b) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17e2f45d83b)) (.fork (leaf 0x1b21642b819) (leaf 0xb4561234))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ea3a472865)) (.fork (leaf 0x19a2744888d) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be33c6384f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1131c5)) (.fork (leaf 0xd219c31847) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ba2f44e895) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1b235c4c859)) (.fork (leaf 0x1ea1d432855) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xde1ac1782b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 88 [87, 86, 72] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e62d4598a3)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023846e8d1)) (.fork (leaf 0x15226444809) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1da3746688d)) (.fork (leaf 0xda1ac3182b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1c22844e891) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x19631c61883)) (.fork (leaf 0x1ca1a432863) (leaf 0x121812))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1f23a472869)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ea3746a855)) (.fork (leaf 0x1e61ec39853) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xee15c1b817)) (.fork (leaf 0x17a2c45688d) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xfe17c2b84f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d239c638a7)) (.fork (leaf 0x12223c46889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e2344678c9)) (.fork (leaf 0x1da1b42682d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x5702e)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d232463889)) (.fork (leaf 0x1ce1bc33847) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1be2844f88f) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x106a0b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xb215c2a853)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2bd)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xea15422815) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x10f1dd)) (.fork (leaf 0x1021f43a83d) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1b63346588b)) (.fork (leaf 0xd219c32849) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xce19431843) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1a625c49883) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xde19c2782f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x12620c09803)) (.fork (leaf 0x1d22e454889) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1722d454839)) (.fork (leaf 0xc21642b849) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x19a2744688b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de33c6588f)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12a824))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x110a1f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ca33462845)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x10f1ed)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1d432855) (leaf 0x106605262))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xee19c1b827)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(start h 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e22c456831)) (.fork (leaf 0x1ae1642b817) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1fe37c6789f)) (.fork (leaf 0x18628c41803) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1a23344684d)) (.fork (leaf 0xde1b435863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1822844e899) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x103163) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1e23a4728c9)) (.fork (leaf 0x13e2644b893) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xea1541a815)) (.fork (leaf 0x15a2ac4682d) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1ba1742a81d) (leaf 0xba56d236))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x19e27c4788b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e2344678cd)) (.fork (leaf 0xfa1b43284d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd212422809) (leaf 0x7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ce33c63847)) (.fork (leaf 0x1ce19c31847) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17e2844f897) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xee19c2b837) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xae15429813) (leaf 0xa213c2684b)) (.fork (leaf 0x17e2bc5582f) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1822c457831)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1be36c6b89f)) (.fork (leaf 0x2022043c841) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d21a433849) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1822844f899) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x17e2ec5783f)) (.fork (leaf 0xd619c31843) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1d239c728a9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b635c69893)) (.fork (leaf 0x1021c434831) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xba1340e80d)) (.fork (leaf 0x1762b45582b) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1762cc5583b)) (.fork (leaf 0xf21642a819) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea39452865)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xda1ac3284d) (leaf 0x12b826))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023fc70881)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ae33c648c7)) (.fork (leaf 0xde1a433827) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ba36c698cb)) (.fork (leaf 0xf21dc33837) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1722d41c835)) (.fork (leaf 0x1de2fc588af) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 88 [87, 96, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3642e85b0b416628849032)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ce394718c3)) (.fork (leaf 0x15623445883) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1a233c658c7)) (.fork (leaf 0xf61bc3584b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1141a1) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ca1b434865) (leaf 0xce595242))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1722644b889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235c63857)) (.fork (leaf 0xf21d439855) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1422741081d)) (.fork (leaf 0x1da2c45682d) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x10aa13) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x14224446889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e234467891)) (.fork (leaf 0xfe1bc35867) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x7506a)) (.fork (leaf 0x1161a7) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1b234464889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xda1ac32863)) (.fork (leaf 0x17e2bc4782f) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(filled h 52 (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2b3)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0xba1642a815) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ba36c4e85d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12689c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17e27c4781f) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17a2ec4e83d)) (.fork (leaf 0x1021842e859) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ee39c63867)) (.fork (leaf 0x1a228448889) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e234466891)) (.fork (leaf 0x1de1bc35867) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2402803004003004)) (.fork (leaf 0x1d22a453889) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x16a2cc4a835)) (.fork (leaf 0xc21642b855) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1e6394718c3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1a233c6584f)) (.fork (leaf 0xf61ac3184b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ee39c6b877)) (.fork (leaf 0x15629c51883) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ca354628c3)) (.fork (leaf 0xda19422825) (leaf 0x122814))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1da394668ad)) (.fork (leaf 0x1722844c889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ae31c4b857)) (.fork (leaf 0xea1cc32835) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xda19416825)) (.fork (leaf 0x1da2b45288d) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(start h 1 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e22c457831)) (.fork (leaf 0xbe1642b817) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1be36c6785f)) (.fork (leaf 0x12622c41803) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da374688cd)) (.fork (leaf 0x1d21c434865) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1822844f891) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xe619c31843) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1e23a473869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e636c698c3)) (.fork (leaf 0xee1d439863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1762bc5582b) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xc21742681d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19e2444788b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfa1b43584d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023c470881)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ce1a433827) (leaf 0x124898))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x2023c4778d1)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfe1dc39837) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe214426811) (leaf 0xba15426845)) (.fork (leaf 0x17e2bc558a7) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [109, 103, 47] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1822c4578ad)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1021fc3d85f) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1b633c6584b)) (.fork (leaf 0xe21a433849) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14227c4e899) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1822fc5d8af)) (.fork (leaf 0xd619431843) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13a2644a893) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b635469893)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x12222408809)) (.fork (leaf 0x1762bc568ab) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xf21642b819) (leaf 0x11a804))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x15a2744888d) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be33c6388f)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x10f1c5)) (.fork (leaf 0xee1a433863) (leaf 0x123896))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f23646b899)) (.fork (leaf 0xea1942a835) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 88 [87, 86, 96] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1ae1dc2b853) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023846f8dd)) (.fork (leaf 0x19224444809) (leaf 0x118629450)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x19a3144684d)) (.fork (leaf 0xda1ac3184b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1822844e891) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c631461883)) (.fork (leaf 0xd219431825) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ea3746a895)) (.fork (leaf 0x1e61ec39863) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1622b45282d) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc217c2b81f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee3a473867)) (.fork (leaf 0x19e27c4780f) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1b42682d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd216424809) (leaf 0x5602c)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b232463889)) (.fork (leaf 0xde19c23827) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x17e2844f88f) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1c23746d89d)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1a233c2884f)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2bb)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xba15422815) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x1021f43a86d) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b6334658c3)) (.fork (leaf 0xf21a433865) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1e634c59873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xd619c32863) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16625c49883) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1de1bc3582f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x11620c05803)) (.fork (leaf 0x1d22c454889) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1b21642b855) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1e639c718a3)) (.fork (leaf 0x15a2744688b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1be33c6588f)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x10ea1b)) (.fork (leaf 0x1c62ac51883) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ca354668c5)) (.fork (leaf 0x390360680ca18822024) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x1422744681d) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21d42a835) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xde19c17827)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(start h 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1622b448831)) (.fork (leaf 0x1ae1642b847) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x18624c41803) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1da3446684d)) (.fork (leaf 0x1d21a432829) (leaf 0x1288a0))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1c22844f821) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x202304588a1)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1d239c54869)) (.fork (leaf 0x115195) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ba3646a855)) (.fork (leaf 0x1e61d439853) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x13a2540e815)) (.fork (leaf 0x1da2b45588d) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfa1742a81d) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15e27c4788b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1c2344678cd)) (.fork (leaf 0xe21b42682d) (leaf 0x12c828))) (.fork (.fork (leaf 0xb212422809) (leaf 0x85)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ce35c678c7)) (.fork (leaf 0xce18c23827) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x2023c4688b1)) (.fork (leaf 0x14227c4b88f) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xee19c2b847)) (.fork (leaf 0x1de2fc578ab) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1622bc54831)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x2022043e841) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da3346584d)) (.fork (leaf 0x1d21e434867) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1f23d4798e5)) (.fork (leaf 0x14227c4e821) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe61ac33863) (leaf 0xc658523e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1d239c728c9)) (.fork (leaf 0x1aa2744a893) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021c437851) (leaf 0x12f82e))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762b45588b) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1b21642a849) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ea3b472865)) (.fork (leaf 0x19a2744680d) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1b435865) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023fc78881)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ae324638c3)) (.fork (leaf 0xee1bc34867) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ba2744681d) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1be3746d8d3)) (.fork (leaf 0xf21dc39837) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1622bc1882f)) (.fork (leaf 0x17e2c45788f) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 88 [87, 84, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e62ec59893)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1e639c728e3)) (.fork (leaf 0x11e23445883) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1da3344684d)) (.fork (leaf 0xde1ac3184b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1101a1) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c634c61883)) (.fork (leaf 0x1ca19431825) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1422644b889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21d439865) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1622b44682d) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17a2ec5689d)) (.fork (leaf 0x2bc3783f0600be1682701e) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1a224447889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c234467851)) (.fork (leaf 0xe21bc3582f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x73066)) (.fork (leaf 0x1131a7) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1d232462889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x134838))) (.fork (.fork (leaf 0xea15429845) (leaf 0xd219c32863)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 47 [48, 45, 39, 63, 15, 111] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(filled h 50 (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2b7)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xb215422815) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fa3746a89d)) (.fork (leaf 0x102a03) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e638c69873)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1822f45689d)) (.fork (leaf 0x10218428821) (leaf 0x11e80c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ce31c53867)) (.fork (leaf 0x340580a012223846010) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x10e1d1)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d22a452889) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17a2d452835)) (.fork (leaf 0xf21642b855) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1e639471863)) (.fork (leaf 0x15a2444688b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x19e32c6388f)) (.fork (leaf 0xf61ac2582b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1c629c51883) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ca334648c5)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da3945686d)) (.fork (leaf 0x1ba2844e895) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf21d432855) (leaf 0x105603262))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xea1941a825)) (.fork (leaf 0x1da2f45682d) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(start h 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1822c456831)) (.fork (leaf 0xee1642b847) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x18622c41803) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d21e434865) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14227c48821) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x2023045f8b1)) (.fork (leaf 0xe61ac31823) (leaf 0x120810))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1f23a473869)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e636c69853)) (.fork (leaf 0x1e61ec3a873) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x7a0d40e815)) (.fork (leaf 0x15a2ac5282d) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xba1542681d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19e27c4888f) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xda1ac2682d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd212423809) (leaf 0x20238460881)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x19e31c61847)) (.fork (leaf 0x1ce1bc33863) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x2023c4768d1)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xee1cc33837) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xea1942a845)) (.fork (leaf 0x15e2ac5382f) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e22c4578ad)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c237c6789f)) (.fork (leaf 0x1021fc3b85f) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x19a32c6284d)) (.fork (leaf 0x1d21c434867) (leaf 0x12781e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1822844f89d) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1822fc5789f)) (.fork (leaf 0x1c61ac32863) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1aa2644a893) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e635469893)) (.fork (leaf 0x1021c43786d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x15222414809)) (.fork (leaf 0x15e2b45582b) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17a2ec5983b)) (.fork (leaf 0xc21642a849) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1d239462865)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1de37c6788f)) (.fork (leaf 0xe21b43584d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x1151c5)) (.fork (leaf 0xd219c31827) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1b235464859)) (.fork (leaf 0x1ea1d432835) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 88 [87, 86, 120] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1e62d459893)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023846e8a1)) (.fork (leaf 0x19226444809) (leaf 0x118e2a452)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1da3746684d)) (.fork (leaf 0xf61b43582b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x14227448821) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a631c61883)) (.fork (leaf 0xea19431825) (leaf 0x121892))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1d239464869)) (.fork (leaf 0x110197) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ba3544a855)) (.fork (leaf 0x1e61cc31853) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x4207c0e81b)) (.fork (leaf 0x17a2c45682d) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xbe15c2781f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d239c63867)) (.fork (leaf 0x14224447889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1a233c64851)) (.fork (leaf 0xe21bc35867) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x5d03a)) (.fork (leaf 0x10d1a7) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a232462889)) (.fork (leaf 0x1ce1bc33827) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1be2fc5089f) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021e434839) (leaf 0x10e615266))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xee1cc2b853)) (.fork (leaf 0x17e2bc5382f) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(filled h 28 (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2bf)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x1aa1d42a845) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1141dd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1b633c658c3)) (.fork (leaf 0xd219c32829) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fa2f45689d)) (.fork (leaf 0xce19431823) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1a62cc49883) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b6354698c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x14620c11803)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1722d44c839)) (.fork (leaf 0xc21642b819) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1da3a472865)) (.fork (leaf 0x13a2344580d) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1de33c6584f)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2023f46e8bd)) (.fork (leaf 0x15a2a4528a3) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c0700d812) (leaf 0x1ca35462845)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17a2844e81d) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfa1d432835) (leaf 0x106e06262))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x620bc1682b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(start h 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 29, 45, 77] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1762d4598a3)) (.fork (leaf 0x1ae17c2b853) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1be33c4f85f)) (.fork (leaf 0x13224444809) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba3346288d)) (.fork (leaf 0xf61bc3686b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1c22844e899) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x18e31461883)) (.fork (leaf 0x10a163) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ae2644b893) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ba35462895)) (.fork (leaf 0x1e61dc39863) (leaf 0x130830))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1da2b45582d) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1822f45d8ad)) (.fork (leaf 0xfa1742681d) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x19e2bc4788b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1a233c66891)) (.fork (leaf 0xfa1b43282d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb214424809) (leaf 0x87)) (.fork (leaf 0x1ce2bc53827) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x19231c62889)) (.fork (leaf 0x1ce19c31827) (leaf 0x12589a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1be2844f897) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xda1ac2684b)) (.fork (leaf 0x1de2bc5588f) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e22c457891)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x20220438861) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba344668c5)) (.fork (leaf 0x1d21a433829) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1c22844f899) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xd619c31823) (leaf 0xc758723e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1d239c72869)) (.fork (leaf 0x16a2744c895) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021c428831) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762bc558a3) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xc21742a84d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x10e18d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xda1ac3282d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x2023fc60881)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ce1bc34867) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1de33c5786f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1be36c698cb)) (.fork (leaf 0xf21dc2b837) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc214426811) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x17e2c45782f) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 88 [87, 72, 120] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x1161b3)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ce394718a3)) (.fork (leaf 0x15623c45883) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1de344678cb)) (.fork (leaf 0xf61bc3582b) (leaf 0x129822))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14e29451883) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ca324628c3)) (.fork (leaf 0xd219422825) (leaf 0xced96242))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1422644a889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1d439835) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2b45288d) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17a2ec5683d)) (.fork (leaf 0x10c15f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1a224446889) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e234467851)) (.fork (leaf 0xde1ac3384f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2102202402803004)) (.fork (leaf 0x15229c52889) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1d234464889)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1be27c4b81f) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfa1ec3583b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xde1ac33863)) (.fork (leaf 0x1de2fc5782f) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(bitC h 24 1 4 (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b8c5b844d59422286c5c444c39392130a262c9f713de2e22261c9cb055512fe3738b70897b0df414c44b5814209ca258c76d14961d32254c80d183e201a251c11b023a0a9224ccbdd1095123646484879536298a242c3f707ea0a62241c27d179a09e2240c497148e2de223fc3f307e20a6223dc98b13cd11d61e783d50549116e800901086c30d84730445186c2397a226c3611cb910ce1b08e5a885f0d8472c431b863635da216c31b1ae910ae18d8d72884f0c6c6b84425863635ba192c3251ad1102e1928d66880b0c946b24401864a358a1fec3251ac10ca61948d4a87930ca46a443c38652351a1e0c3291a890ef61948d428743002c69d433b867633aa1cfc33b19d10e7619d8ce687370cec672418f831e332a196c32d19750e661968cb8865f0cbc6564323865e32aa18ecc9d063a0c8c6474397863a322a1cacb6b0ec50e4e5b786b4830b2db40c243498692233c5bc439193c630dc4f3438d9406288c4f34389940628644f3438796f62cfc4758a8886e70de42a94371933628644f0436f901a304c405436d8ed6202a1b5c7230e4a2e221b4cb79118e2a6c5324367918e2a6c4814365856a1a744c9869086c739d44768e7686c339540008e5686b30ad44d38353810e01fa1a5c3a500660eb2199c3e9088a0d3c21e432b9986024c66243299a7e0b7c6a043259aba357c0c1c76f03062dea190cd4d178a353a18dcd6b05f635b218ccd2b1a5234045de8d02801733bc00583270676349418c8cdb19d633ec005833b031e349418c8d271a1e34446808d0319ee33a41a58cd88633345c6688bb319a5002e1a98359067633b41938cdf0666333c1968cc106560c6c190832506520c64005900f201a3142005c00b18bd0c6618c8c6c86530ca463b4325864a3212190c32119290c6e18d8ca486570cac659435999de33fa1a9c33b064e063c6898d151a02340c6778cfb19d633741a5cccb19862eac662431d863a31e41568c7a863b0c7463e433b99c20b946714327831e0ccc666418f86760d2c1938323063a327c6508c99191a323c6448c7d031e31ea1a5c32f195d0cee1968cbc86670ccc197832b19610cce1968cbe865f329c0018ca8865b32d415a8cb686570c6c1938ca286370c8418d8c9286430c941908c82864b0ca41928c7486530ca4195900d2016313a195c00b18b90ca618c8c6a864f0c6c1918c9086370c8418d8c8086430c941908c72864b0c94193900b20123132193c00b18b50c9618c8c6886470c6c18e8c7e86370c8418d8c7086430c841919009200e312a191c00b18b10c8618c8c66863b0c6c637831d064240148018c468643002c62a431d8632318a18dc31b063a401c8028c48863b002c62b431b98ca0c665b68c6080172da462940098012302400543178012301c00543158012301400543138012300c005430980122fe4005400780122f840054005800a2e6400342fb800a2e5c00342e5800a2e540034003800a2e4c003400180022e4400142df80022e3c00142b580022e3400142ad80022e2c00142ab96de2dac5c242a596da2da45c142a196d62dbc5c0429996d22db45bf428f80162d84004427180162d7c004425980162d74004425180162d6c004424d80162d64004423b968a002a115cae9001508a651b800a844f28cc00542259202001a111c8ff000d088647e8006843f23ec003421d91ee001a108c8f5000d083e4798006841b23c4003420b91de001a104c8bb0005081e45b8002840b22d400142019152002a0ffc8a5001507d63c3800683df1e0c00341df8f02001a0ecc77f000d07463a38002839f1d1400141c78d8a001a0e2c6bf000d070e35d800683571ae400341a18d1e000a0cfc68d00050676345800283371a1400341998d06001a0cbc681000d065633e8006832719ec00341918cee001a0c7c63b000506360038639000906260038637000906060038635000905ee0038633000905d60038631000905b6003862f000905ae001862d000105a6001862b0001059e00186290001059600186270001052600186250001051e00186230001051600486210015050e004861d00150506004861b001504f630b80088253185400441278bee0022092c59d0011045e2cd8008822b1214004411186e60012086c3710009042e1b7800482130db4002410586d6001207fc369000903ee1b3800481e70d9400240e986c60012072c3610009037e196800081b70cac00040d98652000206bc3270001034e1928000819f0c7400440bd8636002205dc19f000902e60ce8004816f066c00240b583320012059c197000902c60ca8004815f064c00240ad83220012055c18f0009025e0c6800480fb0524000407b828e000203cc145000101de0a0800080eb02f4002407381760012038c0b9000901be05b800480db02d4002406b81660012034c0af0009019e056800480cb02ac002406380fa0002030c07b0001017e03c800080ab01dc002405380ea001201fc073000900ce0388004806301bc002402f80da0012016c069000900ae0328004805300cc0004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1f6e6d788191b611f5e510890712c51f5624a82988fa70024301861886db20441b647d18952077c40a82aa8f9f014c15247618ec2326a2ddc5bb1fa91f362dd8fd2873b0e74690432b8656331a39bc73719a91f2e0228055074d1ee61428283054a0d0437383ac8f6b029c18682728f5b097c5e382628177057c05d82608f4b3b1c1eb8ec88f3b2df42af8583091615423cbc9ff0cb6278c48682a08f1b0e9407f83a68f17208411b82ab0f13001415247879c760c1471c47859c12379c6f747839d8e25c4764478196e203b45db80ea8eff226442f477d922627822c1cadb0b062dea3bdc3ad173a0ea2236c46d0ef314c41c84777964a2c7c5c4477596f22cbc1a284c88a9315445f785488ee713144f3477196f20d142e984c88edf2dc407a8b9d01e11da65bc83450b8213223b1c0a70def17b4139464396ee06cc16a82ca860b22841828b768b1b2ddc16d862e874306cc317432982c60b9c0f1432796f212442ae84c8864b163437b4321855a190a18dc44708862e1a0c7c9e518722782005c3210ec60c6c192832d1ab60ca40058cef031e33dc1d083191a15002e1d08319064e343c691800b1a791d8e0dc8d84864336646cb8763064236223b1c32d1aae102c21683c98372360a196c3c90ec60e74691832d064e34423b1cd39073a347c68b8d371a562efc694439d865a3434677832f863a33ca196c31d031e33e218ec39d0ec61da4196832f0ec20c723b4c32b19911d8e39b8cd68ec3325c3398c988eb3391c0038e488ea73a0c0028e848e9f3a444898e928e973d0c5178f448aeb3e9c2ba8fa88b7716ec7e88b2b1f9d16ee2dd8b78873f3fc418b8ff286773fe40048ffa864f063c67e833b0e6e0c9c66d418f873e1d2c195818e8e971cdc66c41b99af235ec0dc8b7c86c739dc1b18b7b06be39d23a4c285011e097a3a3c5310542243c4f0473799a202a466947319a5234ac39b873105551d16044807e8e870fa419c841c8bf727042fd474185560b94152473f86ae0e0c198473d9222162a39dc76b10111ce60c180a904e5066e40381df03360aaa39acb7914ca30b4533473384722e1a0efc80303be201a397c3e707ba0a92148c57506950a2e13d8273013e0a94148828b170d1cb602283e7074d1cae2f687230e531a34392c09f05491c8e0bb868e8e3f08dc0f0418584f209cc05681848e0b2c3461d8b1486e72df42bf83728e072cac5bc470191321c1a37dc43501e610ea37bc35d09f51bd60d9856703c906d60da879d16ed1bce38486a70dd71c5415546e785020a0c14382a507b21aec5c346e3875a0d2c5bc84cf0992043437146e5964e28ec58b46e3816a0a922b1c5570ac62e1a36bcb7d0ace06bc2a546d38dca2dc2363cbad04c11b160d4815b042607a2361c28302b6098a360c4a3054a010c07b46bf8b960a1c12f46bd82fa09ca35dc55707b60eb235cc283029e098a35acb790abe124c264450d8a1a143c15246ab818e032414c46a9894e129414c46a78e12070c38346a388ea0e9a34dc5c1092216e234bca6116f11a3e141827a8d1b09cc13c80ad0d170a141524689812203b2342c7330e6a2e22341ca9d15322a5c54d82ab0e5a1cbc5c446819f162a7c7c6467f84ba2e9c13045618ac22df233ecb7d0aa22fc42a5467b8bd216e2240c4810a9519e64d289e08cef02ac1524531934a14c233acb770f3220e4430460b8c0a182c43d8b768cc7242c150465b9346196a32fcfd70be63f6232ec76d0541196e48589e28c7b2ddc43d863c8cb326944f146419016303c404463f96f615fc2a7463d96ee1e4c44c88628c77174c20a4627944a189a31ccdb51b9118de6fd82891bf918d638b87190bed18ce51089ec838b2df424d857f038918c64758ad9152918364ff860c8c5f0b1c5bb462d951a30bc548462b8f3218a63aa874c8c4f228c5ab462596fa15245fe854c838b15245be41ab8356071438546239f760c4c7de46218ed60aaa308c9ff0c21187e4748a888c3b241c4f4461b9e2a112c78b456f90f62ddc17f856e8c2f3bac77f46159e9e0c247a846079fb6181a309c8df05551846483858a8c1b241c4f2460b8c0a2ddc3c98532862b0c547f24607862a3f8a2fdc99b13cd17e654c8a971711142e3c8876d0a1517de59d8b37171117d65478b7a8be31c2c607870c8bc72cec44f8b568bc32dec5458c45151d1766363870a8b9f20bc3a645c388322f9c20d45bf9026205c5c445bd9f1614447c645bb9f9e17547e845ab95be15222d1c9651826258a18acfdf062a3f822cfc57f16f516764ff89070b15165e33885968b3720ec41c82a08b2326842c845998d9a1c2a2cbc8990e0d165636f8b708b272dc443d86de8a6b241c29a4591933e0a822c5ca2113c915f64018c21100915de4768b7a8adf2ddc44882cc8ab72ce459e8b888a832574619895a858b0b145bb4535933628644f545339132218a298c9a30541149e18a85fa8a4b2ddc18382cc8a470b345bb4519892e0e1a28ac48b0a9d0dde1bd83770531144e5bc84c9099e02d428682a4897b0dfc25e450b85be20d43a9874c8a1320d4283cb2d161d14160b9827c8a031db440144ff8892111415244f7888e177c21c44f58f2212c2279c00915aa2cec5ab44f1963e2cdc58a44ed92be30bc4b144eb96e2024416b80f089cf292452582a089cb25bc4b482aa89b7) (ReplayFast.packedGroup 6 0x375c6f547419bae37c2212c4251b9106e60dc8da68d6f36346d3442f83723682200cd8d1b410e661b187871d9d0d8e1b187531d710d8e1b18399080210bc735436386c63a921ccc691073222c471646918d2222bc70b46918d2222b470146918c5622ac6f6462b8c5622a46ec462b884a1d846e5442587fa10946db43fd83720ff46d14353856a004c23f835283730ef40dc8d8e806b003c00682ad00b20ddc01a407f856a031c043807e87cf0f9c4bb898107ba1d02311c81b045e1e2a304cb770f42226442f45cf8f3e28fc16f876d0eae173a2ddc9a10d320ad441b86b30d2111f616f8a45107218aa22dcb4d0d6d04fe23e813e81ab11f406a41878c12061a18ec31d11750cae18e8d1b0656188c69843bd863a0ef422d8d1c8aeb15d42dd48b78aea22da459c8b3116d23fe7c38f9891fb3e247cb48fb9f0e3e5a47ccf651eed23de7b28f7491eb3ccc22848f39e223c92478cf131e4523be7888f2291cf3bac78048e39d863b6246dcec51db1235e7628eda91ab10ac75743619c420d82467ce2306c123366fb8e0a919737e470648c39ba2378a005c00b1b8522f60058dc09177346c1de431d91760c7467a48bb99e2342219dcfe9067510b67f3833a88173fa47f643c99fce3fb2196c32d1b550e5e1968da880170cb40058dac865f0e5c6c8432d91760f24216840b065e0cb46ac48bb872e365245cc3971b250cee7f5833a862b3f7418a45bb9f9a16ea45bcfcb0b751f367e487cc916b3f1c3e645759f4a15d2459cfa30ae91cde7d087368e973e7c39b44a19f3a1282228cf4108a1113679f844c8c2b3cf430a874b1e91185630a8f548f0f3ad43a9c3631d4110ae738842a884f39bc21344059cda10123a7ce6908010d8e217874f0ea6399c1b18e788ea71d4c743474f8e9e3a521b0ce3506c10f0671883c0873738bc1cd47599c560e62217c8b1085e1d6471487871c791d663ac8e4a9163384c457cdff115b37a4455cdd51153371c3b0cdb3084b367c1fec1b91b150ef6697832a8373188c0dc842507fa354469683bc837306e46be46239a32116e6788d0486473224191439f990e0c8a19dc45b06760e7c7fb433b86763ffa22dc45b0c460e7c7fa462386763ff22bac6231f7215d47d746238c463f0a39bc7371f6e15d47d647378c463f02250c4a11f6a15d47d544a18c463efa228c4510e963d32228c6151eb11136226874b1e95113630a8f56886710cc3a58f46886718547a9442b885610cc1b18e8088671d4c747442b8e9e3a72213c42708560d8c73f442b8ea63a32213c74f1d351016202842706c639f2213c7531d1510163a78e988803100420283631cf510163a98e8888031d3c74b436186c210043c38e4488031d6472943c188a20f043c38e4287831d64728439b889a0e6c3c38e4087371d64727439988660e643c38e3e87331d647264397872e10ac1978d5508090e5e0dc8d8086570cac21384010782354a195c1b91afd0c8e1cd873706560e6419183970ec1125e2508b7b092e29045bc48a79f62160c7d946e79e6e11a479c41bd850a1b9a050c2b5014201fa0a5c2df037a05e40a548a585aa058413048a18002243c47288bc8e77204439d489f96ee226442f44cf96522de45978345099d1cfe000873e913b0b7c24781550295224642f8b768eeb2ca43ba46c78506056c36386c28e3f011438f462985be18a2445c2b5014a01fa347c2b500fd1a160b9868e8d072a5c54c86850d05189e15a808707da01fa004c0090c4d221615a86908a33122c28c45e38012178a1c0c38106e121a65bb82d705990d9e002836690cf2ca45218b0e89630b7c25844f585be13d2432c81b045e34ac69487210e361e2c0978b708a9315245be486388762fac21e474581960ad405183ed0e890d9641883648dc310fc5d8843889972dc43708c17097d03fe5bc80ff021a132a430c1e51782079a42dc8a300122b745168b568a17292c285485590c62dda05fc2e5017d13ee27d8b7a90a7000445e485186262bb2425ca6316f121265458b7a90872a4c5bd4841951a2dea41fca8916f5183e5488b7a862f0c5c30740f181e22dc241ec6df16e120b63708b70905721945bb482990c22dda279ca1f09e50cc60008330872702a41c9468780061a1a184c309147113262648b78904f0b7c0a54489861212223c7c2fb0f1d209615a807e81d703ac5b840f581ea2dc2076c0ed16e103be0778b7090330ab401a4375800a0dd240bc4cf16f1131e2638b789027132c5bc44cd899a2de227ec4fd16f5140e2818b7a8b430c4c2d045518aa22df22a5c54b16f9153e2a78b7c8a9b15345be474d85be1d3218fc007063d154e2a98b7c900329945bc47ff94ce2de23fdca6916f11fe618b8b508fe700245ab47ef90ce2dda3f6ca5f16f10b261648b7685970b2c5bb47eb856a1a423f4c86316ed186642f8b768787002430c439d96f22b0c5958696865f0f0c1ce8d331a6a34ac6948319065e0e746998d290e3634aa197cb710246345c68d8d0719de0cba1cec39d0fd21fac1ce8cef065e3424678839b0e6e0cac1cc83230ec20e5c6438b9f19111fae1ce8d031a0e33bc19747e99a02341c677832e8fcf0c0416747e196ee218461288648ceb2ddc43d86748fbf27e41c8438387060e1414c432596f617b45bd817f06491f764f08c3513cd1df65be877d0a9d))) (q (q (ReplayFast.packedGroup 6 0xe7c25046158dce1852453c8a711711d3e52f874e880b297c202442794be109a1cbca5f11a90cbe45383968647229c19741b98646229c0dc432d914e0cb21b1c8a714be0c8c1b1462b914e0c8c31543998646229c52f83991dc510be19188a7085d1a4645383230d211096453832308490ff6453832307f90ef6453832307790c6645383230631230e00588c291670e7c4594575873e15d245bc39f116d1cde1cf87368e970e7c3a548f995ca23e247bcae511ed1136373844c88a31b9c79a845096c32b947b04b5f95ca3d8a504ca090ff12d760be882696b72ddc1808868837f26944f0403183c600c40f441bb837606fc14c477f8efe2dda5acc1b316f92d5e0e481cb05312d562b881e3008e012c2ca45538a9e2f5c2a94b538c6e381a427c17b0cca1bca426c84f109a0aaa5a8cb7b055626bc46f85f4932f2bcc2448b868aef0b6c0d981e286bf0d7c2bb4995932a265c1504b4f808e0b9c4ab4b4d9d8e0f9c7644b4b8ce22b644ad4453860a09e2227c44f08a62e1a5a4c3d500860eaa5a3c0910ba6104a5a2cd2b0e3634a25a1ceef0c360caa59bc0a90be609e2598c1630ebe098a406c89910192cbe51d89af0ffd2cae5bb81c116470bfc1654b1f96ee0c0406282c89623159c0d98afd8a962ffc2a64afb96ee0b6c0d9852295e70f441e98b8695df28644f64aed921a19864fa89e28c8f1984323832095d72df42b381a90a9d2ba6045828504c51a265b8804708ce1a222e6c5d30b992b9e17f852295c70c5445a860715c5241648289090541147e54f851f16f522f643d809116e1002e45388bd0016366c10d400b872e002a572cb7d1eb6125c7ae48a79a9a058c6a7439f914e2df2191c39f00960c8a571cfef06752b860d9857f0aa92b6e3358650959b2dc406482db007203b2565c7db1b112b262bf84fa958b00e42af816103c52ae60cf870680a3014401b8818956b2ae455b82aa956311842358b8692eb084c4ba4a0b8b86282c1524aad8cd60c82553c355088a1b82091cd2b024634a2108c2110c1d04e6460869681e32dc4230813901e12a8e60a882c8e331c5c38c8b8895270aac33386f2809f00dc0278818952323ac54a4a8f96ee070418382c48ac315845bc4811807a206204cc8110ed62012040c09901010846108883e951b2df40d9855f0a952a2e2c1895e94bb2ddc17f8a5c951320441554a759f263e542de8f791efd17360488a748adb15b42e6831686573bdc18ecf091e350c6618e8319065513062608502950f02344a94a859d4e3aea541cf8b15723e32017c0f1005e03b22e1c08d0892170a10dcdaf043636c222acf1508aa3c5a53fc2a512a601045064a7d9eda3dfa53cc3c9085929de6d788211b6123b6476843e94eb058412d4a6d82620a92534cdaf103636c2533cd2b1a52299609781350549298e3a682a091bb0aac26188dd138d29867868f1e810302044124a5f9cc60d1c7324a5d83820b1252dc3010589295e459874b062a22d41e486070859293e3c88795054129366ed8dee92ff25fc5be4a478d321faa0fac69703ea1fea324c649064129065be81b314732df42af867c8e171c4c358870a94471acc3f5470390f6288a2ebc5d70e0528de2f6817f0f6926fe5bc89af137d0c962768324946b160c2a64a3393e628042fc48c5918a2282518c567008e0e92515c277179209e2513c2a113aa0c82512c87314471e4c4354a1796e2010409a80ee941f160c2a649858b822612506c1e5178607aa505c343088a1072503c78d12a60792502c5830afe256a501c83b12c619442cd4137827204dc5c349eb8f4606cc30c49df8c32308c415464d8c9a0c824ecc2eb05aa20aa4ebc28302e626224eac7a10f3e0a824e9c7a30a9527460d78298939f02a4053870691b32de45c485f9157a200245fc8bf11b2214a316c62d16f5273617f82ce8337256c4af820d0335258e3cd87990541194632883208b1f0c1405487068347054c0d18826864b2dec0bf85ed064a258c4af835f0b1e13ea4e5c3a717ca0eaa4e4c285013e09da314c7990c5127065b886a10e26136a4b2c2ab09ca237c4b249bf96f21fec3ff88c7137b1d7415549bb8ffe087c34b49b9947a28fc15049b79182214a2eac5d50b822c4a4d9c5e90be62c324d7ca9b153a0aaa4d6c4970916126c5bc89ab96522c3a4d3c5a91309267e18282ff1055264e10b804510c1263e5d6841a931309ec5da827c930f17144c2c5d5161d25fe2a58bd50aa51f5624987d48d132dc4173868892f72de40b08571068a1dc45fd84c692f30ce4198497582ba07a24b9c03d129525be19e833092d72254436882a92d3084c10b84fe85e70b6c179882a92b305e441349578ae205840f0c1e1179e078a4a9c213042e0a924a6c0910829252e1a285710749251649889370d2d250e05280850d1d175659585d516f124fe173893b82a6078a240ca3b090215745bc493394862914150492993f627d44fc8b710ace011c1d3491d8c363c7a3f7cb770f2621cc3f7490396ee1e8430c43738aba2df4245837281eb2dc407a8ba901dd24062ae83790a9d22ee5bd85ed02fa13ea458cb71025e023407848af9ed63df2219cf5f1e7610ca456cf191e5122ae7798f0a91533bcc782485f9d9a3b8a3c5cea31d6d1d667518ebc8e9f1d643a747879c0238523b0ce011c3518ae3158dea8ea7) (ReplayFast.packedGroup 6 0x2e7c2d385b511da2644233809108311fe643b8abf0ff123b65d885b50b4e2e7c0da82df163a18145bb85b50b5a169c5cf81b5175623b258ec2a1121a2ea44f148ed8fba28bc1c88a19163a10ec04988ec976316d42d38b9f036a2ea432d4bab96162e745d4c09116392e7632d89e3121a166a5b2c33f05492bde2348091083106d60ab8b9f05be18145bb85a70b6616b42da81b510762c2c6038a210e8d220e4628c070b3513165f18418836b06d45bc8159036a2ddc5b881af098a1f82327c589120113164138b7910ea220c43d8261015a157c2668bab0a520a920dacb7716e22e7416f8af70c9e11a44fc841d16ca13140da464f8fc22dc40a98b77035e209c16f8875110621ec12d809302fa0e445bd853115362a743758b710da6193c2b381e2898b21ec2628bc316312bde57b8391164e2ddc234841d16ca06d443d87e0974b2dec2c084fa8a3b147454f8b7a973b2e740a941578b4e16cc0ab8153173b2e745bc8345064d2e760d78a3b16ba2dea58ec46913ea1062581c57f120123b605487ea86930d7c370415782ae2dc416f8c110a622e7c2d385b511da055c5b8860516ee169c2d98153069221ec5df4349835e209c0c18b1d16060d2258ecb9d036923b61c887df08d21072262cb030fc10d260be862c862710ec5f48438836b06bc2b3833f054a2eac3f0415786262c740da834702ad06d6262831318222e7c5d282df0a6218145bb85a70b6616b42da88ed036a0d245ca859a86930d2441448ed85be2ddc4138b5d03062dec5e988ed0cfd055e0aa815710952e960d782e717a92e5648788d4963b131418982df182214c45cf860516ee17f430085a70b6616b42da8153163a2f4c33f8ba50f72209c5ae818316f623b6136843b17622e5442088ed0b351ee603d85470f7211a41c84ba585be14c457c89f507212c7657c82df0a6230141c84af9883a2ea420b44c585be30442988a2f0fba27844f3891308d2131451847b9904e14dc1d6834b037913162d984c502de053441381ae898b0b7c60885310fba0d1c4f3846913c2244c18984c506260d1c1a28be6898b06bc02385670f1a0a943e581e7174a0554425414f9066053a189cc11173e18142fe86010b4e16cc2da8af915e22ffc60b8b2d164e2de40ac867f0f722ddc60b82df0a622cb45938b7902b219fc58e89df1136224c18989130a8e278c4138b5d098a060c6108b7a86270c4c1c847b9835e157c1738827099a00c405687b897ff169c2da8b9f182e2c9c5bc8159064d1ee608482a486270a04143846913ea1314189855d170e1ee41ef8bfe98432b443074c1b86860a92476c8e911d9305e23380910831304e2348390982318143048b0b180d2fee0b2814717f62dda1a4c87b16e222f4233841f08320d241a28be797ce2de2607c35f06ba30265bd8843183e2102603c91111a92f562b38bd4980b06bc4fc8b71008e159c49f4c03956a000c1524bff9396010c3dc4bfb90e6258c4144be79096306c3fd4bd5808e078a351c3790d45053e0a782830cfd2ef60ac825a976f000c155410b820a042c3bd4b9f97aa14fc2d98bbd17aa2edc5cf853f0c0a17f430085a717ce14fc2fe86010c1601145e8886097cf2dc40218be697f32de41a286e290a723a44294bf796522c625dec4ff177a209c0a64bef86e22864171c9110e8d04c65b8813105c603aa5f5c07713112f9e5bb8bd117ca20cc5d187e097ab2edc30285b317aa244c16f88d5161614c43044a4394862f725d7c27b175e09da535ca6f14d52f960a982e704b52f864ff89e297bf119c5184bdd921626da5eac54f035d2f4e5bb883310e61f825e8c231046a0c6a5e7c2ef04b52f2e02183a6974f0c145d34bb7973e17f430085a7176d21fe43f887b01d6010c5b84bc595b20e1a5e1cb77161614c43cd8828977f2ddc3c9853282732de4150893302712ef60b784fe976f15640a9831b05c20a041324ba7814e09ca5cfc5670c0a169c2d985ad176e18145bb8b9f174e22f40d78baa974f2ddc16f8ba70fc12ede0488b7116ca13fa5d8cb3f17612ece51d8b3f16312eae1758baa97632d745bd4bab82a600c25d3c83b161602443cb8b70973f18142d385b30b5a2e7c5d385471226100c20386050b4e16cc2d68bab008a18145bb83a300aa2ec444188bd03c92ec63f08b0b11a92eae5b284fe974f02445b84ba582c6079a5d1c87310f207925cfc403080e0eb41a5810b054a2d940488b7096cb2ddc5ce8833029e0a0c0b78261104e1e8c5b282eb0fd12e765bb81af029a209c05687e110ea220c130417182e206bc4134b9988321074044833905312e5e0478418972b2cfc2c88b1897273acc7688ed30f063a7c3c54b9181da01ac077422f9b5e36c41178b8f846e0a924c7c477014e10d23a1c3e90672263c3a146eb8e261baa5c6c34516f12e2e1a2855d07492e160f180b103c92e0e48389ff13c92e0612d80b304bd2dfe19f83ac824319c4384411f823e04845c3497987d20d6c4bc4a2591322892313c0a50c4d2dd656383790a992dce3028b0e96df2de42ae877096db05845b4c03d16cf06c40f1412386320ef40918d168ca31e6c336865096cb0c1413d4b6387462fbc1d54a5794ae104a572c091168e174c52bcbf5082923d62e2841491ab28844f048b985f60aaa1cfc39f14ad1b9e37388f488672b9437384328943)) (q (ReplayFast.packedGroup 6 0x17bc58a4ce785aa2732672c3ef0721141e4c8850699c7058416a808904b533864cd8b0c99bf011c2bb4cdd90ea21aa287cb7902be143c2664cdb8ba6096a66cc5d71652096a28fc51d0a3e0a9224bc49716f9335e335864c99ab2df42b381b30a9529765bb8b2b1772297262cc91118b1077e338889903bd334e76389811d91334631b8e04999f2df42b389d29807147c6014ccd922219bc4ad4c4196f620fc62088488cd319a44c0895c89bf3de426f8f7a99973e3c7c886811ed222ba288cf8b1f1a2aac2884cc9964e2eca564c4b115921d32663c46913ea28c2662c149028e2fba661c8331449300e28e8c029983022c07b4cbf860209e40568272997b0a0c1304cbb812620f205ac0b5102d32e63598706996f166c5d94cb596fa159c0d9867c99670c041394ac996f6060c5644c33813630ca5d2cb7b02fe2e92658c28705022e1a657c28302ee2eba656c835106e0a82231c46f08c532ae1f78b0c9817262414187288d432dc43508c0b1381297e71382eb1c490cb652f832d17b63692196c32d1b792f6e6d78db117b6366a654cedf07de3b72288cf8b0a223e32653c93314c51fb63f68c410d2d2d665ac89d316ed1c863908727055516962eb85a51629329624f8b5c99470244173825a99430c141674c9f96e2119c023878086a7030c1a9421996f2212c61587fe842b086410a8b8698730a94345808f00cb01ac61c8065017d32766c486b71b7236ec10d8d9b0801326e1828671100d0b1e1638b7694b7296c5bb4c998a62278264bcb7705ae1aac3174c9580960c82649c09104b51a865b886a10e261b4a648c261175b2eb41314c8f89fe322a646c99b143a2782362c2d50d89322e20d8bad08390c5e2e88316991328bc50e84ff10c5321e5bb862f17760b2a465c8cb1bce37ca642cb7916521a5a5afc3ef0fb92b9e4fa899113d923e616b82ce91ef2ddc0e08ae6832706640c9870c88a3114447c440588a223da1cdc39b08090cbe1978dbc94bf0cb46df48f996be23e230acb5f1ee510ae30a8f191e59109e2138a5f08563ac2641c4271d592d862138eaa8c2b18545b0444d9e62113262bc17518ad23b61c182990faa23b2597cb2f16f12c464c5869d1445193e3278b7c929b174c4a64171829a05c256dc79515b5213e0ba884e912b2c445be4717912a1c5c38448c5947a23124b5c96b16ed3206418869d0fd531fe5938a3b161d24064808b7c98fb0fb405280890d1d12362468b7886a700341a9497986fa12744bc499d933a288a45cc9770e5e260445c4a439346290a288c52b0a211cfe24983e9067a1cfa162c2c516ed154e2a98b7c8adb11942b649df93be2dda5b5c8310d5a1a543f5437386e62df2468c34716d6234235bc8a70d6d31ee4fc89e698f32dcc5be4c7783060c0413e4c75967e2c5a639cb2d162531c62bc8b86822f045c5c34c6f893a127c14c4c6d90662c3a635c9d510d531a6354833098cf12f41984c65967e2c52631cb7d097a31862ae854a98bf3cbc2264c5d8ce2200a62bcc5716f1016e02d88188ae715cc18b4c5b85b20b445c34c598cde066a62bc9af0eba212a62ac2ff02f209f2420cb7b153623844204c538602120a23dc9f908f5314606580cd05311b9e37388f6989f117c5c34c4d8d022dea625c3e107ca2e1a212c3fd084a18e410d8d9a9893159c57985b2988f27e44f3406580ca01a412f4c3d9e3630ee5b08f2b0c2930e6037807504bd01ae035807104bd30ce010801906021a32617cb7109b6302c3694a89902a2a224dac9b1136a1a5a5f9c021003e299c5a28b7087cb3b1c1f28ec887c33b241f08ec6915b3b1c5f98ec8886722b42194c1796fa159c60b4c2d8fd20c1413c4c2197c2198e4868662982f153c3d14c11944219c44af4c0794421c1a602ca2113f227b20f5c1eb174207a25ffc1ad03620a625f4c25b00da09825f1cdef1c092f3e677859d02472dc46818122979701045e1c21703d91a2e141868a977f2dc402382e701d5140e2e285b889f713ec07d8502976f1dac56c8805184a20225d8c999133a0a825d5cb7916522cba5d4c1cb001a0dfc01d8876973f00ec1d24aed93ea2644576865b05412c761f585e90d350b161658bb905892c265bd8a3b135e183a57bc99b143a1f72476c35707d225ba372cb3f0dc9220e18082870bbe029c13c46619322198243cc339075d21de14c86ab1031213633787950f97192c19047b9932227e44f146bd8bda1af23b9c15303d91da670882c31c1d0bbe17782d70a6714cc5bb46019bf621346fe45fd85b60792171c2e313c116ce1d48be3074d151e2ae86a2846b00cc02980ea846308c411a8b8681870304061829880f716cc03d85468a2314442948b7b054a2aa45db446388c62e1a2a3cb790aba1da40ac8b7880f701ec0a945378f1a1f2c15241b588d2279a0abcf1f1f263cbc7c1844d029f2d7c7b8407b836a21dc0ab8b9f0c0a17f430085b50b4e16cc2d6887916122c2c4768b77106619fc1408287029e1dcc03d85370a8e14fc3dc8af711062dda57bcb7b0a06145c28e8b87054a118c1ef8bca91db0b9c476487996ee1f8443c8091179d2afe05383128ee72ddc3c988330cfe20ec16f882716ba09b45bd8a9715322afc3f4889311361dcc5178bef08751dce4f3877315ed2afe4198091179d21e6439887911db06bc5ea4877836a) (ReplayFast.packedGroup 6 0x78a6e0cf0918791c9621f843b06a21c921cdce19073536fe0538cbe9b7b32b428345c98b920a1c452435786ae0cc2244c71b09112e861d68ba107551a46348874e8a5314a429582a48e473e2c3918f8c9b6f3be4784861b1e3536d61508db38cda0c82536c12b14d9309e06282d70fcd226e44c877f184e1fa242fc78b10bd1fce44d87f29b5b27241524dab93ae1ca204dc09b054936a60c1857c9027056441344cb8ca61c5426547d190262de21b6c36d055619943e84da791be25dc4ae42f785ee0b441654da38d7a31426d0c8ef0dcd2cbe6cd8b2e9b3f065426d4d9d8df61a326ccc9f9107907ee01e881103f6079a597c42f165d365e33783208e6f1cdc5714a798aea1f3453c4cc9931a3322597c63915961092549c17b15251d765bc817503021d745974c1996f223244e8481b90362084155480782a632920cbc6eb109e199460c870e832306440cb88069b0f30346c384da809b365c5bb4037806e01326cbc2d305ea0b2a677c9770555332e01e881907720ea253cc3150c0e29e264ac66f192922d65bd8f791efe332a08bc8b50c0d04561d283a9022a045a4f4c9f9131628744f44ca99316287463d465f85d60b5441444259b8a33bc212439f8cbe0e7a42fcca910bd239e65488e68c2f32a430b41b999de06e2315ccef1b8a18aa217ccef085d1a466778dc50d210ff667783fc863333bc18c46399b8a18e2461cdc51185002e6e2800b1ba2379218ac65f0629181e32f86069b2b32a47734d939b8a373a6c8cdc51b99363e6548ee89b1b23ac421404d809a20626c5c6eb0dd130c65bd876b153a30c201ac03d0069361e23483a49b0b0554413439982de209a1b1cdc5195233bc1b1885f1ace0e62571c65f116e2b8a6c1c15b03d62ad605b82608e47147c1728ab48b1f175c0488a5682ef05dc14187230b1e09da6b5c04701d5066e16082c3033635ac5be857f0a9135ce0488cd89ad735ac5be419b833635ac5be4ba58bda2e9256fc7571909066e16082c3018a360c4d28b7d144215244bc8adf0b021aac16f88991ae619c46ae819a9b070b0c46a89131129066e353819a8ec31d841cd4d81808e35f2636cb2918d935fe5178a1d086d35f60aa8d7b8ae2078a6bcc15919b535de1f78991083535d65898c43195535ce3d0879f0e8d35c651081209adf25e43554d6d82fe2622382cc730e0935ae24f849d0d550e8e2b883a298e726446394d6982c2336a382c9910e0a2c4c2eb8c4304b605845bc4d67915a3aca3c2cdf50f0926164ea889910d517062e085d7130a31145894c0d89b6303425f4d6596fa159c4bf4b539bce37cc5a94bc78e121b241904813902e2f1c4094d63808a0f542d94d61808a1a8a6afc14f1f0535764878911054134fe05b84fe973f119c5cf4d2789fe105a4e8cb7915361fea108c4670421259e0db89d0839f2dec0e78b791536237c604456d8d8e356a0e7c1cf0aba2df22a3c7870e9d073e5bd81cf11be3022111c2a50086151a0e7c1cf162e2dec0c4817b135e2aa4111849116f9088e5bc8345044501fe05283ed00fd0b7616e856c8a67161418d42238b82205a0e7c9a316f6088c0e78533195921364ff890d13c914ce3358ad911be259a10fc3450759084602183ae839f2df4693821f0a662dec0e78ad9042114ce5b88531090f244442643678faa2d5c2a54225915210ca10fcb7b043e268c0d08223044a0d9c17582d516ee275429943678ace121c00286c71ab600c40d98b770b3635742b38487000a1b1c6ad8031036e01141bc83d50b660d9c2e986c71a7e00c461c436796f2237c1b34d5d95b2237c488866f12c1356e34582a5011e098a693c99116f6119c6938b791536237c6044d5996f22a6c5f3448782c605842434d57887a2ed421f4223841a088c6044d5589fe0fac20f4487890e2de26a9c30103660b6c0628605059d089610782251811259e510891112cd354618080c515f5353e2338d269a9b17a43da4d4b819a1f526a4c1590295351e6778d17168a0ff21dec68b04f9048e67783bd0245087e105821f181132ce0538cb29a8b2d8475f4d4391362b5c3f94435814a10d250bca1705493506417883105410a7623a829d15e534fe0b081af04b602244764d3d96fa181469b43bd968a0ef269dc16317a934e65be84910c0a290256dc90d15b513365bc85d30abe058467187d5099934de0d98d358ace1532699c1c1139934c61f385a2986317d4618860e9a5f058c0b086969a5b2ddc16a83a116ed349e1a28ae49a4b1b4c26d8c2f00960bac0f14b6780722d9a289cb79054a0d0c2894d2396e204746764d2196ee21d43f04d1f96ee20cc3f04d1d9d8e1cbc7644d1b814e2fd268cc39b1c0a386268acec711723b22689c469072134461f482989a1f01f41394d0d98763db25fac43517ea10da166cb7705aa0b32685c071054934166828b0c9a132d0c61d4d0782aa1322037c41500de107252fc81b100922760be889c8737297c1cd474f94be1d3a1e0ca5f0781233e52f88ce86c3297c1b0436394be0d8a1ccca5f073134166148b1699ff0a9427f833f083533f64ff89ec99f715745be4a8b8afe2a2a67cc3e919ef0d3c1984cf58156025c0f44a87883a106419f8a8699e72ddc3028a5c99e32d2c5bd4ced96e2010407a4ceb96ee1e7c44f4ce996fa122c2af854e80c3018413945ef8bca)))) (q (q (q (ReplayFast.packedGroup 6 0x7660ec884a8cab05ec32a8d8a9d4728a435889c69cef1f5473b46af8d5e1faa4dbc8e5136d3a86006847f1d3b0224412417382e61ed237dc5f3014e1bea74dc83317811636419858c99c32cfc6704e99887628bc4ad4ac585ce2b1258fcb7705ae2c7a74bcb7101220b9c64f4ab582b62ad40f64ae18ace2b8274acb57184d3a4e4b18e6c9d172c9c7454e918b3626ca37bc17f0ded3a3e6db80649d1b22643814e8b92662c3a744c9f50cc6278a05ac0b509913a1e525874c9d0b21ec4144d5994762dea464cb79119235623adc59b161d176e30b88ee850f176c143827885370f3c1ea829a8e6b2de43ad8a9d0e690a6e14f829a9d071db440745938126164a740c183188139fe41985069cfb20cc73dcb2d1c0939e638486a706d501963458065054909be13782609cef352414c410990f621aa072c10901c912d618684b48a3704b409982a48a2f146c28b8b8681cb039427e46e5931a1b9273aca211aba063a151ca1d0fb90a7e151829f05492a667cd874a80cb022c03246478c8e0a82082c1050d150dae54b8a9906d534d60d48d349ce709144c44e7182fe09ca737c8731a8220a25f1cddb17c60e6a71bc6b71b721f6a6dbc2831cdd30ee7818db7123a30ec2268e369cdf057c33f4e6d906621cc4144e059626311458743c19c0a0f026ddcb611b7539ae64a88608b07160c5be4a7f8036006400e8a7e9cd33b544734e678f063a7a732c21303d5398e2af8e5f85aa397a730c2e717a9397e0b081e89cbb157c0b085768c030dec3004e5b96fa12f466a461f96f61e844ea84e70c3d39664898894980f19c4603433b8abe05842e984d0862b0c5419d4e57860a190a72ac8eb14522d2a729c6710d4d32e644c8cb913a91936337864c832f05d40cb496589ca259433384ec9ca33c6c2264e4f95762a5c3fd4e39913238e2726cc831d7d392e2fc8b8915762002531c9d514c52f764dc8bdd0541201e0d788069a5b171433dc3eb0cf52eee5bb81b31a5a2eec3c34e49998a32da723cb850549363616a8d28885b2dec59f8d8c87930f242164e45848e078a719cb77106621d43f048498ed62122695c03d0d510f7674f8e091b023b1c76483dd0f1510d62f484349a5331443f3419183220aaa390cd2b0e4234a270fc7510555382e18c84009b773afc6c9ced519f136467198ef696472ddc0d28b22915f1714048825e8c0f3dbc7bf8f950e9615d418a833b1bae12847c78f910b7a3d9c45740af8c0e1a2c05782a48c0f04441a8843684af0b9c12b8bd487bf3c3c78f42339b5e08cc6d843d99f1e181a14eccb107be0f6214dc29d05362bca6c7cbaf04ee02a42cb4c039c1636ba5d4cf8b18063e320fdc12f01d5069e0d381fa950f119c5434353802600541a948cf8022003c5d44427919e109a1b0c361084d0e5e467839688170d841cb4315862a102a1e4c3150791239e6c788e69a6f363c77e4cf99b1e3bea197c32f1b250cb61968d928783387c1e04cd79b7636421b3c36716f932de4cd8cb68997132c5b8489b91362dda5d2cba516f5326e69b8b7c98af1e8466b4c0d8302315a4d3c2ff19351d3e24b89a68957125c2554651981a2dc219ac33519f103f6339830501fa1c221cac9090ca105c624f81708363058c1ca4035836200d2315c62b0e9d390e33287089c5f34ac6948e2f14cd0d3614c834d0661028604480a099cf06946734e41811e02fa5a0c88110e217e2294c5291f1509ee120827a80d309cc034827a8fe72d043f947619c0a1d821ecc3d90d1538fe3458bc09993166c664419782f6065a71ec6c70b8a30e271dc5e91b551e1e5bb82d5059518e631c87408c5718ac31b87869c7319ac4014a799efe3e4c7c7874b094229e271bc14f1eda3e0c7bf8f931f1e38d63a586069b2b1acc2f84d23857a09ca18ec31d08992e6e69184fe83cf07a45cd81e6993b32746c84d819da636520d6c2db035a3602719cea71c3938c623a83ae9bff139460847cd9a5634a46ff8a668c0f15d425083150f9a102c303833a806b033401a4e259c4a1d3a717c0050e4138b65ff862e9c572dec54d88df108526f64de873483ef07dc1394601807a0ea2195c18d02f606245a84297865630ea149cdfb1bfa180414b82930f1138a630a8f829c4f012c41e497785a60b3a1eec97707ba1d3c6e28e259bc61e1a677ca691699334e7638ec919a633ba711c8e516952a8655087189b3f367c41e4b9396ee1aac2c648ad9b2a22b45c94e2180722dc270ecebb1c11386e18082cc9af7011c6bd4e199c3a0f0270bcf8b0a3e3e320bbccaf02ed36e66dc8d909c2b06b444e4e13879e2dfa706c15316b9382e3118db0886b0fdc21a427f813e09fa704ced11b29380e5968837161d380602385fc9bff0bec3904df995322a5c44c86710e121a9c1b5c36b135d37de11a82a487b30f646584df593ea278a665c37b19952d6e5bb80c516b537c61e783749bdb05e43da45298a523e321cfced511de363c3738efb11f63c341cf4bc184ba2f0412f4deb8c7237726f4c0a91455379651586fb0d15317644c8c5c9bc718e43a94dd989fe1c92057c0af04ed375e3e686069bab30ec7538f1b1d7637467848dcf9da2365477b4dcd8cca20126e5c9af0be9372601e88609b8f0b540d281ea9a3f21d468f4dc59b5e36c411782e510350e7e0ab839e96db0b545b64dc3807a) (ReplayFast.packedGroup 6 0x1fce56b87f28c0f181c45a4c3f962a30fc58745ad8f3e16b2756c08d1d59341e6838b7c9a9312546a44e379c6e3272799c08f09893cc600e8019045d3cbe011801f045d10de2f684369e5b011c49f4f2b867e11146454f29934a291a792c04901d93c8e2eb8b2901222f92748c5311d213c862f585df04293c7e62b8f1e8f3b2b643ce8b7a8ca31bbc3284f1f8a6233f2470c9af0556238460446af96f2058478f46938d261aba78fc5710ee107665bd8b79153a076430749bf96f228ec59489be9e3b15741a54f198aba154a78bcad110a13c5651d8c749b1f229c5be8d8f1b4a366c2c48d349e272a241b74f1183062d42785c9131d0d3c1e24b86a9195a2c3a31dc3450c7533ee2498c6292ff244c67d897e9acb244c6b24e6f96ee258c7374f058ace011c23386a306f22e145ef833912cd09860b1875704c13c063b3875114c51ad65bc85d316f20cf435a4a5396f61db475c8a530c1d1cde7c78fc50e6d15962b283169dff022412d4efd85d62caa77dc48b054a14341a1833a9df3060c5844ef58dd60aac358870c9de70b546b18c388e0319ac3804ef190662ca458a4eed877a021c5bf494d868a2532051cb71008e028a775c3390829074e0ea81d301d90976047825c972f172c22e8b969dd3159c2d94ee79442063a772c449083138062b38e00873b174c1ce4eab964e3aaa771cb7d0aba12444bf4ee187de26446454c6998d20a62148cac305213b7e76f864b0e8d3b7e29f8d5d134636d276ec467008633fa10fc55d043d3b6e5be856713d62bf2107c20f0442257276cc08f17813b4e30d8f1e89eb1d5427a4ed187d20ce420d4ec78bae171458a4ac785aa1b1a2b0cac70ac13a1e5be85690a9538fe51789e49bff32fc1524d8f9b721f6c64e4d0b83661e8c5bb4b5996b2152a64fc9071bfd324e25284a7172531ee16b85c519252fde2e28b8090a723044294ab58a160a8245ec35f11d610e233bc0e916fd19d63cc8e868c1728ec5bc45b596f62b6462045ad907212c221dca2f143210ea2d3c0a9093228aa29fcd5d11a914f619f83ae87c720cc5fb43db88d20e4214ec02f09fd03d617588bd0112259c01840d980aa19da043c283050a0a741ed83e3054901ee07a8567010e169c64f853d00f6007402280d900f6006407a80450036327c29e853f0c0a159c2d684690a6e218430545ad808a159c2d980550e7a0e4443086750a6103665b885b308ce0244685407b8c0a01ec2c58391121e2694585842880eb023c03a8bc08157264463d407b993e14f429f80f50ace021c2d3846900f61e341d380d901ea327c29e84690ace01ec3c68a210a7e18145bb85b50b4e16b47658b650d16182c6c780ab10c103665b88d0b05ce022c55a82a480f716d42d38047007a2dc47658b65010e03642d3801f004601ec14c80891c7d327e3028ec70c0a300464f4ec79d8e2c2c46a4ec79442235433c89a3085135862b38019003635825b2c46909fe131420e808f16c933b61e78a2113ca11a45bf4cc796ee331c44f4c9f92262ddc48789110b36305c44f40f5920e03d20fdc2eb0fc103d646a86051616268c76340878ace021a051cb71170a03d2043ca210c0a2ddc4198e330fc233ac44c860916e20bac298839113d623543ee84691226011c5e98ba30a6e021c04681fb1ae1021e3028e3316e2011c043833f0ace0364051896716ee20cc3f08bd305d6327c0468cec9d9f1d7c64240f5894603d2766c4e7054214c44504ecb93221f7a676c4a301b201ec15280c319d92a1e4b48a869a0f16241bc8aea998f1e8c2a74c6796f2157c1a9cd0716f1021e1a989130c0a38cc5b885b50b4e119c043808d0892107a043c07b097a021c20a899111a90d4e3028e3316e22f7c48388d50c0a2ddc41989a31d89028e051835280df01bc37140d98c0a169c2da8cc701b20ce45bb88330002319c4d284289d8b28840df84289d87284c4f24c679d86319c04884149d872dc47194c6788d20e425d9cb29160f266c5d944299d8a2dda06cc339198e16d460080d918ce33dc489858a81b31814214809116e2000476180d91d9611a44ff8567074a0d2c0258b77160e20ec41c859b1aba19bc5134ecb96ee00041c889a51616275444f4ec38b6a30041be833098cf005c00a8469191603cc6334b078fc20bac71e4429998e16d42d385ad0c0a300419c8415082e11a400b8001002a12f4198835f07222c1c4d28b01161625e42148ec29d8f241c5bb8a210cf23b164ea889e9d872dec5bb8ad913aa20fc30c83051d61331e19c8cc68c4318845844d0b96e20b9c5c08bc1177e08d46854bd396ee20cc3f08bd305d62e12170c2e104c13af62c08aea9d731db45314cc7802e005425e89910fbe2dc466383909c6b0b9c345806502b619fa35acb7902c21ad245acf791ede3dfc45a8f951c693ade4c889f507212b9e4838ae6993f0bac43a8c9e9d6b17a44c7437796fa181466a435786ee0d5a0ddcb7108ce2e4202dc1bb00b51316262841680eb01d4262806c9ad72dc416d8d6a9d63060c139409d803e006404e84ff08753abe5b886a513f2136a036c07500da105a1adc3e906b61b82756c449013a046c05f47bf82c60bac02487bf03c52e965bd835b093a2e92571c74b15c53aae4c88b0e906320c43f54a739ef229cc7bd4ea596fa06a42bd85598ab215326c5c57b0a99)) (q (ReplayFast.packedGroup 6 0xa3e147871d06d530fe6b18dd88b4b017c5bc84970b5e3bc404882b10b4a32ac61f825b01ae01e43554df189fe0cfc6f84cd99e5636aa62ec465196128163538707135e1ce42f98c088bcb0de45be45038bca140a2d5cfaf0b5628144898b4a940b0b0c160854b16fa159a2d5c2c116fa3e941618a050b562dec66782bb0bda3e44139818318b928165bd8b7d122633643388a0499b30b0c160854893a32a743b585e086d32de451d88c706d227440b18cd89f5f0b0c65a4fa585860b047d28b7d0b121522721c9af06d6390a7d6c5f30bd22c527d5c28513113ea655c89cf136609ca69fcd3f1aed3e9e33c8ecc9f4b0b0c1608549058633545be858116f6244c5a54f99921e166a7b9c17b0cce06644ae4aad943a226472a8c070ce2244448786b319723d241504841921a2ab20f4cb7d10820b0c1c08cd4816702cc05b81e89dd72dfc1524e5f8b361a4a70fc6c70ace358470982a49b8f2dec51d8e2a826b04d40754d7d943218326bdc5d10ae5068e0bc81a297630a843318bb0997b008c00f815b12a6371a506c3cf1ee525d604885c51dd521064208b7b0586323472c4841941a0b7c5be897500be2de424b8c1d094a1aac6288b71113228740cb870b0eda2cfc2d688411c3d307641c8ce0941b125c5068b7d12ea125c0c18bc4941b28342d78ce110762fba506ccb316fa2cfc4ba849700be2de444c8a1d141a129425386ab16e2065c38589af11d63022506cce110762fba4bac4970936338441c883b17dd20c63fd8c1d1001141644c819680ab01542d9433d85061412031c3cf07aa30e202fc06305620cf402f883319b60582397c16100610cf60318839067a2df43ea82ad0b3614c45ca415f82be32f206fc5f30b4900a606f8029053119460b08d7a8b8715c42e14063867a2df424984950d562dc42e980631d1909965b886511841018e19e8bfd0922125c16082b11b86397c0b0806300be00c4132825b016e39fc330c4ff098919465b88875134a1a6441886510fb918ee5bd88490ed616d440b433d9f320cf41bc8b7c867b3e644898a211dce23544f283ef08d20cf45be84bd00be18ea2e1c97512d213fc0228a0c867b28847cc891313ca11a446a89a3037e0cf416082b105be14c4397866d05be06fc5be84ed1afa0b7c773834511aa0fbc0df89631dbe36d45b8804b02a2170c3304d7d9afa012c77e472f96f6066c5b8872f05be35f40258efc8e5f258c76f46618e5e2d8a19ecf99122623541f7833d0c222dc219eca211f2e11a406386611f3200a448982c1056202442e98ae5067a0a6416f881302b232641328b7d072a02b472e8041141519867cc89130cc13e8e0488d789f4314c45f0426f902605641374f9f825e02340754d8788ce011c4a5445d8b8e1174209482d875a11a441644bf897e361a3e1c04b0f86078a416c3a900961dec416406d8ba60584047806d04c93e762738c289f330b041618c609f2f241c2c54cf7851a02fa19bc33719ed2f0e0228bc28c97192c02581e298c331845be4399812235e4476415182a20e625aec30505fe22420efc15916b906460ef81909f2302a40538f899132301a7c3cd5d1432256a482c2a1120a19327c1c56706f2358a772c08d1dc90666353870903320aaa543ca8703c92e362eb8b29171a295a7c0c347068a2de44d78a3b10953df66708b7a9eef07743ba4e939d262dda7bac91311a9084e2b3821310c13dce19f83aa8a2b157428a4c7f932231fa31fc497147618fa7b8c03d1e7214dc0f24dc38ace1f540b08dc280c301842914f6b8cc627922b2c46b0ac911061f584ff08812eee5bb860517753d960db837f10213d8e51086a68f3b2df40d9879c9ec3029437b4f5f85fe1bda78bca3b18d9178e56b85e29307199440a84a890932aac424481f9306207c78b405b819200ec02d427580ce01c413a49cb933630a23e7cb910f9e272a7aec355088a10e2693c1a91cc133f6510890719f92ec65d88852987f2e046934bf781222fda412c3eb161d02564998b29187d020e0418095104937fe5618ea28fa711e43e946fb85aa0b3a2bdc57b0b0e2e1a14ec29d083103a607485a0813b17cc37d809d1bfd3d6e14c87d51b093d6605383bc9d1726447454f579226241c7aac567008e1e325e3c66b178d3d4e7978b4c9ea3058c6b94ecf8292051c5f74ea39d9e2de2614cb3f18ea30a458646278c4e23b20e3cea30d62071c3864f4f8122096c6b985c5162d390604f8e4098171ca467a8c0a963f2ddc58f8bd716b52e0e50f8b829e9319c456c850095ab2b547a44ae794422b9a7a6c16b02ce058c0b08ca716f13d2e46a8ceb0a613d2651685e29e8f0d7c4758d56897f012c25f497386fe25ca7a2c5311365173617385cc9e87057410981e69e83013c14c46958d2a1ab43f54f3f96f60d7445d4f3d804200643954ae985ae2ba212ec5d304b93cee00f801907de13fc1894f39807a2e1279bc18903021c8279aca1d0be13bf6150866b144d1a6e03d869a9de70bac43a862e94a705245294bd9958e3bca197c32f1b5e0cb41918d8917b236c2725ce4b16f13ae60a48eb89b0f361c5b8405b8022016a1abc01706ad19560ba86549d7b21ec77e46fb967e1bea51ecebd16f919d641c8674936f28f44db4853947a214a736ce6d16ed3a167428b768c9b1e843264d359a6a2df2727ce4f16f1) (ReplayFast.packedGroup 6 0x61e44b88a31711036e75987831c3903464ea819f13c1015606d80d11072179406888391076217402f8b7900aa2dc40cd80c51132166c33587090d4e14fc41c883b16f628ec57f8af5039e2b646ae8db5032a18820c2c76b1611034606d81ab040e01545b8805f16f2036c06281e903362dec068818708ce22643c9886b10fa13d42f18a3b056226944c885310e0219ac3538e79030a082c46888d308b60e4a0c2cbe7030a175c3e2864912263bf20d5c05516e2017c5bc80db03362dec068846711321e4c5be85e31476031c06482c313c2279c0d58a6f161a1aa469641ab96fa3dd4435886f10fa017c5bc819b16f628ec06380c906be0b0415881ab16fa3dd402f8b7903362dec51d80c701920b0c1608abd1e16310435489ef1c0a175c32441ab830a0d1c0c58b19161e1ffc53d8a810d52058c3d884851015062e593858e830f1f74103818a830b2de44008f510ff503465be805f16f201545b8819b16f628ec062889901b60b0c15d88e50ce203443d0879f13aa14c464c87dd1a26244c7d48a31183e3352068c2c300be2de402a8b7103362dec51d80c516fa036c47280c70192226446f8c071ae2070c56c8191030e02a433882c105760ac47008217103607f4407854915021694758405596fa0ac415d82c10586017c06d831716f21c742b3805502c603444898205084206140b382b5028e20ec4d28f451d1a06d40598b69006213fc3a182991f22343c2a541859aba058c2b38899109e20e43ab87510eaa26141308bd500621a2c00286eb055606ac24f8d2481a3226433c89e113ca081c4ea8bc70b36127c4c240558576017c5bc80db062e226427b8055107620e46ae405585820b0c2b389130842036c10282b1057607a418b835f1d1a03444d289dd00aa3dac44a85ad16f5015602a81850bda2dec75c8d5c830b26941f78e8d016613fc6058439000a02a42f887010dd614c43b38a6281a30b0416185671226108406d820505760c5c44c87dd13ce06d44d9843d0b2e0ad418b8e8d0ace0ac415d82c10586017c44c80a90e7209cc13c849f10d62d6444a8c9b050a343c0f382031ee2061435480d08b2f176444244f78cf227844f2820713aa2f1c298859b0b5a2dec2f68933087901562b3804500aa1bd224fc8990d9a35c221ec899130a166436687390e1219ac5314421892e152a1a4c6cd130909860b18bad04c10c5e15d80a706921c7406d82c105620c5c41d883908420c5c41d88391066217442c82c105760ac43a384870cde127c2cb86c7095208dc27f442191ca35743a389e50cde11a451387430ace192c0a98c5086932dec35e897918a10c5e02f81e9014e032c06680db06be0b0c16082bb05620c5c2f9810f17e90c5e5bc8a3b014e1c741af86c909ee0d24053835f16f21b2427b843d08f2108465f827909fe110c51d82810ac60c5c3ad84f5090e14c42fa8b0c887b2de451d80a706be2fd42f48ef116f228ec2f586c70ace13fc18b8bd1093e13d42438f4486930d2421e85ed01be17a42f58fad136611cc7788207134a275456c8a531e8a357424389e51b0611a464a8b650ae608c437a475b97a2127a364c3ef07d635d2324c05f16f20b0c16082b10122295c1a3833917ce1aac6b9816300f23a1c400448592b2121463445f58d5234b22f2c165040a32622d5c3eb0b8a13122cbc969093d085e10b80450de913a66e986370d2112b60b68a92893f159c37a80b3008a13fa0c3cb2713223b9c4888d650d521d6a071c0c70d5612f419c8a3081b72df406d8b7b03362dc42d582c3093e127462888991ae2396433c89e513c21b3436489a3130a20e477e40db96fa159c0c38b7d0b56066c06d8899092e017c5bc82c305820aec07181e70f26098c2a6858313a212b42c489830be912b67b985f484c7244c1bc8b4a83cf031c1608f2d0d5600a406b8bde81c7061c5be80c90b56031c35485e31132125c02f8b790582290c3ee89a513aa062c07185cf10663dac150886b09e227c44fe88410f7e21b44978e4a81c7061c2d580c70fba024402f8b79148626944ea819b01b60b0c16082bb056212b402080e3009221042cd853105be1db47a686ab03ce098c06b8d3e895b275444c8b7d092e0ca449f85ad00520a84331854d0cd619245a585830b122814401418b95b6166c27a8530830f036c2d5805f16f20aec2748b7081ab17945be40d18316061c06a84ad0956005400880d08613112c18444e99132213c24b8597015217d427484ef04e517d633886a7135e2b6450285f4952705d4549412982522df2059c0b319ea2622623c5d701221052620c5f717122c6c58c4c1f80fa035c355484d813e3cea2f2c3791a7904a62c483791a69036e2d58c4700be2de45be80cd019617cc63785b500be2de42d58c47092e04a406d8c5100fa0b7c0628b710576307c4268c4116fa33341a88f591f0504a602f8b790b562df406680cb18de311c2f985b5018a017c5bc8b7d019a16ac0658c4705620aec1618b7118de04a464d876d183e244c64c85e519990f3623a83cc98831d1c29dc1691d2114b61bc8c9a825317cc24b8c09153e029c2c1852d0a7604a462081830eda31dc7d5884d05060c5c04385b3008a13fc655484d948621347484cab854a0cfc1ba431788ca0c5a623c5ab03d2311c62880db020e043c5fa4c4780fa32ca38ec991188d))) (q (q (ReplayFast.packedGroup 6 0x25a416d81b317aa01e42b380470b6e3adc2d484a5059e0bc417a846700fe165c77288770056221a0e8c0d71d3e07444058adb09cd07465be84970146035c74f86710c22241c510861d1066330c44c88d51ec63e2402a867913d63e5c2338d711346034416d8e01124e24e44588a270c460c940e8880c8c3b028c68b8319114e0cb4708881501ae3a7c4188adb144219c42858ad90a621872418cb7b01ae3a7c56d8a2101ae3a7c483861116fa1a2464c82df1add205664e895906c2040c70c44e796fa0de424b81b30ace0ddc2a7863f09ce15fc5bc8837134a2dec70281610ee9202e5be8379008e06cc2b3863f1cba2de230ec6dd0c39188616d883081472df458f8cc30145139e24b84e712662dec5818b78881b38641b0440b8faa318a123c80b06c1028e0518b1f16f9040e6f08b528147035c74f824705b6011c0628af7014e3e5c2348c3501de040c5be81b30ace2e140518a2111aa2e6c37f8b5f10c60d7c1a88cf0848f226441988750c4221ac4ff890b13aa1a6420640d7937e3624191832d12be102c1cb8a0516a6383c7088b7d1b120c8c1968de1193a22640918d0301ae0b6c02381b30ace1bd47308257170a091c12a8e9b102928166e98ddf136d20562b383191a2e031416d8047179e21ac3d0879f08ce14c440a8f750a6d26fe4df832d114e048c681863d137e0cb445381231a06042419688a706320cbc68b8d9b034a2d6a084ce8d0f262884084883b1dbd26fe0058a051ba6257c2058e11137d28166ef88cb16a60e5a4e8c319114d26fe4198a2493730a1475649b79bce18dc0cd49699986011c3b38b7d06f206cc2b38e5d16f218fc63689a3134a1a2443a89848237046c04680f692bf379c0058637119925660058de11195253625180f6927f3eb42f68d588a331e7c28c493d8f3e1dfa28cc8991e9107be24581ef0a3124660098ea083df07bc216490d8eda2f1246dc7a31471235e3b6847c91a70b9429443c38b0e0f0a468c9671eb50c4601183108fff29c43ff48c780f639f2456cb71008e119c07648a3860a0bfc4ef489d8042006416b868b01161eb2447c9fd13c90a3e14785f8910f0cfc2b38e46910b2de45948a3b137e0aac6158c0c910336bc6d88f310e46208243ec8ad1c1121b614284491c81216e03d8b1c90b3241c4d189b683572dec5d281aa8f8f024466d478b8b8a01ec24d85b88ae7181474a446f9c1236046b3878a85e311bc17885728f83119c4a647b78f3e33723d4c2d50de91be65bc875517ce2304150461d9442187236ec919124e257a369c49b0c0a0cf2361c2e70d8519fe3ea8a388ab339fc6228c728a07227414c410990722264084444181221afa1a5caa30da5028606580a0867b0fac2814311803a0d4422043098af215620dec3110785041e0ad867e81cf035c6c4887b037a035c5a280e71a0236243db8db11b72048c45381b9020e345a0dec80f114e0c640918d171a022c7c5be41079b1221ec5bb830701ce06943388889111e221c3e387c10f521edc175856f1646043c08386111442121c5be81bd08d206d418485310df21bdc5bd8ad91d050c2651084870b160e4461783ef134a14c40498d690dee2de45bd89b909621db457a8aff0ffe16d442d85f9127a0c247a341bd8bfe180c2b38307067a06940de815318aa25645e18d5b010e150c5bf41bd8ace032c62884bd06720e941a58ba103ba06f464840e79b1221ec5bb81a50dba121c2b78b7d01ce28845bb861113ce14c416f80e28bc719c42f14841921a315a40ac11b19811bfe1f784451aad10364d2883b0fd61bfc4f3422f96ee166c21440d79c6e048c68083191a2e2df406b887b163d035e71b81231a021b742c58b7d1226184451083191a2e0c8c175804701ae048c6808611008e1b742c589111226288418c8d1705d62df42b3840d1a020b9411784671ead1036601811b0722119c38e83ef0a620e9477282df081a205206bc5671b7236946cd81a903c207945c281fd15d601e41c884670e3a0fbc1d285371dca103406b811b018603da418c1b3058d205607b83390185203e6cd87db0b49202e5a98e18900721d4710480185aa38b23fdcb7d0252300468342f985f225da3f6ca21037d1f3e4ff86588d2b269434a475189fe37642f987508f8b1d6c6ec47bf8032008461c402d8b363a32015c02b005a07923d8c4ff1e660a923c1cb2f0ea51d9e51080548eb73e0c5be47518e4a355c5da835f06a23a041de471190e222045c44687934a2612325cadf16f119264758ad919990f8e51d83e28c67235c46d8d671d7d18864ff865b0cb231aa2f2ca2111ca35744ad4401824610022f1ca290e2117665be85670a9d0e7e5b088e31d7e185c1cf45b196f2231c54d8598873733441cd45a59b4a36e22ccc83116f1165e18d8af88b1f05240b3816b10723c022a0cb71008e119c0dd853686630df419845279476338228bc5d31b6d13de1bf8b9e89eb2ca42f68b7b14763eb224fc5f307de16c46ba4485804600746f8444d81de1e343e7443d970e149c54f851716f510e67818eef1dee3c3c7698405168611340a788fd1875108659f898d16310c5e6cc8b7085830bd41818b8685631fb45bc42618b06326a105c7a319d108163388a2d15ba15020f3c9070c6506de0db8ce88357201c14c419f902a1a1a0cdcdf31c0d06565578ab31711) (ReplayFast.packedGroup 6 0x125c2458f7c8a1f143c289472f812223d2377c41d15f2105c5b8809308d221d441e467f96fa004c00781af0cfd1ba634a8e928d37157c7a1462788ea0a54579462587d61a6a2cacb7101263bcc2ca402b93fe00aa2d6cea90eb1164e0b581650a6205a429f453996822152297c3ed1a21145e3a98de317e6300a164cb770a462f5c164430b8bd60c2a04dc09b0779040e3388103024113466f58db11b5e345c4328958891306a42b3899288e339a40a8882e870722644f543038246203c6c4426f86ba17b423b8d1a84db05643b84267850a3b62132cd9b10a5088e6c9884902a3359c75d405b80b60a62057c2d50e5d023e2ae821f0b6611a471340598dde1ba2006c0590b12088c29c857917e214bc2c1800d0e7e18141598bd70bfe180c3b3808f068a1d9c42b883318fa0a642e9815902a235e47d1858f192211d40498b71050232c425f831b08e20992047c26704160b7c04781551b0a1dd40c18e05114e14c2047c345041635e47d185d3102605640478b7104de32445b784d11d1a09b46588527006211c40574267937e23b2132c45f09110166006822317ae1d9c48089bf0fa9009614c87d518cd00360068b710b3a088c0068b71070a09943b380510566174c0af8c39004a28840558bd71032012c2ae8b6d1c26164c2348ce4804b2dc41c280250b3a15744cc400d844609943b3838500a20acc2e9815f187200145eb820b158a0164006805a80b322643c988cf0ce601642548f6315110996132822317ae330c562426584ce088c4198767070a01441598bd716e221d444c8cc30f6e21ac132855f12e60d144088f39036a332c30084ff182e0ecc23a8497013e26cc6bf4267841620cc4d289a304ce0ab429889a3134a20cc66189850b5a200c0b1855f0aed099e5b888751309088e3b3822304ce0724009867e84cf26fc476422384ce088c4198a2484cf157c5b642238ece099c5b882d704461cfc2e989bf0122145c2208b570f5a35e416782810706189c181862500a215e403284ff15620d0c5a34223844627d44c88390844715741bc899104ce2dc444e85d31b6e11d43bd8341044611a41c84a0583660b5416746fb83663632133c7670e7e26fc2e981090aba2d5c5b688a511a2099c37d45938cc22d942c949bf814a0fb474e4295813e177c14a827893330f3c1a083a892d322643c9836c8417082c4af8b7a80a3072c028420b86f22ddc5bd88990afe082c4488855113620ec41c853f05d620e45bd848b0afe3cfc29882ad0ba623b477f816092bf122c2bf83791e3125666f58acb0d6d24f65bc875f16662b04158491796f2122c3e84123824636e466b8bdb0801179e2f985e71085243631c86371a31242e68b890a8b23164463a490b968a10ba484cdb904351dde3bb85f71629239e2e98ca2816338040588bd491770fac13848a78f4238e2449c767059d21be3fc8b528f172ddc3d0889a84e3179c3c541bd88f206f212ccde70c6e09466f783c0849b0964128824d04e217dc1f14319863236e466b8bdb1c15214e4e88da519ae203c6c48e0a848f230c123440d8e821fe44658b530819027659f809c909b05ac52941b993a206e2424ced719f120c676b8d36905f3b5c47348159daa34da319cc830c6520366418ec090172d84319432f865e377a400c32f1bc1002e197800a865b0cb46ef47f9865a37823a0c32d0015109621287408ea710943a946b7884a3772091c1230d6d1f5e09188a686330c6435b41ef892e07ba3dbc82f0f6d140e5ff85028cff19fc5be47d390022dda37cc6f9043117960b585e48f8705d47b947bf82923d323b4c793112621bc435470f927a2dda37fca4b12190c261848b7c8c9b029c629461d93361bfa296c52d16f9163e00f87be836f06dc5be458d82c61f0a2b2c99b109915465938c4689cf2cb45c6430b86161f4a242cb330ff10dee6ff8b7886c321245bd435f85da15921accbc516f5016e1bd805a806f03341bf81cb006d044e18280a902261c3a1a5c34b16e10d5e1a88484864b29142c741d192121932081c6a70321037651080548147242c4cc88528057241c577400180022ddc01587931cd900ae000802b193a048c7198d0280573624191832d0002383c4ac836102063862000c0d71d3e2df4015832506b21da430281d100020b7c05189911c062bb2051c0d71d3e2df4015832506b22ee45eb81d105be028c5be80d71d3e24c449b835f1a9e3a8a051c0a30cb6119c1bc80c701922b6c2988cad13c631e448d89170bae2ca45c68ea3011a03742ae83450faa139c1d740a382a62f52000c0c70192028c68b8319114e0cb406b8e9f0d5623b400083e9067225e41ab8b7916f62ca44af83611c32040c64e8adb0a1614c478344e7816a11d2123c8cb048d0d7e5ea81ad02c632121acc0c7019219c44838a211f2e249c36e87d709da160c1af8b7b12f231bc45d86aa864b035c74f859d0d110bc65c8803f110e38c2015cb7d0146035c74f802b0ce22884178802b1442035c74f89070ce22df406480c71f2e249c36e84ed0b062dec637854903650bc631088331f1202a41788b7d0ace22644f5858315b22dec76d837f1eea15441ac8c6e85e31b747cb402b96fa028c68b8319114e0cb41bc8d8f12b200ac3b38e1106c2040c70c402b96fa0de406b8e9f05b6335464d81b30af21614163858d1986)) (q (ReplayFast.packedGroup 6 0x282a036c8330586125c5bd868509e207c45be8b710fe201b41f78f1716f200341a5891c80db1a145b8887516f620cc0368b791e2e26944d1898480db1a1441982c316f615640f8806d097612e416a834516fa159c0f881c10b86289c0f0406d83e22df434283450586017c2b382ff16f620cc2ac81c100da0b7410b89130a9a3a942c382cf05a60c6c041846913ba1d3c20e408383e2017c5be81c100da0bfc30d8d890d0a0c8c680812310de0b0c24982171226159c006854d059e0b4c2c38ea51f360b745bd8833092e13c45b887f106963a7c7598345092a1d043fc88cb10ea15647778fc51ef23c0c0418a53022a2dc443a8833042e243c15a8984822b0a6401e804f034e3c9c08a815d052a055a041c58716e2159c1a28b1d038228d416e8a21014e015c3ea888b0106165417c809300960c6c04781151172177c45e895c842f07c43428b7b16fa20cc161849709e22dc43f8800d0696288456a805f10ea162c23489f314021a744b987170faa1ddc15a8acf0bca2612036cb7b03e22df441982c3092e1a142788b710fe2186c6c483231a02048c437800d06963a7c1a2805f0ace0bfc3a087f9119615647e2821b03820acc2ff8f270166085c7cd806d1a8e029c02b87d511321edc56c82b51aba0e7a036ceb31dde3de47818a7b00da055a1a5ca2115aa2dc4483834b09da24ac504469d80ae26fc3ea468583e219645be807b03e2339a32cca2100a903a607d80e8869728845b889ff120e13b4496896d0695169e4ae8c3712c10b0e0f882c314420154673434b8e320d2a161c1f1057a169c0f882c30d1207c45be860510661abc78b89a3134a21d44c245a796f61bdc7c8405780ae3d920abcf69072e202c6a286171b42055a294c99118090c2e2c3830a873f0d145be855f03e2003441981c10b862c0c06f841d0dde117c0258f2103c9055e7b48b791a3a14a40ab41f793c619644d189d483e32df40f885811066159c3048ceb0a6226b47ba8cc683e307c45bd8e6d0f321e6c1cf868516f60e7c51d883303ee2ca4412893f03e21d7c4398b430b26267c37485a68d0b14c478b45a788ce3cac39786850e52000c7c0439f83ee2d0c6a78b7883ef07c4736879b0f3221cc5bd883316fa2cb4528899500f617a42c98f751cde3b8c640869d16f21d7c2d341f18eae3acc0fb8e9f1b120c8c41987ef17362ca45bd8a3b03e2209430d8eef0d022d0c7bc8e0f16fa3c0c79388571ece25947cd839f03e22d0c4198b7d03522e6c5948b7b147620942b38b32873f3f141cf80230ff525965be883317362dec03d8f17134a268c2144857969e2d0a3fdc0470352095c24489648eaf07dc5cd8b2910662dec51d8825127e2d0c233804716fa159c0d48b250d462f4a0fbc1f716f628844838f97124e19c427641f782522e6c4198b7d16f601ec78b89a5134610a20f8c7fb10662e6c5948b7b1476215c49f8eb7173e2d0c0238b7d0ace06a463f8991144201ec3388f7508ce28d41d38a311b4e0d1c0fb898109da25746b28a6f094e212c0f887571ab91fee5cd8b7b10661fec63f4b9f969e2d0a5cdcb43169e2de25c6c4691f2d259610987b09247241c4b2491f92263b9a2ccc91f124616625b0cb4d1ba12d6e25e8d8696b317ac1e149bd96f22cd460c89af13792d0e5b88e32923b0fbc1f683e919ca170423480248f970a844b187ca90633c0c48e81511e192056781861b11dd054640a815110612cce2e282e7150d2cbe7598e4d13f92c9604f844906252c76389869f097d2c0e45e8e98898312ec260482587de209257ccea91d7621f2543c047150d2bbe5a18d0c851337f41448dfa8047008c0108d1c95db05b40ba8cd2831b06240c68cd295bf006400d8d1c93fb364c7338a62844b3bbc30d8224890b27f424243659f3e2dc20fbc1a90ace011c4c884671eea3d541d28347181a2b7a0f8cb7d0352159c59a82b506ca12f40548d3503e221845d1875f15d907c60f881f695db1a741b284991bd11ff65be83790ff92b8e3e6842f10052b7e15582e512a6218256ec04708ce0d146c38bed07452b1629889e2958305e44684ab38c721eb2237c46f1ded24266d289088b8f171c26348039bce200a529cd170632351c4e8886f14f6086a1cfc86f081a38641cf47fd94a62df23f8c8330ffa21d443587f0955f13d42b24aa385fe2a4e0f482ce950320cc5d94a7b9bd60962538ce091061282643a8b25141128b668e8e08928325045164a5994b23d9a409ce4d1025298e7538222900737ac40141db83b63ba2128cddb04a1294e2c48d34844720341114a51932a39f2521cb7d18de28f251fca2f13c128e605385e9145500965bc834512e600920abc8fb1b26055a516c9511d923acc6dd4a2780961bba250cdd71f3612822aac4bd0aa918a651f8628944b122466c49f582ea06040c68884933338443b38e0e932717cc342872883cf27fc29881e68057266c01549598ea6151c74f885f1ea60d8a480c899024123d61868e708a1b2de42868916914f2dc402385671eaa37dc1d347ef9a42226468187ef1b12048a432cd9b04ca10bc4ac485384ca214a42bc9911631214e6cd8d1716e234045a2842f09a120f6248849b1b962de240ccde70c6e3892409c7a51b25204631b8be282af3c340ab8ae2900737bc3d6c6371a311dd61a283ae8ee32c5c5288c088a27) (ReplayFast.packedGroup 6 0x201c62882c8864f2ddc16a8e111dde3acc4cd8de70c6e2b1c1808def1a323c9c1b88b2f16fa3e6c4838bbb05923a7c7538ebb057e2dec7bc8ad914761a0478a842d186229545a68f671c1220f215fc0a7060225e46d141df83be318a157cf9b16fa04947b682710d6e2dec7bc81a10d0229e2107c6150e2d07ee3d68ab3159610920d0c14f11fe1a047bd41259eda1adc0928681029e2052092cb7b1ef61b4c47f8f7f0b2a3e5437440bd8b7a3132014c1a10721009e05e8b790ba63da47778eb31ba634041818ddb0fae0cb45a985e51b362dc4013883b1072379c12c86371bde109c3978617068a35740b086af12f63de45be8327024a2df435a8b790ba620ec41c8b71068a121c2988391184211a401441259b12219c2008e0f1a322cbc79383711e06186c4778a61080a317c6af88ff024a3a7c7538ebb07ba3bdc7848c3d1eda29d42c38315022e3e6c3a5412583a23e82014ca5701120092013cb7d16f20d145bb85d30aba009c2ff860317ae058416a8ce3114a1abc26385430faa00f40f681251962021c22f82dc804f2ddc5bc85d316e21e7416a8ce303661abc4bd8643024e321c43384950faa00a45bd8305004e19c43088a211dd2369c0f7c0990de5064e5bd8b3f11d62b640f7863a824f2ddc16a83a0817b2dc40fd8b79032602f402f87e105d621ec357820f16f902f65be819303f62ddc15782bf16f20d142e98b710bfe180c2ae816119c61abc45286b5098e1f54093802703da02f4092859d170e117c012420f82c2174c2a28872832707ec0c9820f16fa2de42e986af02c2017c35a87e105d63bfc4b38dc2841f2de40fd819300be2dc443d87e083272df45bc885b1e4e3bbc68087d71ba60cb41818e11048e2d4c70c872f0c2e3da45bc8eb31bb62dc41d481fb16ee2de42ae8b710ba628644cd867103262de42e9897a83272dec2478ad91caa2cfc47589131aba169c15a86b30ac2271c225820f098a0fa45ab836718c203340f781931de90ea6781861b11de1b9c7cd84cd16f63de43088e9f1bce18dc6f78d19165e3a9c5308ebb18be1bbc1d48f8b1f1a30f4555852b16c113365bc85d312f502ee5bc85d30abe05840d982d519c602bc0f180270faa133426480bb17d2306a1d4cf6916f23db435b8a750e96045c3a0831483f72df40fd8b790ba6222c5b88e8d0751222e35781610a8a219c3f082eb10e73bfc6e148678aba174c5b68ce30fa90ea60fd8b790aba0d142e98b7116ee17fc30186af19c6150c3ea803d0b3a229404383a890af0f8456f8c5b187107ee5be8b7916e2157435786b50fa604244df89670faa370c5b681fa909b09dc2298da884db0dfc25e87d504d920f677b87188fa7174c5bb8ce30fa51dd630d877486071f5c181483198be114430a8e29102b16547c986e98dd20c523f7ceef0e5e1fba409c9a310cd1fee0238c488fe320045a947379f263db47bf87368fdf2cbc30b874e8fd73dfc18a8f950dd11cde0a787368e9f3c0c30d874e84230f5410847b7822e0c5237fc8f11c121b9c47d8ef70b2a0f7c37f41f183e23c223bbcea7102a20c4377474f91de1d3a37fc31518be1bfa09fc5950eed04ee09f813a8f3304546798b7c8efb2df42ab8d8a87b3357c7c9874b11e230f43738f6d0c2a3dfc1ec454f86362ac420d44598d56014222bc5bd1ecd095e22b8459170d069e1a2846704ad04563be806d16fa262c08a8b790a9e04545bc81a7169d153e73f84971cfa06a45bd855d1eea16042a741a780da28745be877d13161e644f08605121e24446a081a68f3304545bc8b7d092225fc646806c8e9f1b9c3a7477d80da04543cc877d13362de441985c1068a119c5be84f10aba0e045fc808d14ad1df65bd883316fa160408a8b790aba01b4278899b14321df40d48b7c8f3301b450c899b120e278238cc61b11e20f7c20287188e2f165438b47778dd20c523bac8f107be1bba3abc21b0b4906e610d81b88dff357c37f474f94c21c623a0c57511fe053c2de8f788d3b3db434e472f9d66238c733880a8e3323ec62f85951abe1c5e18a86ff9f261ba2377c6e718be23ec6af85951f260f24374c74b022d10ae78d842a8c2b185447e46b78c2a3e120a7c14f11f91a760a78f848d373c3447946958e822332342c8c3119917963a088ca8017002c46545c39186232a2cacfc51165161e7e288b6822f3f1408b422793c2089c4f1456181261faa2acc167109914f61898b028a27125c41e4507861e2d62278c4910a2512ee44c87b6870b05a42f24051870a01420dec5eb037912e657e8b7c896f257c5be442586961092247c6ff16f5117641b869483bf123c0ef441d9a16283a1cfc813165d0d2e09186b68103020414c41b9837236e217cc61711e10b762b8877485a70d1c1bd42c3879e14f212bc47515e6023422e4115822a2df210bc5610a9d045608a8217146e2dea10bc06d042e04545bd83eb04e1085e4198cc5012a1acc7c441f1945a3bda0d3cbfb162239ba08aca8100db330c0f8811505b601b45be82c3093620cc24b81c10a0e26b41f7856704ae2a1a0abc46719fd04565b8887516fa0b0c0368833135a26944d1898481070d1427b406d99861a144198b7b0586125c5be81f10ab201b417f808316f22ca427a882508ce2892041c07f05b607045fe84950d3629fc3ea8b5b16ce28845c684b716be))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9e14b8f79004e2dec3408b7101b60c8430d8f031dde374c68083031bb61f5c1968b5304b218dc6f38def036e383c68c8b2f14c21794213872f0c2e23bc7938c5f08a20d2451d8d9b057e2dc406d81b70f4224446cb88990fd21b6439e42bf8b361f8443d8d8908020afc77b8f09187a38a428c8e911f36083c1ec86251ecd0d265b880db03ce06de5b8802701b60a5c190861b1dde34043eb8dd3065a0c0c5a985e51bb60964213872f0c2e3c0c4778b7b0d022b647bc8de71bde18dc7598d9b036e036c5b88027052e0c847778d010fae374c196830316a617946ed8259084e1cbc30b8611069222643088e9f060228844d189a513aa3c9c5bd868115b23de47778055140a01ec1b789111aba3e6c2cd84b10eda14044a389410bc229643a7436f934626944ea83ef158e0b542b389e508d23cac1b78ad90cde121c64a8c5909521bd41728b8e86df14c42cd88d70eda1efc1b7871f0ad90d265bd8a3b1f220c041c8846914420d220dbcd170ce22d1444c8519070a10bc0db8d711ec61d8438d8b2f10da298468a83551d3e3a9c75d8e091dee3c24728845111f60e1c6c48c030d22217c454842b1c523c9c2198f9b11690e1e243859b0e050d5651089071e3d0d262b3805513c228144898911121e17fc301859b136609e40438b7f074e0114346432196f628ec56c8a191336123c2168387155a19244758b3f1a8606d40538321030628ec1808273136620ec17143218642060c3fa8ba70a763e1a190c3210692243c795859b0d910d264758b3f1432350c324899b14760c844878d5d0b361a4c4c389d9135e1b1c0018c3886432b644ad89ed0fca27cc29c429786920a5c4d189a506422444117432181b6226414b89a301b626944ea8b710692186442a859b0cde0c8436c858a852f366c68083e11b1210044038eef1ba60c0c6ed87d7065a2d4c12c86371bce37bc1a48e0f1a322cbc30d83dd1e0629842f284270e5e185c4788b71004e036c7938c5f08a20d544bc839108d227fc15f8ef71e1230f446a8911121e3e6c2cd82970fc20bac44c8e9f0ace383c7598dd30c3227ac4ea82b5053225cc79c8f671eda1adc1078a8311022d3422b43e196e20d2431e43dd81b622641a48b7101b633141b8890f0b361f8450c899b13ce1b5430c899d13a90d562e2807b093619ea1a4ceef1a021f5c6e9832d06062d4c2f28ddb04b2109c39786171bce37bc31b80db16e2009c7598d9b0692036c5b8830107ba244c483835507ba244406d890f0b3630dc483891306022dc4013899b0bda06d46198caf12f21d147c8876316ae279c35e8183140227cc14c80370e523cac364867107c22cf459c87930ed216fc2ad8ad310110f862b382d51ee10d564bc87451f2217b4326888316ae1af46578281053200dc39484ff067e0d54553843707de11e4239838d0ac61aec25c85ff170d0d2668b8f890ce22d1444c842f036e35c47b187610e362cbc1f08a2113361acc6628b9513ce166c1a443e19e06186c369886d0d36345479381090c22362474f8c030d222be442f8ef71f360a5a1eec30101b60dc44bc87451f2217b435e8caf053200dc39484ff06aa3d7421b83ef147d079e0e881e7107233aa1d4cf470b690a5e5308c5f08a222a42198f09187a0a5a193c6b10e26178a15fceb31d3e3a9c75d86371bce374c1ee42979ede1adc10785bd0d023d9c7bd81a10c0d071e31b8de71ba634045b888190a8e29a43a9851703121cc20dbcde315961d4a092cf6f0d6d036e5be8b7716e2009c15f8a21024a2b1c3388b7b15b21a0451d8f7903663bbc68087d71ba60cb41818e11048e2d4c70c872f0c2e186c6ed8b451a2e366c21781fb165e23c416a8eb301b6171403d878710b6163c1828f671a3a1a9c4278f270c22300c4d78e9f103210b457c885f1f3610e206dcb7716e2009c15f8125158e18dc6f38b7b0d022b647bc8eef1a021f5c6e9832d060638441238b531c321cbc30b861b1bb62d1468b8d9b085e07ec59788f10ce20b547cd8f270c22071c74f8f031d4e298406d8297106104967778d010fae374c196830316a6384470c8ddb16e20afc5a28d171b3610bc0fd8b2f0c36379c31b86111d3e3a9c06d8ef707be091c397861711e23c9c62f845116ee2b1c369867105aa009c1938f7b15b2071c7818f09187a201c4bc86d31f3604947b385d3068a122c671833b0a0612f426f81b6864f3bbc68087d71ba60cb41818b531c2238646ed8b71057e2d1468b8d9b085e07ec597861b1bce18dc3088e9f1d4e036c77b83df1e4e2ddc36982470e5e185c47880271d660c9c6c48f9b075230f41f088aa88af206442f41c78c22159c510899b07120e0459f88eb1e2a071c4ae85d70e5a163c61c88b916fd0f861b18a6912b10c9e5bb8ac70da6186c16a8e111d66374c3ed88191f362be479386111dee3a7c1ef83a9187a3c244558f0310be32341f083e500462b7c72c8c390e5617fc2e582c0857f186c5bb82d51dde34043eb8dd3065a0c0c708824716a638643978617004e3acc6ed8b71064e3c0c5be88ef17763c9c7cd8de70c6e2b1c1808def0592346415f8b2f16f63de453086810fde20c47b38c3d0ba63c242c78ef71a3a382475d8ea70c223a7a225c6111d3d036e7598ebb01b60f721b3cb7705aa0d9a1d4cc5f08a220c422b8124874324ec14c43678602) (ReplayFast.packedGroup 6 0x374c5b88b451a2e34040fd406196e22d146808d17037213045bb814b1ece3c9c5b8850d16e218445bd8b7716fa0de417f817f0bda07040db82d504fe11d40308ee9007a290a286c6111d3e38445b88b451a02345c0dc87d710de38647598d451dde1034397861716f62ddc51082ff02fe17b47cd8f7b0df6364c3a78f8b1f1a2a0c55b86eb0be202a4139444b8896298a260ce111a021f5c4378e19081a2ddc5be81c11f363bbc5bd8b7116f23da42868f271d661cbc2ce86171d3e1bec32e414b85fe2dec0bf85ed16fa16042ae848b0982154c0a58f6109791bee5bb802315be10e2259cf3d1c2d0f3623b805d06f20f32107cf270966083a35bc6170d6d0d8e225836289672dc443e86110965163e5b888890cae27fc2c7453593fe14d232ecd450cb91346680812316e2351c26846ef94763192376cf030c362982374cb7b14762c541eb85590a611b4e6808b711a2e2d143a942259e0608921ebc3d71619083e68480bd98be1b4c22880bd1ece083a36fc4bb06a91ade70b874e841f3db435b820f03421a042ca8f7b0fd506f62c281bc8db32cfc51d8b27131a2c5a1ebcc431625067e38a83d7033d0dd656f8aed0e450a7e011829e84af095c1ba46d398be1144714820e862f1a9418b46b5890e1a462858530831b364c5318023031a3714401468396522abc702465d9dde364c32e439b9bce340468b834b073519ee1a58dee8cbb2dec7bd85bd0e9d1936444875f093118ee23b8dbf1bb1134e6c986fe80d33e2c70b84d300d118e641988750b762612303c8eb0ed62cfc2da431d9e06186c18e439b9bde0e6a1efc3df18bd16fe1608977170d163e5b886990dbd105605e8f6687bf186c1ef4105978210640828414834b0b540d28aa28ae3015469945618c6e1d822afc2d503d21f9a29dcad10e2114ae5b88b451a2e34046ed81b910a5148650e870a899b160c6184471894a129c238439780320e5a238cb5707f32ddc6288a5a87cb0f940118856872f00844e48bc91b550bde01e83ae81771bac55280ba804b00941f042e185ee2dda0dbc2ff13ad00965b88025144202aa09fcb7718a22a3a05dcaa10dd500965be8b791dde1abc793852b1d3e02ec68087d71ba610dc1968b710926379c4db8637072e0b8429d8161035206dc09f8b79068a174c2ae8161098e02ec0d4852b05aa338c5638bc31ad200941fc855e827f383c2548e191bb6202c6f786171a323a9c5318f9b1ed23de430d8f0314c2317c6af88ef0dce2de42488b7b0e9e133456f8f831d6604fc75d847085c32ddc05d82ff16f21abc249852b13ae2ddc17f81c116f215741a285d302c20b5467185c90c860b842638bc31872009430185ff0a42313a2afc5d316ca19843d8858b01260434489808e8ab7060c13945458112198229dccc50a75105e27f841716ca32ea29dc3711f3213c219bc5d3053214bc19b87b0853f2b7c14f8c4a8a730564413452b8c222dc2289c83b13422c32288c5ed139110e617f872a85a30b4421c450d96fa122c32745018e3621b213fc5ed05fe05fc142827e89bf2de42ae850c895334045b881230c7a3622170c28105c111c67048aee874f374c31c83a686870d4430e415f8f7a12a205dc0bb16e2057c5bc816116ee2df45b783430a8a06da0afc02702be2de41a285d30ae20b543578ce3158e018c30087d516f9115e7098bd8886f0cb42f243739842210429841b78ba60bac43d887283270f5421b413f91fe29d409f415f8b3a2dc20a8c149028e1e5a05dcb79004e0dcc05d40f58e8a23b205dc0271ba634041818b7116fa03d405d8ddb1b362de43578493092a137c31b815f0c2205420afc7db0c721d846f38de282a3009c5be8501143a266c5bc83790ba60544175858f02be11d40da821e82a3009c5be80f516f205440068e1082a32dc40138b7916f603d43578b7d17fa0de40db8d010fae374c196830316a6179474f839701761f6c6ed8d9b0926125426f8639074e202c753880d08e214047cd834509223c9c7bc85d31ed2115c0a887751dee3bbc4fc89e909961a8450e899b16f62cfc247819311ba1acc6ae45019a021f5c6e9832d06062d4c2f28e9f072e009c5be80f501761f6c6ed8d9b16f21abc249849509be18e41d3880b09223c9c7bc8b7b1ed20034708890d1d4e20342388f9b08ae1ddc2668f8288af3a7c75380270f4a1f6c70484570eb1137e21786fa836f0d147c58f8d036e14ac5548aab02da0aac37582e508ea20b205dcb79001a02ea264c6b10be103d65b88b7d004e18f407a8b790d6a05842e9834305d63bfc4b38dc286872ddc44c88550fc21e7c3d0883b0a6214fa07ac6b516f2157c0b08b771132174c46d84c910aa0d0c175855f02c235a464880f50d15133646981b688af009c6e98d9b103210bc22b44b39d3e1d62258c8211b99115e33f8a4109261bea21cc2d915e510de02282dc88670c0400f802118662f3404d442f9a02242c5b8442b97ea0d4434643e196f2174c4bd43dd8cba144a1ecc5191ce90a267598e191a8a27f41448d18874f18dc1e0436f95f23bda0f7c6ed03dd026656c809886932dec341862c8643000c77a402796e2009c4fc899107210afe70d8b76852f1dac52f425d8e3a30dc3dc41b79f161444259828504b902ee5bc8b7701761ad43e94027804e2df206dc899064d009e01389a31729)) (q (ReplayFast.packedGroup 6 0x3d9c5bc8f031c22190c68c83051e4e184422586a70dce3a7c37684dd150a317c6e78dc1055d08ae24b8b79166a2dc435289f905aa2df40d9856700c219c456c858d00c219c45108b7d0936125c5bc8b3516e2211c422888d10ea123432183051ae2213c35386f3135e26f43b5878f045618d4316458d9d5e0c5c4e08d9f009626f43d4858d091a1bac40d8bb71cae0a5a2c3cb71090e161a2cacd5f0965161e0308593156915d62c98cac899f1fb44c24415882a3da2005c4a1001512d6197800a8943133c40043c98f661ef44dd438b987a29f42598f8f096a12841e4403183c600c41c5838f191d026e186802315be2bb468e899301360b9477c4535862238f434582eb0a69158650d87f28a6b17a40538c2c8a57379c31b86948a1f1f64428450d8ed61e3a280ca190c9113760118adf19a60bec3d844339d66109421984d79cce2a12269cbe315090efe23b898f077e30fa264c3430f6111be38984c888b716b4237436f9d660dba030cb7b00c222ec5be439388b60e4a1fec61b07f913463228d96862f0c5c5b8419b8ca6066a174c46505d235ea267c7d70eae0c0a266c26513a22422260cf95153112ee7c98586896b3e4c2ba44b39f262a6224ccea91019122e7cd859488ab39a434d44339cd223ba212c82f11dd0ff641788f086970d2c3c243f385d60b5c41443a79e4a2dc21d0c60716f5033630280cc870715fc2664363906e3ca2190c4270e5d091e70c82470e5d0c7e0e48b5718a22462149cb1b16722c620dcce1304ce0a92050c3f30141033624d80cc80d336bc6d882330e6501860308b71037201a4149806100d220e441d8bee852722644cd8a1d13ce35c43388b950d9a32e443541dd96362ce458b41b996f601844cd81dd00d233145b88371121e166c2f68d7d07120e445be8381052606e416a8e1f004e05fc51e84b500ae31ba149c06113362dc43f086d5144610a212cc33f0d7507ee6ae87ca820b022408241dd96e201a40308371121e18e20ebc6bd053106e600c8432812b2dc45a28d0106c501a60308b7100d226344fc839080d32dc40308b7700d22dec25b853516fa122c2ae83711226154c2c08027121e24441a2899b03720e2478e85d3122e143c26e851080d32de40308b7b06e2244c03481d703ba2dc4030899b06e224444878cad07ae02544e28f2883bb009c5be8367093a28f20ebcb7d0afe2ddc01a81b306ce176400a8c6e80d301844cd8b7916e20dc4488890f1bce244c7cd8b7d0a6a3a7c50c8f671e4e3bbc7088b771ef62dec68087d71a2e2d1433881b902960e246e9886f081a18dc6ed8e191bde202c68c86171d4e20340ee8b7100c214d474f8e1116f20dc4488890f037218dc6f38d011a2e2d140a58dd31bb637bc68c8eef0fae21bc70c840d1016185c5bb867112262864793806916e2018429a8b7906e2244448781b913360e244898b7716f6075a0eecd8903660b540348d47038e387c3d2857f0eb211542ec84d31f16135c288406996f6009c0bf82ff1d4e3acc75d8a631f363d9c5bc80611ef62dc45638a3d00d21c6477b827f145901a67c58f8d150601a455b832083af2df42bf852d0ace358456382d50bfe180c7098e1f1ab630e434581dd03ae172c77483d107a62bcc160831f00ce120a0dcccad0b7602520cfcd5d06e1066e332819e829706e4181406180c23b2c5b840cd86f22b82030c14b00c22dec0668a37004d03365b88e3316fa052c5bd819b03f5015e066805684471d1416a83a083f701845bd89790bda029c18086bd18a209e412082c882972dec1378060817b31bc2ec406182963acc5b88061168a345c30d8eef1e063dec5bd8d010fae066c707863d1a3e36246e98025004e14ac10d83fd03f60cb41238785074e2064597863315f21bb430b88ef1e4e34247cd80bc841f0e5c152419b96fa17b444c8b7112f228847c8819b106621d425d8cdd19860e0c3d087470a62159c15a86991eea26b425c8c17057a0acc69186bd04f2137414c84cf16d2058c24c419b9ebe009a0a5cb7100c22d1468b861b1dde3c0c7bd8d010fae2df47cd819b1c1e18f46c4812307fa13443fc87850bca3864213814b041618cc5bc861711de347c0e38ea904461bb4107419b96fa0de45bd857f12f23e6c0308b71168a345c7778f7b1a021f5c3b384b716f23d9c7938de70526374c31b89bf065a10dc5ab819b04b201840848b7084b3362444a85d90a56109436982bd18de09642b08f3d00a2109c22586330d6d0a4e5be8b71106621d44098383130a26944d685d880c32dc45a28d170c363bbc7818f7b16f634043eb8e1100c2366c1818865085e1fe43c285e51c32109c1498b791ed216f4259872f0c2e23bc79386e711f63e6c2ca8315022e1d2c7c98d5f18be29840a58b2e89672dec1498b79096e2dda149cb711e4e3e6c68087d700c20c0c3fc8d17168a21943c285e51c2238642138d9b085e186c7778f031ef62dec1498eb30e5e19c43088a210c2e3a7c477814b0bda112c75386ed1d7602f46848e0900462b7c3958177060a34742808d7085272ddc5bd84b71ece2df45b88f271f3634043eb806106061fe468b8b4510ca1e142f28e111c32109c6cd842f1dde3dec338861114423a7c40586170296112c3a78f8b1f1a2a0c55b86f3060a3e0c259414b9bce37bc4018d1902963cc453b82928297) (ReplayFast.packedGroup 6 0x21b445c8c11046d02ee5b880610a16121c56c8671070a0a8434c858f06c60ad4510888916fa157413f826d16e20d145be855d00c2023c25f8da703dd012e0f8804b16fa398c0f981f90aba1b140578b6d0ba60134082823f13120924330404b96fa07c42ae80af1cc62db41a2804d00c2012c3a287d50d5e0cec51d807501720afc053810f01f221b415280fb17ea187417b404b83e205845be855d015e398c5b685d3068a013408282e1009a07c4082806115b219c41c28a2116fa15740578e6316da174c1a2804b0292051c488858b08d2295c04487d5067602e427f8ee105c5012e030804d16e22df42ae82d502c2078c0258143165228ec0828ad90012288433880af1cc62db42e98345195a2c542f981bd05be1db429781df060a02cc605841716ca001460a888d0175077e33886a70242201438d886d0c4506f66568b2900c228ec5108b7116fa398c2ae8b6d054214c415a845d16e61f540de864303be23441828183095a0a5c5a842fd897a0cda17bc5f31a090b8635784c7092a1f5405c82d98a5e15120f8cb7903e20b6417f829a85b301345bc827f03e10a6e5b8848700c201342858b2914762b643388385054232b41b18699162a193459b424b80c2013418080a7165228ec5be864316e62c5c6898cad0be6231413c824b0492295a13fcb71090e01842858b2914762b643388385054232b41b18699162a02a432685f3109901d6030804d014e2df42b38b29147620cc2e78f1710263eb429889a513aa01d44888c94827f1b9c09f41f19e4e0b3c7778061009a2de468087d71b12048c3fc8b5316fa159c29586811ece186c56c8eb31e062dc45a28671144218441c28e9f0286384470c83211a8a176c373827f1b361b140f88a3701363de414d41f19a021f5c09187f916a638646a2861b009a3c0c5b88d470736063454286ed18be053c0f8427f9ece186c7818d010fae01840268b790a56048c3fc8b531c22386419085db0dce3acc6a28de70d022df4200818d0dda317c0a7848b062a045c2598d5f0d3a3de461e89790bda05dc78483671a2e0e6c54282d906dd07c62458315022e12cc6af869d1ef230f413f81f085b3373c677862a81772df42ae806116e206cc16a81611cc62d546928847108a1c4c37580bb10361432167c25d16e10abe6e081408537364c09fc8fb0dda122c62f813f06290a1e7848c3d028109ee30a8241896612ec3db423f87d20fb4560852e846f243c61b823196fa159c0308b710a16121c2988747195a27840da82b51c0a244c4b98b8b0faa3dda0a0ce2911fe122c0a08314845705a43a341bd96fa005c67d41738966045a0a2cb71148e1a6437884da80132cec004414396e2018443a88330d0e3c5a0a0c1170966130420a8a7c827f165408b4105965a01845b889910a523814488890f1959013e7148b791ece1a0439b404d96fa01ec5be804d092234b2022c045046e2182026cb79009a05046a6818316fa17a46f68a39027e050c082847d16e2164c02784bd056a0a8433681fa809f2df402681410bd237b451c813f028604142c98b711d7a05cc0a28b7d1a5a12941f585c518a2070469480a1009e08f43304145890e166c3f0410587d62df42f48ded147204fc0368281014e0c34143839702e61224082856705d213fc6d58de508be15ec3708479042a03a4658414396e226443ef413f8bd22cac09f823f07ea12942dc4141809a029c2f48b7916fa34b425284a70282009c2f483eb157e111c22180a708ee0c445be8d2d094a129c75a81bd06f205040308a3b16e2159c174814305061a2c14d8cb1187e08c42bc89ff0b422a7c1c88b01181d050e1748b7d0ace111c0de83790b8a029c2f4827917820bf40448403080e2bcc17b85f482832df45b88e3306020c7c628827904820b3a050c0a10be901d618081b305aa391413c404d96e2013403a81410c7a34045b88b451a2e052c3eb8e0f081a1fe45a98e190c6e379c5bb806d1ba6293468c86331e063bbc30d85db16fa22ec7bc8d890436351c40c81291e4e186c0308b790d023d9c7818b2f06de1bb4784831d080a053c6af838a820b2df40d4856709120fac2e28f2b020a254c6e485f482833b2c5b8407596e201345bc81410b8a0fac719802700ea01845be8a3b07d622ec5bb889916e217a4510867115b23e440f3884f1ec60c4c7c18445054a1a2c17d8f1104ed05067658b70809b2df402680d585fe190c32c8ce6809b2dc406a8b7d004e0de42f481b305aa171469683eb158e0ba40318c9b06121614026831b06260294354803d0c223ba2026c141028a050c02687670b7d03565b885e916fa0354115806d03820bfc59582e104f60b641278241030605e451580a9014a12f42fa8363055a1df41578b790ebe2dc4444806113f2132c18b86a11756164c2ba87ab194d0abe2d5831b08460f0a115c0d50bd22de45b8848700c22b643388b290b0e15d434c83630c9a02a442640d585aa03540368b2281ab34043eb8b71168a345c0a587f916a614ac31b8de71b1219ec1e0842716fa34b42b38b7104560abc1bc80d5078a0f1c1dd8611086a34ac2d942af9dde19c45108b7d1a5a129c30d82d50366159c5b88f031d661cbc2c985db055e21d441986df1f22240402a898512321c6c4d286a9097a21b40da8f70855f3bbc510861b07d617145be8b710c6e))) (q (q (ReplayFast.packedGroup 6 0x58473180af05c201840268a3b16e22d1468b8d011b3612846c4834b0016384470c842700da008c5be855d02c20b540d980571dde10bc56c861b06f23c0c6f386370cf6346431985db008a0c1432180b31e4e184422586030bfe3a7c37684b718be3de42288141187a3c2422d81c70c5636c45348a7704661f64313832b16a2087c375869f08d23492022c06d16fa15740d980af009e0112036cb7d00da013407c802308ee01845bc8a3b06f22dc456c80a704de0c0403a80f902122dc203ac0750ace2b1c07d842b0ea217cc1f7809c81f72df45b886111f0502761c88b1713fe11a404e40f980da008c1808b7d00c22de456c80f903660b3c15f80fb158e023a07dcb71090e01b45bc80610a1614c412540f980da008c1808b7d16f2159c0d982d5057e02cc047409d8bae115a047cb7d0ace09bc23b837916e2184407c8f8310da1d4415283ef1a26384a036c06d16f20226030802315b200245b882ff036e2df42c48a3b06f2159c57586111f0613fc04488970fee023c4c9872b0c5a16d451989490b15023e5b8861116fa0de403083570a3a33b426c89490bc102265b886110ce228845be8379009e273c189842b1b560fbc1c68e1280db01b444c80610a3219c456c8b7914762dc41aa8f63009e0224243838712d214c448788be8113008c5be8f830089013e2f985ed009d01b67088d9b085e19c468087d716e22d1468b814b0ff201845bc86811ece2df40118379009a3c0c4db840d1c32186c51080571dde01b43ed88030c66176c0d9859d1e4e112c7c186e70dda317c0a7848b062a045c2598d5f1ef215fc2f681770bb2136427783571b5901b602b8eef0c36384468087d716e22d1468b814b0ff226dc70c8637081a379c0308b790d023d9c0268f031b1219ec68c86330bb601b42f68f791e4e112c37386ed11f6317c6af84bb062a12cc08b406d85aa2df40d98567004628845b8806115b22de41bc859d1f0601141828c0b06ae384c28e84691a26279439e8343129214c41e3876d0bb213642f0404f80c22b646e38a2116e219c435384ad009d011616a8b7d0366159c0118a2116e219c40308ad91ae2273c38d804510da1bac00282a50d1633d413b404585aa2df40d9856700c20bec3b58297100a1ea40f58045007a054c27f852f0625015e5b88a2113f226444f3404f96121dac379404b96f2174c5be855d0382122465e8b6d05aa1abc24a82d91b8500c66ea804e805b174c5be8d490aba06dc0e08b7109122db416a816109fe08fc12e8031098a0224047402396e2008c084804b004e00b40368b7d0e8a352425e855d060e070416a82cd00ae0584628823f0faa2f0c2b6834f12dd01b60118b7102123d9c0258027004a013401681b700c22b6451b809b1ef234043eb8dd3065a26dc7938681086e186c7598f0316e2384470c8321059e3bbc2ed86e711f6122c18a81170966357c62f8a611b2635143088e9e805b34043eb804b1ba610dc1968d1716e22d140a58b531bce293431b83c10642009c0db806115b219c41c28a21009a0094011848716fa0704340861b1d663c0c2b382d501aa180c2ff859d0e3a00b47938e9f1dde384414485db1a321bb45428c5f08a201b47b385d302c217241338bc307ca3bec6e78f79055d01b617f814f09160c5408b84b31abe1a747bc8c3d1ada3c24140829f1b9d008e0258027197a2df4244806d0e8a015c16780231a921f5417e40238c363c0c68087d70096374c21b832d1b12048c5a986371bce29341e08321004e00945be81c100da0b3c77785db00ae28dc7bc8f2711060c2c65e848909fe159c03086811d663d9c37388fb01f6043c2ff802312221e8464a87a90446085422f874280472dc45be8a371ef201341678eef1e4e008c65e848909fe0184340861b1e06122c18a81170966357c62f8a611b26351474f89ff013a1832087c0a716fa015c17f8567091207046738055145e30dc08787a1192a1ea411181f306660ef2087c14319ce01540538b7d146e013417f82cf0e8a32f424484ff00c228ec04e89db028a12f416f8d0f0be6043c748414585d22df418580a705fe32f424484ff0ace07045b889ff08d21d0c6c6807d1dda31520a1cce7014e1d1417f8b7d0ace12240e081a30aaa314425e8203066a0ef2087c8e50ee2228204ecc37145e029c51d8ad919ca2b1421d809d107215647d640fb80c2012c012868111f63d9c793804d1c22346459786ed18be357c25d83150966045a036c04b004a009c0118d010fae374c21b832d1b12048c5a986371bce29341e0832105aa32f45be848909fe159c03086810c363acc7818b710da628843b0859d1c9a10cc793871d1d3e3bbc5428b2f0dda317c2288dcf1e1230f403685d31a922db44ab8ce30a5e2e641c7808f8faa0cda011c2ff197a2df4244806115b2008c5768b4d0872264c0c0818480db3d9c026869d04f5012e5be81b303e201845b8804b0a16121c298808f01f60c04036829b017503ee025808f00c2142c5b884870a6222240f885d3068a2b643388385195a0a840538363028a1bf44fc84690afa295c1248c7681770c043a285d3068a02ec07d8a5708d20e4207dcb7d049e09542918d4b16dd02ee12e8b70811f0184026850b16e2121c44481f1068a2df42ae8ad90ce20e1415082b508ba163c34c80bb1a9212f404784bf0e36) (ReplayFast.packedGroup 6 0xdd4016414188b2147a09fcd9b1c161e0c79b8516827328847294129825a02fa092c2651499048e7818a7108aa00c43768c5e82333c0c30d8dc0821f0b6c0d98a410cfe0b1c24986aa8113264404d8ecf0111041662f80318dce00c2059cb7d0166045416d810505fe070443480c90355041606388f6820306fc4938f6a81f714545be40f58122165c2e5854e817b3c0c2ed8a63027d02ce5be8115016629742ff8603017a03d45108567008e0b6c23382ff03822bec071817913123cb4043877303b603e616f8b7914762ca448985431932209c0b2866b029a13b407487c90eba3a8c1f3834716c503d65be8567008e0b6c03f846705fe07041bc8f830252341c5068bdf1dd2180c2ff833907a60f4402d807d00f20a2c79081ec81d31fb41508a4f1b2d02f63cc80bd1a9e292c04d88371ce902f63cc80bd121e24446de8d4e817b1e643f68d4f1322142473a40b396fa07040598b7914760b6c7cb80bb96f22ca4498894506f634ea059c9071a9e02be4c88df4813b026c41b8e888137264473d409596521bba02bcb290ebe2b6c561853100ae04e2049c9070fda2b6c150408f86b60a62044c8371f3900f60058b7d0366157c01e407585aa06cc449864280db0ff43738dcf07be00c202ec00b00c2123c6ae8e54809f0c040538272809b1244630404b86f201162bf80bc807b2ddc16a81b3190d00d65ab82c68063357c0a78240805b186c7818a710dda317c2288dcf050d002e005802d16e218f2016c00b16ee013402e883b1072357401a804b061a275c7938a371ef2029c68087d716e238cc6e9832d136e10dc7078e19084e18dc6f38d890246293468c86331e060114777861b0bb62df4244856700c2009451d8ad9005a026c74f8a6314c2317c228804f07d20fbc1f68ce505c628fc1138a0108d2287c03685f308622c5c2eb8267054a0cfc52b809300ea2df40d48567009a3c0c0308243047a07ac0f081fd007a0f3473b8eb3006101d613e818302f20d2431684bd168212fa036c0a7061a2df46f6868d17ea12f433b404f80c22b645be803509120114025830d00ba275c27f800b16ee20ec41c8d5d146e159c5b88e33004a28ec02785f31c5601b45be81a90ace002c5bb846508d2117c0fb8ac51e4239aa036cf2b19160a943d88347068a0b942eb8ecd03b20aac3d084d080bb012c01a830d13ae012c0538035061a2df40d4856716e2002c719802500ba127c6f682730a5e07cc6e4405d96fa00d4244804509fe012c51b8567009e018456c84ff009a2dc40058e33004a28ec5bb85f301be1ba45b28911120638fc3fb83a8809f029c18687b50dc21a346ce827903e6080c0748f2b08f211cc62e404b96e2002c719803516fa1224030802516ee288456c8f91113219c4027804b145620e441d868b1aba0b8c1f784450a79012e5108b7719d624043f086090d9a1de2022cecb16e100d668087d716e201340058e331ba60cb44db84371c1e386421386371bce36240918a4d1a3218cc0128b771e06366c01384011e4e3b2c777861b0bb600d41378f79008a00b474f8a6314c2317c228804b1e5e206422d8f09187a0502025cb71009a002c719802500c22ddc0138a3b008a00b43ad8b7d06f2159c025805d07de339458b84690bae06e202ec00b16ee2dc47198027006a09bc0308ad9004a0114016875b09fe11dc3a88d5706a20a94080886c8097002c5bb8045107220ec57f853e808b002c5bb804d16e238cc0138ecb006a09bc7bc8d010fae374c19689b7086e383c70c84270c6e379c6c48123149a34643198f031dde186c2ed8f271b36100401287e1008a018456c8b71120e2e0c30688590f9e284c4aa890516821db42f040459d3e01145318f2f14c2206462f845b08a23c2461e8140808b002c5bb8b710fc20bac23b8f9100c238cc0128a3b0eb6011424f80df099226ca022c47716fa159c0308b71001638cc0128a3b077e2fd41f78351130e30e201acd010fae2dc4026800b1c66374c19689b7086e383c70c84270c6e379c6c48123149a34643198f0316ee3b2c777861b0bb63c9c6cd840100c200943408d1703ce288444c86710896071c74f89010d4e298422d871b18be3c244368451187a300c30a80950916089418a812502e500b641d883900c22dc442c890480473acc726843280172df4011806d001a00d400583070046017423b8b7d038201b439f83450aba0de45b8802d1a920c2c053888318a21674292856f02320b4438d882c806b0114012800b009a0414025803500c21ad45b8403596e20134005802300da011401281050c220bfc0db8a2116fa07042e983450aba0de40da864f1c263c7424b8034808b002c044403593261ec41f78d04801701b40118b7d0e7e01845b8800b0e8a2d5c022848700ea2df4011806d0e7e002c3a28b5700c20c0456c8035057e234407a816f011d01d601286910175015e41b89aa808b01b40118b7d0e7e002c3a28b5700c22b641a2855d16da02bc07a87d50a721abc19d818314762a7c27185e10c1e25244aa85f313c20fbc31d400b8c363c0c02b8eef1c22340418187d700c2002c2068d9b094226dc21787db14f6200c31985db16e2008c2438a2100da013425b8f790b3a3c9c2258e9f0dda317c2288141187a3c2422d88191ba6142c11582308017015c03685d3068a2df42ae8b6d0366)) (q (ReplayFast.packedGroup 6 0x27c0958cf6802f0de40d98567008e0b6c2338b79002e0d144a582dd0326007c04681a7025613fc4768d6b1aee0b7c02c81ac81b3119c05880b913fe196c57b83790c7e2ca415688cf00a232b427f8b15135620942f987250aca0edc44383ae817307941bc82f101dd004603f801116fa119c023800106f206cc2b382db00fa027430185ff005a18fc049807b0ebe2ca405986710776176463787d516f6050c5ef834715f60ac418287af02bd004600082db008e2df42b3809d036601f430185ff06f200b431f846701260f441e98011119e19cc1db83b30d12036404882cd01fa03dc1608a1d0e36177405c40d980022df4233804706f206cc2b382db00fa027430185ff005a18fc049807b03321a240cd88cf07721764008800f07a20f543af8b2916f6050c56e84f709563e0457d8091095e0b9438982f5027603da05cc11317e9015e02b883509ea0502049c56705ba3ba416983ae805b011c2338b79002e0b7400f808d034e04ac07b401796f20d1416e847502ba07b411680b90b8e2bca000cb7d013a01f477781b30ace119c7088101018e032433880f914420ae42338b7d00021844070848701c60b7c64c8747122620dc34c83631b0e02a45bc84f509ce193413c40018ce203240638b7d0ace119c681800118de043c2a9858301d2201c071400181661f6c0628d1704ca288433880c9018e3acc5be807b0366011c16d846700023c9c6cd8b7b1ef22b641c2850b01261fc474f80e31c321cbc06c8a3b1396005c0ef8ee91eaa00b46d38ae281f303e45be856703663cb425e40f981f231bc2a9858301d23cb407140f98ce22df40d9856708ce2dec56c80e91e5a038a074ca210dba3e5a00bc0170a1619c456c83850126288448987ed01d2293c3dd86410306234407c40d9802e142c3388ad9070a024c2b38b79068a077c0aa87d511a20e8c48981ed01fe03643f682e5036d04065be81710d1218445ef833902022884023846716fa01fc07ec1b305b6024440382cd01ee21dc38d80fc83332c7c5be418d855a00dc49982a50bde2094553417182022df403f88070979043e5be807f100e12f2080c10f1d662df404e807b00fa3bbc02384671c22000479380b31b362dec7bc868114762b644e58f030c3605c433881df070a3d9c0cc8d1704ca1fc470c872f0bb600c462f86ed0202241c4888e9f195a35144d5818d0a62382c2858d88820302745bd8b7d00f6043c51d89cb1e4e1a040598467008e05c456c81df1ece3de403e8eef0c363c0c0008e111b36066468b82650fe2386439785db0062317c3768a2116523acc0d98c1102023a7c5ef8d45068e364c6068cd3059a0c1409c4101820224ac490864a833335445be417195b206cc2b3804705b6244c6a88afb060a19c451082631822237c0cc81b9052e0792087c07d16f20d142338ae4813b2df40d98567013a05c433e852d021e079c5be81b30ace0de431f80c706f206cc2b3804705b6119c1dd83cb1dd221e41d78877068e01e41bd8bd482e32df40d981e7018e03240b8889518de383425e417183ce031451080b3013a2df40d98567008e0b6c5bd81710a9606f418282c4837b119c0238ad9018a077c0048a3b144219c459481b305b635c435381bd144227d449141bd81c62f7c03c834717aa2f9c49e836a82e319c4489826311be0b2c0ed830503721bd204ecb79021e2de45be81b30ace011c16d846701661e743388a2103be244c1bf837d1822256c106809d018a031c0df815503da05c433881da82e3140c5bd409d8c422df203ecb7d0366159c0238467165a26440f1817106f218fc0de81c70c0617fc7018d050a1217cc7448ee917be0f4c1e883470822103c20483ff03b2031c06482b901c607845be8379008e380c2848e891dd20f441e9856708ce384c7c18d050be602742ec807d051507860228b7a83b32b7416d8afb01da0bd46548313164a01fc1348f05087a2f9a0e3c17103c606f45be81b30ace0de431f8991008e14b444a8b7b013b3414284809d0dca17cc7748bdf076a0ec420483ff087d05c60f1804705b6119c5be8a2103b201ec05581c716f605c45108913031d05c60f08bdf082203b46b582b91dce038c0b8890f122205f44538cad09ea09d20ecc1e316fa06cc2b381ef16fa06cc0ec880703d507be44a854b16f6324c0e341eb96fa0b6c0d98913144202cc338804716f6098c46f81e7018a076c37a82cb060a06e20f3c62116f9078e5bc804708ce078c4898ee683c707844a5410f821e2df20f0c907015d077e4a582dd120e25c460841db95b2244c27682cb060a0a5c0cc41d986fa2e4a0decb7d0c0a06f20e3c9911476380c2848e74837f2df406380c9081506f65be81b3192632d20dcc4ed013206620dbca21036e388c52741b7944219c42858ad90e7635741c2895b0c8e184a0d5c2db170a15042fe41a3923e2a320c2cd91023106061fb894282e712cc26086811ef629f20b3c4bd0a6d053e3388a211226098c60888df0331052656c89070ce214647cb87ed18220e144928efc80b31e5c3ee89ff06c61a64444865700b105167bc80bc82871d7c561850b15b628ec59485311c0a2c5c41b8cad17ba2304535414196f21d7c5948b7b0afe059c16f8791148a20d43a686f915922c3c0c1849d18de15940a084fc805b3c0c6a2861b150a10947b38b79017a) (ReplayFast.packedGroup 6 0x85c0b18e75136a00a2057c1011c2200046e98b1f1a2e274419689b71c3207240578e9f1d66351406b880b015a264459382d701221ae431b8de71af20b7c58b8b0f1cea0e440ce89b113ee27bc5f3823b01fa26445938b1714e628840558d031e4e3d9c34088c91e2a2a743908b4d029602da07ecb7b194a058c4da80fc820328ec5bd880681ff2d4c12340fd957a061c60340f9839202b2077c1c90026003c5bd8c6f1c1902b62b38f2c812f02b404b8c9081c3125c1bc84810b3e152206cc06106f21202038c07100b9033e2e9860b1d8d02ee17582d7105502e65de8298816f134c09140b586320942047c467067e3cac0c58824808336cc1504039808200e427f808e81671aac07b40af920e02ba04ec5ff06bd026e308890711aa0fbc5c6829c812b288433c853e8127010409a408d85ce011c2b38f2d170a059c4304089970e08542b5886080fb0b5c70080b117aa011c0a9856702cd009602e802480f3024417685d104bd01c6000811516ed01be03c807280bb2df42b3800b143201845b8805d0112272c4cd8ecf070200ac24b8a49147606d46568b7912e60d142e083530a5e01ba02ec05d00f62df202ec00b00c20174038806115b2002c2808a1911d62df45b8808d0366024c046807100162df403081e900fa28141808aac81272eec3c3846f060a2d2c1318c07032e243c1bb86b307b9017602e8061001601c42808cad121e395202ec09507c20172046ce3316e101f60d2800a80bb01c40058b710b760172038c00b16fa01845b8837900e201f45bb8605019a2eec3218305032e34e41bb8d3d16f2125c1c18521167e01ca041cb770c0a11c203ec07116fa01ec0388d2d00e22df4005806109222a045bc407980162dc444c852080ef002c2828b7080e7002c470806080e3002c4cd80611852125c51d86ae809f2df40008b7710660004027807109222ddc44c807b11b62242038c00116ee2de403885cf002212145948a3b0f1625ac29883e3049a1f7450a85f70bf22aec40f8e4f0b6222144608b6b045d01c645d8b7a809f013c2f48624809f013c000883316ed013e000804f00222ddc44c8b79090a04e43388a21120e25ac46a8f9700e22ae42148207041208142d18599032a1392038c90713e23b0a027c0011c663a5a026cb7d094e1b5a022c9fb072100460008b7716fa20cc719846700221e8c61287a10f3e1e4c29880470ace20ac1798ba3170a3a5c6b88f7506ca14da008c001113500360268b7c80032df4022837900021d9c008883308ce013c5be8045001a0002027cb7915022ca451d85cf09ea209403f8b2519860b6c0238567036602c405c8f050aee11d443a89ff06e6058c1d7845d0d3219547c04045809e2de459480011066011449f80110b9e28ec7c88ad916fa119c41282db008e01c406283011aa6046c78b89a50a623574337853d088a32fc13c82490d8101c600081b30ace011c16d84670166004456c88990292330c06e8a210ce204e466f86f5052e058c0a78a310356213c7c0404f96fa004400088331a9e264404d88c70922068a022c0b3000200445568b7d10662ecc5bc855d09e228644758b3f13362b641a285d5102e02d4022836108ce011c3ee834517162d8c4898d30808b1384271804e805b2e4429b401185b6011c5be81b30ace01c45c286f516f60004419804516f22ca427a801100e6268c5ca401196fa119c2b3804705b60314180811b00ee004401689070fda063203bc567133628641c087dd0a6d01ce000846705b6011c0d98567170a1bd45bd8f89113203740548d7100e6000457b8639070206aa039c0771226241c29b808d00e501de41988d5099e0fbc43a8f5d0376285a039c12f01ed011670a8b7d036619c4510807f12f212f4281804501f501c60008cc2805b3e4403f897903ad004603f830116fa3e440168b7d12f2119c06280110d7a12e414c82b3007600dc6df811b0f1a0a9202cca8906da1904182873880af0c1415c82a70e121b44458404b96f615fc4bc807f1e7e0a62022c55d068a119c01d8083075e241c4b88a8a805b01fc4bc8b56803f0e9c36d858a802f28843388b4b11be06e2008c30100fe029c35e84bc8003119c5be82db008e159c0d9807d013a01ec30185ff00020de400882b9005a2df42b38047018e032400b8379036618fc0258b7b008a06cc2b383790c7e031c02382db08ce024c00f814315b62dec105835d00ad007e00f80e2808b15dc16d8467008a023422482950d063b4441a88370d5606b403b8079017626242a98f6b051a01c42bc8a2f132d01165be8567008e0b6c0d980b106f2119c23a88791e5a1aaa016c0e3003e3ba2008cb7d00020de404e85ff0c0601ec03e81b30ace011c16d8467005a2ca431f8011016207942bb8163017201640008b7d013a004416d80470ace06cc1bc807d0c0617fc016807b01b201fc02282db008e2df42b381b306f200b405881e508ce02e406c807f0aee2dec039808d08921a0c07b8ed1106a20dc09680cf05321e5c03c85650aa6177c638407396fa0b6c0d980b106f2159c023846708ea21e4796829880b32b745ef8ee90d460d1c1e983d1011a046c42580f70e36033c033807300e21fec02c899b1e6a271468240598bbe0c4c1fd843c8097012c5be401f87aa011c00f816f029a262405b81ec803f11d427f8627011a)))) (q (q (q (ReplayFast.packedGroup 6 0x2443ed81b31b5e1d0c0568e610d5618440e940678fb601845be809d036601f40488f311e5e13fc059800116f60b540238743015a398407180f700d6198467f8b97048a01b408d8067025e04b47b2886300d219cc644813d08a61c22035c1b3015a011c2b3809105aa0fb4297808d00d613da059c46700c101f6030800105aa01f4235846116fa06cc22080fc80fb01f40308f2f1b5e2df457b8567008e02cc03080470ace024400082d500d60e041d240b38a6e244c1b8406b87f6034c5f2806b016501f6030800105aa36c46d78239088201f4133828515d217440a981d5039a03e40808b7c80fb018423387db00c22df45bd88070366024457b807d01c60294347410181220b5407e846101ee2bdc07140fd85aa36c46d7823900d20b043018a930c8503e60308b7b025a019c160848281e3033c364841881df266c78a40d58016244c50c89e0816b020458b40a186e2002a040c5f3072d01b6355852f01010166030800b167e28ec5b88a1d08de01cc0cb830500e9005600a8c96806f29c45bd8f790d0201b200bc01700b2012c005899b16fa2dc47658389060e18141f58f2b1c7600dc050405980b2000416b88af0122171400b8b7d08ce00ec02186a90ae61a2c1f88339066203cc20f40598002024400b80c505ae2fdc2e2846701ee0474251833f1aa9005e5be80170936181419e401780b228845be8605012a02d45bd8b7d00b218143388ad901aa02f400b80ef052e3802077cb7d0c0a016433880d5017a026405a82ab16fa18145bd80b501aa016405e801715b228ec0c488df15360cac64f85e703062724233807c81332884353401796f62b643388a3b1442026400b86a7122626bc15588df1b8e00342d38af1043a2f9a06acb7d0c0a072c2fa40b596fa06cc5bd80b500b22df40bd82d70c0a02f406a80570c5e03242fa40d595b205b40ba8c9f015a12f42b382d7016238042f486670006288430284b10306272415289cf0f86042c72d85b7117902f61828899058902d602c8a2116fa181404ac2d70ae2297202ccb7d0c0a012c06a405795b219c444c8f6312d1012e02e8026807f2de439a838316e900c613883a0805f30642468569065100a61bc856708ad006631b8de71ba6274419689b70169003e00c8001012a2c7c018800f134a07240568391028e119c04882d71af20b7c51d8b3f0096058c7a7401996f6201a007c6710052288401889a50fba1fb448983910002025458f84670bfe0b5c04886b90d7e003c18282b900ae1c2436880f1005e0b0412c82a4801f025470880010c6e374c6f38029144200c44d287dd163e345c23387ed00b2293468c861b13a20cb44db86851c32109c74f880b12260e443018f27001e3bbc16b80910d721afc6bc8f670032186c77781c9003a008419f8e1714ae02f47bc8ca502fa39ca00cc0ef0032010c01f86d10e1a02a435686bd1752051201fc09105ae03ac09882350266158c2d940318052119c5108031001e000416b80910d720b7c6ae82e307de268c020801f057203e4000802914420b7c6ae89e500620b8c4d180410db60b5c0488467009203ac30186bf039204c4099803f0ac61dca07ccf2b01df356c3458bea812b119c018809105be0b5c06e8095028e0594488801f1b69025601482bd01ba119c51086030bfe072416f85310e8e02543ee883b12260f5c05685f30212000416b80910d721afc3b7802f0e520cfc35d811f026e2402068ca210fb900c60e480310f2a02b2018c2df001e3bbc0188a3b0d02201c0688f7914423c9c00086371bce024416b8d791ece07246e989a50fda119c3ee861b1d3e02b406b87931c222c7c68b89d1065a26dc70c880b00b2293468c80bd06b21acc3f18c0681a33574510853113c101664e881c9015a0b5c407817905fe26240a985671eae2f2c345404b8a622b640048a3b14421acc2c881dd1b2a301c590818b040208a41a388d880632dec4034029820200040e48c2700520b5c07c80ef1ba6345c4e8832d136e18dc6f38685084e03f4319800f1dde02446bc8031039203bc61380b700b2184448388591a0612640688a21120e21644478a3b00960b1418284f30272390c79187a7043103465108d17000218dc6f38dd31b12035409f80750a8e0c143388e1101a21c1a02cc0011ba607246138d1713a20cb44db86371bce0b5c74f80ad14c638641e08e11149a03744e6880e8063201c7bc868114760004793809105ae35e47b3810500020724613809105ae35e47b382df1aba186c17c803118be1bb43598059058a0c146034105991a02ba080cb7b100d03e63c980f881fb384452e81251a3103be0008dd3184e345c4e8832d136e18dc6f382d71c320f047088a4d01ba273413240b79b2621246b384d6815f3c0c376861b0bb6041202cc85d19c1012e33c89628053072405680010392309c51082d701221ae46bc8f2302a6201c06a8c9115d22dec51d8ad9005219c402a82c5060a09ac4d387070d4e0f2402c4029984e288404882d70c5e27346508467024204e40848ad9032200bc3c4400f93222c9c16f800f012a357441d8e0501dd003e00780af0052125c51d804a8053072400080af06f22c7c0568991164e024416b8d79001e004c16f8b17161e02dc5108b271cea2cec3f68029033a25444d889f713de1c341478be6816f2dec637857f194a) (ReplayFast.packedGroup 6 0x402e40118022017201dc05d1ba634043eb832c806b003408b403196f218a43aa87fe805b00340168001006a2274018899100be0b5c573855d008a23547658b951222166c63f85d31b6e1134021803b1d1e0d043bd86e3021a125c3ea84c713660ad4052816312c639d41ec867516ba156a01ac00d16f231fc41c883b1ce900c64898ee6805b002c36c8024801b00345be401781862532009c899020500362c9800d002626945858428802700345bb8013107620e429f4013805a00345bb8017072211a401880130b2600d4005807b0fc20bac44c80670efe14fc76280d113be342c15a8913011a333c2d48748807f22646b8403596f62b645bb8a3b1336140450c8e490ac210b41c8859b16422c6c54b87e11bf23a5c4f98710802f00d4005899b06f2004c0068b77005a2dec0188a3b00f617141338567009a005c001803f056a051c0b4883b196e0a4c3f08b2105d61b1c71e8475067e013c5b88871001615844cd87dd17c2246c50884d51682207a027c60108fe1aa41a6403f805a2dec01a800b001a2ddc2b0899b167e2dc40188a3b007e028c3ee89ff02a22ec45ce8cb714220a4c3f0853b0ab100fe0068b77007e00d40068b77002e01dc001856700f60ba4005899b005a2dec59f837916e2342c3cf8ccf083a187c2a683090f2e16bc0c1858500c900fe00b8175007e20e43f0865f009d005e01a837900f601342b382e90016266c0168b7b167e2dc40188a3b001a2ddc0348d0b0f3e1e84667841d0a9a0c242d784a518621614029807300a2002c4cd8b7101462ec415a801680a33e0c028861f03060192034c02d001a2dec5bb8031006a002c2b0899b167e2dc451d8069006a159c00985c504ce002c4cd837916e200345bb883b10721e5c7c1803f05f60a946098e1280d30a4c58387e10c32197c59081ff009e1f745f0891b122a284426a8b4115a2143c3074065975e1a2c658845f1c25014641d8692809f00d40068013005a2dec5bb80310b8a099c005856113362cfc1bc8b711476387c23481b514222d042fd8c08807f00340098035005a2dec5bb803116e2002c4cd87971f062cfc51d80530bd2029c23b8534806b0de4027800d16ee00d400982e70d8e1e843cf853100f60de401f856713ce274c5178a1d0b5e16dc75b87c4809f004c01a82e7115e0a0403d835f0122342c18485670b5614cc2a6403f801a2ddc1bc801300f624a401f85a9199d00d60068b7700ce00d43bf883b0a7d00fe1ea83cf00c900d6585877e80632de4248807b1a59005e1fc8299055a397c150400d801a002c00b81e9006a01ec6968083004a0fac016803100b100d600b80cb005a2dec00680251476002c50e8b3f13362dc4004846f006a2dec51d876b06b100d603981970e2a225c79a89c3181228cc4f3401780f6049c2f4802d16f600340128a3b0016287459f899b16e201ec4f383eb0e3a11a47958d2d0b8a26fc354801700a21ec417d8dbf00a5003603d804f094a129c355803f16ae00d400688f8809f01ec696403f818e0602016c07b09360cf2009c04f00b9003618082b7060a004c1bc802d0002003404882a917ee171415d809b07d619847c14013801a0aa415d82ff002500b6510807b16e20184005802501b2028429084ad167e23ac4a789af038a210a009ca210b8a012c7c489010002119c04880a900d2018c48c803b002e02e45bc400d85520adc15d807b132200b47658b711a663dd40068b79002e004a016c37913220aa415b82bb060a01ec00680e1038a1ff45bc8b7b164e0c040368a1d054632a40358421167e119c42e81cf005a2cfc5bc8983007e130c15586b10e0201ba016ce010162159c023802c80db01ec15b8379001a2de40e28b7b01c22884180807b05520aec699800b164e264415b806d08ce1f740458085011a232402b406f938e23a4664406d85760aa405588ac80d7287423d8b7080d30fd44ba403596ee0b5c01a406790721c3a032c68b05ce041c032406381ee1c6c0764053804a01dc037403380e2264463d809105ae0fbc57487c71922096c5bc828105061744007807f0066119c25e8edd005e021c1d7855701e900ce3018507145e0252017c1c1012212f40ab83390d563d02013c03300a603da00ac027002a00bc5be401596e232a400540138c0a06cc0098015056a3b9c3028e591aba14645bd402f80c600bc30185ff00020b5403489070ace110403340699dce009a033c047046636c46d782391e5e01a4231853701160a1404f844f0251018e01389131dcd00be3ed81b3004e29a453b8c2703660b5405e8a210ce202640c780470ca20aac72c8b7b16f228ec593802e804f01ac01280671476002c59f805d0436009c5be8a6914ee018c066806d00e5018e033806b004a28ec0058b3f04362df402e802706f2159c16a8db11b5e20744118f2f1e62266c58b81dd0bae2c8461c806309aa0cfc0da87dd075901b65be800b16e2181401e8075060a1482035c06b16f9002656b800880d701b42eb8f311e5e13fc03380010b9a2de451d806b01220b5453b807d0fb60b540d9806d048a2f5203ecc9102c6119c20d8347109626bc1728cfe80db3cc4797806b01221982035c06b0fb62df40d980ac80d714bc3ed83ef16fa0244035806d08d23392036ccfd159901ae000846700d5019e0308b7d00ce02cc7988f2f09fe)) (q (ReplayFast.packedGroup 6 0x2fba00dc00300420bfc1828b7d0912007400d800b001220e441d8a2108ce1d1c3cd866d0fd202443848a6510fd0086001801d0036299c5be8071091200246e9800b1a2e274419689b71bce20e441d86370042357451084670046002441c883b17dd008e7818f271dce1d1c0358eef012a1e6c33683950082024430d81fb1d3e340c06b814b149a0f0440585db010629845318d191c1e266403740218dee3e42005c0210006002c5be8009061a275c41c883b01220fbc4d1804d0a62128c43681571dba1224001879b08ce024433681fb0f020bba010c009107220ec51082e2801700244c8883b107214fa004c021001205fc00582731f2100865be802500062df45ae899f1a160bac6118567008e28842338023004200a47ba87dd140d008e0018b5d133e2df4611856700e2342c023886108ce021417580871a4e0c3c71a895304a6020405980a107de2e5c2e8807510d9002e2f6800980060024016800b00462df43c9889f00fe003c02d400980062dec016800b0046228c5be837908ce28ec004803b0672062c04f899316920a445108f97120e0e5401889311f4d008e0018b7b005a2df40518467012200ec693848902b60a9427f808101e1002e5bd802d147600ec5be80530016037c0278b7b0016033c040800300e22dec01680a31476002c4c389a51346258c2eb8de7015a209401d805314ce2df4793846701223bbc00486371ba60a9476e83f300b2288468b89d1065a26dc0118e850c1a037403f800f004e12f401783aa809f1224107402393a20cb4759861b1e06340c076814b01ba293470783c11a3203fc1cf80230095002e001803b00a6299c5be8b7b005a02b47938eb30146186c233807101223c0c77780091ba6002c1f789a513463b9476e808d12c60fcc02c8d1713a20cb4027800316f600b405680a30122119c00589a51346014c1f78ee516fa02344b18a571d0a01fc007802e809f340c14e814b01ba2d4c7078e1901fe013a02cc0030f021b040628e848017000c5bd802d147626cc233805316fa00ec5108f750fba002c1cb84890006024417388a71d19014e001807101221b0a027c0770bb60e7c025c6ed010500b65bd800316f22d3c01680031a9e2de201dc00316fa013c0268b7d0b0205fc01d804b000617b4233803c809f2dec027804b16f215741a080530006012c5bc8b4f0059014e04a8b4709e204443e8404f87b6013600184670051012e00180a31476023a01ec00309f6039424b80ab00b2175c0488413022203cc27e403b804200745bc834109bd00de0018b7d13c21f744898f5480530fbc4c88f2a804b228c244400b800601c471a4009947602ac0568094800f056424a8b6e8007002c662800b00062ddc44c8b71000e1c542f186b3145200240018b770016013c030400980d60a82003c061001623ac59f8ad9004a28ec0018b7716e2036c4d78a950eda02c40cf400380c2002c59f8b71133628740348029009623ac3388ad905fe169c01b803b0052012c01b817f00c22b645be803d001623ac33885a705fe2dc450e899b13ce27cc01280bd164206d451d80b900122bdc2ff86030126000c334897d1712061c0038197014e23d41de84e109f20cfc35d8256807728dc37b8ef5015208844e3403780523acc0058af71d3e017431b804d00c214040128a3b167e266c04e8a1d13c2243c2cd8e111a322a1401d89b7078235140258dd30b86109c4058f2700be3d9c04d8eef00a62bb401b402980162df457b8061004a02f42eb8a1d133606d4014406980c2009454e876b013100f6049803c80a7002c0308b3f004a2b6403488eb14762dc4029883f0fee0c9a006c00d016902f600680ee815f00340574037801a00da007c00d001d02e600681dc816700341eb40b1801a144a056c00d0a4d02ae0068eaa809f003402740a5801a3a2a051c00d18fd02860068704813f003458a409d801a2c3202cc00d161d00f603080251476002c130803d112a30c45be80590049017e02f8af70015017e04e800b133628740da805e813b00340498061004a28ec0058b3f11d62b6404f884314aa027458b409f96fa012c0e0858101f5024e5be800b0126018202fcb7d06f2174c2ae805e813b266c005409b801a002c01286e500c1013602e8dd31bce29340068061004a002c59f899b01de175c50e81b501aa2bdc5be856700ba12a4133804d005219c44758ad90b4e01a439683e71dd5026603080251476002c59f8630812b353c005409392260de472a408d8352002c04880470426122433040358d3a06840b980348117383c03b408994ca2efa043c15b1cc902160128b4f16f100b67738911121e2df4016859b13be2262041cf6718be1014033cf7916f62de47b3868100cd00460008b771066020c00889071e95020e0008b771066182203eceef0c360be203dc90706e101de6f3881080e7293403940758a3629b404440739a321d8470780151bc501be16b83a680cb024417380471eaa28c4251833910da03dc00b80c100c901b653286d101d501ae0b2816902d61d1a034c76b153a28ec548406791f6165401a4065835e023201ac035001a122a01cc0390015017e008845680530004014405380e60092020cd5d008101460498b7080870fbc021404f94963072026c001158d011634b81f50361010e1a389a9191500d601a83148003) (ReplayFast.packedGroup 5 0x7400c8d1d002a3a7c510860c802b3d9c3738b7914c61bb40418c5f04de00d475981848027000c008801d003600645bc80091b36345c01f80231442119c68180051b12009444f801500aa13ac2748a651c5e00dc1928530800b000c0048f89007e070c2338a211132008c00e801b003200145bc400b80263bbc00880091b36374c19789b71bce18dc25a801b16fa3a5c00f8427093218cc05b802100fa002c1c080030056006c233801d16fa3a34032400b80323d9c5bc826f0dda3c9c1b784050015008600d801916f22dec0568f030c363c9c01040138046006c5108025113e015434440058f26277c02a84eb14ca1c9c002805700260aac7898b7b0b060c940c185310bda00f2012c0031442006c44c80bb0122119c011803f00a23e24054801d0f3e14c401b84ff14ca0a9434580be8047000c44c803f00361b3c368886b0f3e14c41c840218bb6012a00fcd9b1c320f047078a4d002a16941918e8d1b1100760088003003a3e441418091134626944ea801b00322de41f980971702175c49f8276803b226400c8b790036007451d8b7b00322de400d80b30be628843388176803b000c05d8091130e2e0200dc003106620e441d82e701221b1c00e8913008e3dd423389a3009a3bf4510801b13c9007600e8003107620e41b98af70cc620cc048889905ce006429f8f970ce2119c4d18b0515ea3bf45018049126a24bc02287810eca3e2409c8392803b000c41982e70d8e02445be883910762f7c0238467067e14fc6ae8a211346279477e801b80da1b6c74b8900802f2f7c19c80168033000c008816111cd002e18e811900690026001800b16f2002441c883b1a9e264429f400b800601c40048dd30016345c4e8832d136e18dc6f38685107220ec00d80190632109c00e801f1322002441c883b0a7d007e777809108ce2fbc781861b0bb618cc00f808a803b006c00e8009107220ec01089910a7d0086001800b1a2e0c640048071003220e441d8dd31dde02442338021001220e441d8bee80431bb46ae8a2100d6279400f8e0f00ee298c74f89391df9007600e8f2718bd0076228801c8037000c03882e7001220ec41c8d891cea1b1c233801b004213fc5bd8a3b144214fc0358af5009a010c011856d0f9234ba006c00300e20b9c36384ff0882119c04880470ace0de4161868b1c6a0a9403c8b310bae21b41cb812b001a17ac3fd80430739007e0018a2100d620e441d8d5d05ae037442e801f0081008e4b18040803b002441c883b1cea0074033802182fe006c0048839107614442f680030122288429f874707de19b40bb8156803b002441d88391cea025400488391076))) (q (q (ReplayFast.packedGroup 4 0x4e0088a2113c10046001800516ee0b5c5be8011060a0b24483846701c6001e001800f000d0046001800516ee004400780068023002c0018005120e2ddc23380e28017000c233800516ee024458f82d7008e018c6b840098f82000a003c00716f1001600280090036002c6cd80111ba60cbc4db8de70c6e12d400981d1003e3a7c21380211016005c76580148027000c04880050f42006c00589111b2e01241f984670f01002e00187a11222365c024801b07e600fc51086090d960154048846701d90016001801b00322de40058de7002218dc6e980091b36008468b8023000a13346818d890049002e005899101560294522846d00261f7c00c8b790036264405985f3056a028c5bd8003012200745be82e7002e201c01c87808027000c00c8b79003602ac522846d1322024400e803f0046288401b80888017379c00580131d2e00446f3800b0026005c0048d9b1ba60cbc4db8637096a006c00f84270c660052012c40100e500860088dd300363a5c01280031d2e119c01082e716fa024400e801916f2003c062807f0d8212f47ab804d17c23d52012ce0f0fc2039c03b401780060b9c5be8091003a006c00c8b79133602b450c846700f60dc45bd80371226201c0238016802b3bbc781861b0bb60054010c9b90005005674b8f271dde) (ReplayFast.packedGroup 3 0x345c4e8832d136e3864213809100220b5c40586331442119c0078e9f00ee279414c8611067224dc4988d030aa20da40a581f50e410036057800313222df40028b7700fe0b5c000839916f228ec7088dd3163e345c4e8832d136e386477783ef1bce024431b8467009a1e946c9800d00ee112c53184991a063a7c2a3800f1f2e0a6449b833906d215443e689450f06058c01940078ce2119c56c80e9000e038a006c00306f201fc16b800107322de41328319006636240a98567001a0a6419c82108013000c0028b7700fe002c064801313222df41f7800916f2003c4bc82988017000c5be800516ee0b5c16483050015)) (q (ReplayFast.packedGroup 1 0x2dec0028b7700163c9c0648001002626445be8eef13360fbc03f82d707322de47b38681001a000c5bc8a3b000a2ddc00086371ba6379c3428e11163e) (ReplayFast.packedGroup 0 0x1800516ee002c5be800916f6001c00180091ef2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40804000800800000408000840000000000000004a0200000a4200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40804000800800000408000840000000000000004a0200000a4200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40804000800800000408000840000000000000004a0200000a4200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 50, 53, 55, 77, 85, 87, 90, 154, 159, 175, 182, 207, 219, 234, 243, 250] 0x40804000800800000408000840000000000000004a0200000a4200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
