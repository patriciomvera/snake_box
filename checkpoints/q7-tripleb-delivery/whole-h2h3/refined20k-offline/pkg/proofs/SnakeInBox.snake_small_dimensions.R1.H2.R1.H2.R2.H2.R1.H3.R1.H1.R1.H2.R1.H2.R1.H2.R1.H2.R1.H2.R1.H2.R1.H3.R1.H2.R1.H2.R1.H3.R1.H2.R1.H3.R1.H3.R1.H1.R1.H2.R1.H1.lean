import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fa3746d89d)) (.fork (leaf 0xd219c31847) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xb155b2b4)) (leaf 0x3705e0a013a2684a08c))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23dc798e7)) (.fork (leaf 0xfe1ec3986b) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1298a2)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d239c728a9)) (.fork (leaf 0xde19c2782f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xd159b244)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0xea1541a815)) (.fork (leaf 0x340580a012223846010) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x103e003fe)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d2394718a5)) (.fork (leaf 0xf61b435863) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x11e88c)) (leaf 0x1822844f821))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x7)) (.fork (leaf 0x19224444809) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xf8dea25a)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x2023c4778e9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x144681286))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x12689c)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xea1cc2a853)) (.fork (leaf 0x17627c4e89b) (leaf 0x1558fa))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x10fe18268)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 0 3 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 9 4 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(inc h 20 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 27 3 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ce394718c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0x13a844))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xb956b236)) (leaf 0x3785f0a013e2684701e))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xf05d9256)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xf61d439863) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xa212423809) (leaf 0xd85a9248)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x10a60d264)) (leaf 0x1b235462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ee3a473867)) (.fork (leaf 0xe21b43584d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x10ca17) (leaf 0x120890)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x12620c09803)) (.fork (leaf 0x10f18d) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xfedf63ea)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xf21dc39867) (leaf 0x14968b288))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xe3dc024e)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x1da394568a5)) (.fork (leaf 0x1422744a88d) (leaf 0x2b9))) (.fork (.fork (leaf 0x10218428821) (leaf 0x114e22442)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 2 5 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 18 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 11 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(pinD h 7 1 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 22 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 14 6 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ce19c31847) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xb5563234)) (leaf 0x1be27c4d81f))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1021f43d86d) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xecdd2254)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1021c437851) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xd4da2246)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1422741081d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x150870))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x107607262)) (leaf 0x1ba35469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1d61bc3584b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x11f88e)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x79072)) (.fork (leaf 0x19626c45883) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xb215422815) (leaf 0xfbdf03de)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ea3cc59873)) (.fork (leaf 0xfa1d439855) (leaf 0x146685508))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xe0dba24c)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x2023fc4087f)) (.fork (leaf 0x17627c4d88b) (leaf 0x15787e))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x111e1c436)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 1 4 (by decide))⟩,(up h 79 [77, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 17 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 10 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 24 7 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 21 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 13 7 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d639c718c3)) (.fork (leaf 0x1d21e434867) (leaf 0x13b846))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x11d80a)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x12622c41803) (leaf 0x159eac556))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xf45e1258)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1e61dc39853) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xd216424809) (leaf 0xdbdb035e)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xba15426845)) (.fork (leaf 0x1722644b889) (leaf 0x1538f6))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x10d613266)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xe21bc3382f) (leaf 0x13666527e))) (.fork (.fork (leaf 0xa611421803) (leaf 0xcd593242)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xba1340e80d)) (.fork (leaf 0x14224447889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x101dfc260)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xe65c5388)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1b235c6a8d3)) (leaf 0x17a2744681d)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x117e2826c)) (leaf 0x1b634c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 19 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 8 3 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 15 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 78 [70, 94, 14] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 29 5 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x1ce1dc34867) (leaf 0x11de34270))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0xb355f2bc)) (leaf 0x17e2844f88f))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x15069928c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xeadce252)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1d239464869)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x107145) (leaf 0xd2d9e33a)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xba16c0e81b)) (.fork (leaf 0x1a626c49883) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x105e04262)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ea394628a5)) (.fork (leaf 0x1d61b43584b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xc3d802fe)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x5702e)) (.fork (leaf 0x11e23445883) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xea15429845) (leaf 0xfadee25c)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x145683504))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xdfdb824c)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xf61cc35863)) (.fork (leaf 0x1762744d88b) (leaf 0x15687c))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x110e1a432)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(prev h 0 7 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 16 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(prev h 9 7 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 5 5 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 21 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 13 5 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 27 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1d6394718a3)) (.fork (leaf 0xe21a433849) (leaf 0x125643484))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xbc5712e0)) (leaf 0x3785f0a013e2684b08e))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x2023f47a8dd)) (.fork (leaf 0x2022043c861) (leaf 0x149862))) (.fork (.fork (leaf 0xc214426811) (leaf 0xf25dd256)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1e61d439853) (leaf 0x142854))) (.fork (.fork (leaf 0xb212422809) (leaf 0x12581a)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1528f4))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1338b6)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1da1b43584d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xcb58f240)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1322240c809)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xffdf83ee)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xfe1dc39837) (leaf 0x1458da))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x128820)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x17a2844e81d) (leaf 0x63e))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1368bc)) (leaf 0x1ba36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(prev h 3 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 18 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 12 0 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 7 6 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 22 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(finish h)⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x2023846e8d9)) (.fork (leaf 0x1ce19c23827) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x11b806)) (leaf 0x17e27c4781f))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xc214427811) (leaf 0xee5d53a8)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1d638c6586b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x141852))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xd65a5348)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x7e0dc17827)) (.fork (leaf 0x1aa2d44e895) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x10960b264)) (leaf 0x1ba3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1d61ac3182b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xc758730c)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x640a813024043084)) (.fork (leaf 0x15a2744688b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12f82e)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1e638c59873)) (.fork (leaf 0xf21d42a835) (leaf 0x148689288))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xe2dbe24e)) (leaf 0x1722dc59837))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1422744d895) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x10aa13) (leaf 0x113e2043e)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 17 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(prev h 10 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 25 4 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 6 5 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 14 4 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x2d03a03c0700d219832048) (leaf 0x12964b276))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xc05792f0)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x2023c470881)) (.fork (leaf 0x18624c41803) (leaf 0x14a864))) (.fork (.fork (leaf 0xe615429813) (leaf 0x12d8aa)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1e61ec39833) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xdcdb2362)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xda1ac2684b)) (.fork (leaf 0x1b22844c889) (leaf 0x1548f8))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x10e615266)) (leaf 0x1ee37c6c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xcf597242)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16224446889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x102dfe3fa)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1021e42c839) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xe75c738c)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1da3ac728e3)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x107163) (leaf 0x1378be)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 52 [51, 50, 56, 60, 36, 116] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 4 5 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 8 7 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 15 6 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(bitC h 48 0 3 (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1ce1a433863) (leaf 0x138840))) (.fork (.fork (leaf 0x720dc13817) (leaf 0xb255d2b8)) (leaf 0x1be2844f89b))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23dc738d7)) (.fork (leaf 0xfe1ec3585b) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe9dcc252)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e23a472869)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1408d0))) (.fork (.fork (leaf 0x102145) (leaf 0xd1d9c336)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x13e25c0f817)) (.fork (leaf 0x16625449883) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x1318b2)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1d61b435863) (leaf 0x12c651278))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xc357f23c)) (leaf 0x1822844e899))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x4e01c)) (.fork (leaf 0x19226444809) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x12e82c)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x2023c4748b1)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x144e82502))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xdf5b724c)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x20238440861)) (.fork (leaf 0x13e2744d81b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x110619430)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(prev h 0 5 (by decide))⟩,(up h 79 [80, 77, 111] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 16 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 9 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 5 4 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 13 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 27 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xba56d236)) (leaf 0x3785009f1342584701e))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x10ea1b)) (.fork (leaf 0x2022043e861) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe214426849) (leaf 0xf15db256)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xea1cc31853) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd95ab248)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x720dc1a833)) (.fork (leaf 0x16e27c4b893) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x10ae0e264)) (leaf 0x1ba35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1de39c71867)) (.fork (leaf 0xfa1b43582d) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xca58d240)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x18620c21803)) (.fork (leaf 0x13e2444788b) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xff5f73ec)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xf21dc33837) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe45c124e)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1422744681d) (leaf 0x2bd))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x115623444)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 2 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 18 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 11 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 7 4 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 22 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 14 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ce1bc33847) (leaf 0x1398c2))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xb6565234)) (leaf 0x17e27c4b81f))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe214427849) (leaf 0xeddd4254)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1021c434851) (leaf 0x13be70280))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xd5da4246)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x7a0d416825)) (.fork (leaf 0x1aa2744c895) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1328b4)) (leaf 0x1aa34c62855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1d61ec35863) (leaf 0x13065927a))) (.fork (.fork (leaf 0x10213d) (leaf 0xc6d8623e)) (leaf 0x16629c51883))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x610a212422843084)) (.fork (leaf 0x13a2444688b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xfcdf225c)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1ee3cc59873)) (.fork (leaf 0xea1cc2a835) (leaf 0x1448d8))) (.fork (.fork (leaf 0xba14426845) (leaf 0x12781e)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ba3544e895)) (.fork (leaf 0x1b62ec4d893) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x11361f26a)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 1 6 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 17 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 10 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(inc h 6 4 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 21 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d639c71863)) (.fork (leaf 0x1d21a433829) (leaf 0x128649276))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xbf57723a)) (leaf 0x1822844f899))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x2023f470881)) (.fork (leaf 0x18622c41803) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xf55e3258)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1e61ec39863) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xdc5b1360)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xa213c2684b)) (.fork (leaf 0x1b22644a889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x10de14266)) (leaf 0x1be3646b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xde1ac3384f) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xce595242)) (leaf 0x34c3985b0ae15029c43026))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xda1341680d)) (.fork (leaf 0x1a224447889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x1025fd3f8)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1021e43a869) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xe6dc638a)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0x118e2a26c)) (leaf 0x1b632c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 4 3 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 19 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 12 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 26 6 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 8 5 (by decide))⟩,(low h 83 [84, 87, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 15 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(inc h 29 7 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xee19c31847) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0xb4561234)) (leaf 0x13e26c4b88f))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x104a07) (leaf 0x14785e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12a824)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1de3b4758cb)) (.fork (leaf 0x10a16f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x123896)) (leaf 0x1da2f45688d))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1aa2644a893) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x106605262)) (leaf 0x1ba354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1d61bc35863) (leaf 0x13d84a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xc4d82302)) (leaf 0x1c22844e891))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x6a054)) (.fork (leaf 0x19623445883) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xfb5ef3dc)) (leaf 0x388350660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ea3cc698b3)) (.fork (leaf 0xf21d439855) (leaf 0x145e84506))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xe05b924c)) (leaf 0x1ea2d459895))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023e440879)) (.fork (leaf 0x1762744d81b) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x11161b434)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 1 2 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 24 5 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 5 7 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 21 4 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 13 6 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21a433849) (leaf 0x126645274))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xbd5732e4)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x20220438841) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x12c8a8)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da3ac728ad)) (.fork (leaf 0xee1cc31853) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xb214424809) (leaf 0xdb5af24a)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ae27c4b817) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x10ce12266)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1de39c63867)) (.fork (leaf 0xfa1b42682d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x121812)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x19222424809)) (.fork (leaf 0x11018f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x130830)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ee1dc39837) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe5dc4250)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ea3946a8c5)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x11762726c)) (leaf 0x1ba36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(prev h 3 6 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 26 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 15 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d639c728e3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xb8569236)) (leaf 0x3785f09f1342584701e))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe214427811) (leaf 0x12b826)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xee1d439863) (leaf 0x13d673282))) (.fork (.fork (leaf 0x104147) (leaf 0x124898)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xee19c1b827)) (.fork (leaf 0x1ae2644b893) (leaf 0x1518f2))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x109e0c264)) (leaf 0x1ba3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1d61ac2582b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xc8589310)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15a2744680d) (leaf 0x14c868))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xfe5f525e)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xe35bf24e)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x13a26c4681d) (leaf 0x2b5))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x114621440)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 2 3 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 25 5 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 6 7 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 22 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 14 5 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1e63ac71863)) (.fork (leaf 0x10a169) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xc157b2f4)) (leaf 0x1c22844f891))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x5)) (.fork (leaf 0x13224444809) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf7de825a)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1101ef)) (.fork (leaf 0x1e61cc31833) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xb613425843) (leaf 0xdd5b3364)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xf61ac2d84b)) (.fork (leaf 0x13e2744d893) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x134838)) (leaf 0x1be35c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f23a4738e5)) (.fork (leaf 0xde1ac2782f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x122894)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x7a0d40e815)) (.fork (leaf 0x16228448889) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1035ff3fc)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0xfa1ec3985b) (leaf 0x14685c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe7dc838e)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1de3ac738e3)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x11ae2e26e)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 4 7 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 20 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 12 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 15 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c23746a89d)) (.fork (leaf 0xd219c31827) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xb1d5c2b6)) (leaf 0x14227c4d897))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f23dc798d7)) (.fork (leaf 0xfe1ec3985b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe95cb252)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d239c72869)) (.fork (leaf 0x1de1bc3384f) (leaf 0x140850))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xd1d9c244)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x7e0dc0f817)) (.fork (leaf 0x12e25449883) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x131832)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xda1ac3182b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xc2d7e23c)) (leaf 0x1c22844f821))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x87)) (.fork (leaf 0x15226444809) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x101153) (leaf 0xf95eb25a)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x2023c4778b1)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x144e82286))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xdedb624c)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xf61cc2d853)) (.fork (leaf 0x1b627c4e89b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x110619268)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(prev h 0 4 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 16 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(inc h 9 5 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 5 3 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 20 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 13 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 27 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ce394718a3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xb9d6c236)) (leaf 0x3785f0a013e2684b01e))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x2022043f861) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xc214426849) (leaf 0xf0dda256)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13e675282))) (.fork (.fork (leaf 0xb212423809) (leaf 0xd8daa248)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1622b41882d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x10a60d418)) (leaf 0x1ea3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d239c63867)) (.fork (leaf 0xfa1b43584d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xc9d8c240)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x14620c11803)) (.fork (leaf 0x11718d) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xff5f725e)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xf21dc39837) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe3dc037e)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x2bb))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x11562326a)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 2 6 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 18 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 11 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 25 6 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 7 3 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 22 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 14 6 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ce1dc37867) (leaf 0x139842))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xb5d64234)) (leaf 0x17e27c4b88f))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1021f43a83d) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xc214427849) (leaf 0xed5d3254)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1021c436869) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xd55a3246)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x14227c1081f)) (.fork (leaf 0x16a2744c895) (leaf 0x1508f0))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x10760740c)) (leaf 0x1aa34c62895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xf61ac3182b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0xc658523e)) (leaf 0x16629451883))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x2102202402803004)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xfc5f13e0)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ee3cc718b3)) (.fork (leaf 0xfa1d439835) (leaf 0x144858))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xe0dba372)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1578fe))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x13583a)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 1 5 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 17 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 10 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(prev h 24 7 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(inc h 6 3 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 21 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 13 7 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d639c718a3)) (.fork (leaf 0x1d21a433849) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x11d88a)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x2023fc70881)) (.fork (leaf 0x14622c41803) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xb615429813) (leaf 0xf4de2258)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1da3945686d)) (.fork (leaf 0xf61cc31833) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xdc5b124a)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xde19c27847)) (.fork (leaf 0x1b22644b889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x10d613424)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xe21bc2782f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xc611421803) (leaf 0xcdd94242)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x13a2340e80d)) (.fork (leaf 0x16224447889) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1025fd260)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ea3cc72875)) (.fork (leaf 0x106a0b) (leaf 0x14c691520))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xe6dc6250)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x11862926c)) (leaf 0x1b634c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 19 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 8 4 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 15 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 29 6 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x10f1dd)) (.fork (leaf 0x1ce1bc33863) (leaf 0x11e635270))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x11a804)) (leaf 0x1be2fc5089f))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x102a03) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xeb5cf252)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1d239454869)) (.fork (leaf 0x108a0f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x10c145) (leaf 0x123816)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x105e04406)) (leaf 0x1e635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1d61b43582b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xc4581300)) (leaf 0x1822844e891))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x6704e)) (.fork (leaf 0x13623445883) (leaf 0x14b866))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xfb5ef25c)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1ee3d479873)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x145e84286))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xdfdb836e)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x2023c440871)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1568fc))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x11161b268)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 16 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(pinD h 10 0 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(prev h 5 6 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 21 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 13 5 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 27 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1d21c434867) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1721041c837) (leaf 0xbcd722e2)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x20220438861) (leaf 0x1498e2))) (.fork (.fork (leaf 0xe214426811) (leaf 0x12c828)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1428d4))) (.fork (.fork (leaf 0xd212422809) (leaf 0x12589a)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1722d41c835)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x10c611266)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1de39c638a7)) (.fork (leaf 0xe21b42682d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x10210418821) (leaf 0xcbd9031e)) (leaf 0x1ca2b452825))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x15222414809)) (.fork (leaf 0x10d18f) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1005f93f0)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23d4798e5)) (.fork (leaf 0xee1cc33837) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1288a0)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ee3cc5b8b3)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x116e2626c)) (leaf 0x1ba36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 26 3 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(prev h 7 7 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 22 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xb7d68236)) (leaf 0x1be2fc4f81f))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x112a23)) (.fork (leaf 0x1021fc3d85f) (leaf 0x148860))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xeedd63aa)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xf61dc3a873) (leaf 0x1418d2))) (.fork (.fork (leaf 0x101147) (leaf 0x124818)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xde19c17827)) (.fork (leaf 0x1aa2744a815) (leaf 0x151872))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x10960b414)) (leaf 0x1ea3746c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1d61ec3582b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc7d8830e)) (leaf 0x16a2a4528a3))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15a2744888d) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12f8ae)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e634c59873)) (.fork (leaf 0xfa1d42a835) (leaf 0x148689510))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xe2dbe37a)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ba2744d88d) (leaf 0x2b3))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x11462126a)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 2 2 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 17 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(pinD h 11 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 25 4 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 6 6 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 14 4 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e63ac718a3)) (.fork (leaf 0x104169) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xc0d7a2f2)) (leaf 0x1822844f891))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x20238460881)) (.fork (leaf 0x18628c41803) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf75e725a)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1e61cc31853) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xdd5b324a)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xbe16c2784b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x10e615428)) (leaf 0x1ee3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e23a4738e5)) (.fork (leaf 0xfe1bc3582f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x122814)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0xde13c1780f)) (.fork (leaf 0x1a224446889) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x1035ff260)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1fa3d4728d5)) (.fork (leaf 0xfa1ec3986b) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe7dc8250)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea3cc728e3)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x10a163) (leaf 0x11a62d26e)) (leaf 0x1c23746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 4 6 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 20 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 26 7 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 15 7 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(bitC h 48 0 4 (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ba3544e85d)) (.fork (leaf 0xee1a433847) (leaf 0x1388c0))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0xb2d5e2ba)) (leaf 0x17e2844f897))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0xf61cc3585b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xea5cd252)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1f23a472869)) (.fork (leaf 0x1de1bc2782f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x103145) (leaf 0xd259d338)) (leaf 0x1622b45288d))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x4207c0e81b)) (.fork (leaf 0x16625c49883) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x105603262)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d2394628a5)) (.fork (leaf 0x1d61ec3686b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xc357f2fc)) (leaf 0x1c22844e899))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x5602c)) (.fork (leaf 0x1922a444809) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x12e8ac)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x145683286))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xdf5b736c)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xee1cc33863)) (.fork (leaf 0x1762744d893) (leaf 0x185703604))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x110e1a268)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(prev h 0 6 (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 16 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(prev h 9 6 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 5 4 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 13 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 27 5 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1d6394718c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x125643274))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xbbd702de)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x110a1f)) (.fork (leaf 0x2022043e841) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xf1ddc256)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1e61d439863) (leaf 0x13f677282))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd9dac248)) (leaf 0x3603c0600b115c2a048030))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ae27c4b893) (leaf 0x152874))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x10ae0e41a)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xda1ac2682d) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xcad8e240)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x12222408809)) (.fork (leaf 0x13e23c4580f) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xffdf825e)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xfe1dc39867) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe45c1380)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1ba2f45089d) (leaf 0x2bf))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x13683c)) (leaf 0x1be3746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(prev h 3 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 18 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 11 7 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 7 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 22 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 14 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1ce1dc33847) (leaf 0x12163b272))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xb6d66234)) (leaf 0x1be2fc4f88f))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1021fc3d877) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xee5d5254)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1021c434831) (leaf 0x13be704de))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xd5da4346)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x15a29416825)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x108e0a264)) (leaf 0x1ea35469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1d61ac3184b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xc758723e)) (leaf 0x1c62cc51883))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2402803004003004)) (.fork (leaf 0x15a2444688b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xfcdf23e2)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1e638c69873)) (.fork (leaf 0x1ea1d439835) (leaf 0x147e88288))) (.fork (.fork (leaf 0xda14426845) (leaf 0xe25bd24e)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1be35c4f897)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x10915f) (leaf 0x113e2026a)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 1 7 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 17 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 10 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 25 3 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 6 5 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 21 7 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 14 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e639c718a3)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xbfd782ee)) (leaf 0x1c22844f899))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2023e470881)) (.fork (leaf 0x14624c41803) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xe615429843) (leaf 0xf5de4258)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1e61ec39853) (leaf 0x14267d284))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xdcdb224a)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xba16c2684b)) (.fork (leaf 0x1722844c889) (leaf 0x154878))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x10de14426)) (leaf 0x1b235c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xde1ac3382f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xced96242)) (leaf 0x1111a7))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x14224446889) (leaf 0x168eca592))) (.fork (.fork (leaf 0x109159) (leaf 0x102dfe260)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1021e43a859) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xe75c7250)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1d239c728e3)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x13783e)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 4 4 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 19 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 12 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 8 6 (by decide))⟩,(bitC h 18 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 15 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ce1dc33863) (leaf 0x11f637270))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xb4d62234)) (leaf 0x13e26c4b81f))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x10817b) (leaf 0x1478de))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12a8a4)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1de3b47586b)) (.fork (leaf 0x1021c43786d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xce12423843) (leaf 0xd45a1246)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1aa2744a893) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x106e06262)) (leaf 0x1ea3746a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1d61ec3786b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x11f80e)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x73066)) (.fork (leaf 0x19623c45883) (leaf 0x160eba296))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xfbdf025c)) (leaf 0x1181c5)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ea3cc69873)) (.fork (leaf 0xf21d439835) (leaf 0x146685286))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xe05b9370)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023f44087d)) (.fork (leaf 0x17627c4d893) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x111e1c268)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 1 3 (by decide))⟩,(up h 79 [77, 75, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 10 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 24 6 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 21 5 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(prev h 13 6 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf21a433829) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xbdd742e6)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x2023fc778bf)) (.fork (leaf 0x20220430841) (leaf 0x159eac292))) (.fork (.fork (leaf 0xb615429843) (leaf 0xf3de0258)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1e61dc39863) (leaf 0x14167b284))) (.fork (.fork (leaf 0xd214424809) (leaf 0xdbdb024a)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x20230440841)) (.fork (leaf 0x1422644b889) (leaf 0x153876))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x10ce12422)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1da1b42682d) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x121892)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x12223c46889) (leaf 0x14d86a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1308b0)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xfe1dc33837) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe65c5250)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1ee39c6b8c7)) (leaf 0x17a2744a81d)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x11762744c)) (leaf 0x1be36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 3 7 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 19 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 26 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 15 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 29 4 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e639c728e3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12363f272))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xb8d6a236)) (leaf 0x3785f0a013e2584701e))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1021fc3785f) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x12b8a6)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13de74282))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd7da8248)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x620bc1682b)) (.fork (leaf 0x16e27c4c897) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x109e0c416)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1de3a473867)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x120810)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x11620c05803)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xfedf625e)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x108175) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xda17426845) (leaf 0xe35bf37c)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x2b7))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x114e2226a)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 2 4 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 11 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 25 5 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 22 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 14 5 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x13c848))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x11e80c)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x85)) (.fork (leaf 0x15224444809) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xf85e925a)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1121ef)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x143856))) (.fork (.fork (leaf 0xd613425843) (leaf 0x12681c)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xba16c2a853)) (.fork (leaf 0x13e2744d88b) (leaf 0x15587a))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1348b8)) (leaf 0x1ae34c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1d239c728c9)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13866927e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xd0d9a244)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x13a2540e815)) (.fork (leaf 0x1a228448889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x103e00260)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x129822)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xb0d5a2b2)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x11b62f26e)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 20 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 9 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 0 2 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e1c13241b18362252214cc299077f1d644a74205840a09a21ddc7c913ea1f0a1dcc24104d10d861b0894c8763252c18189b305fd0c0e181894a875f1afc4a843ad85760ad413143a79292054423b81a684671f0411987c6871f054420d437f828a08621bec7550f810dee3e489ef0f8d06ae0d5894886ef0f941bac4eb097d0dce406881112b90dae3e7836a86e31ff43fc895c86df0ed41cd836d86760cf4131436186c21ebc1b5c7d304d10da6080810304cd0d9e4d586d686cb1dcc3bb826486c708644ce821486c325343d5823b0f5d0d7e184830f04cd0d766ec8de885630ac460f435b856230721acc2b118350d5e1588c1886ab0ac460b428f851e2cda1a9c28f16690d461478b32869f0a3c598434d851e2cba14fc29f16510d2e14f8b2686930a7c5924347853e2c8a1a2c29f16410a861508b0a86730a84584433785422c1a19ac2a116090cce1508b028663002c57d432f857e2a9218fc2bf15450c7615f8aa086370afc54f4319854e2a0a156c2ad14e50c561568a70855f0abc53242c5855e298a151ca55058a0a8c5234313858a290a16fc9430ad10b7649f855e8533250414c4283927a0a0a09ec93d027902564a0809485b718ec31e895c85a730c43ac8c328563304c0008c14834f069c4a442ab9292013c4a542a9907220ec13242a585ca010c17642a195fe09c4580429f963a2c7c0a9c15312910a6e5868997161d0a3e5958275165905865758ae913222b02077c0ef15a9002e0058ae515aa0a3c00582b3057e2b940b08a95154a2adc00582bf054e2b940b08ae7159a2b3c5608ab315460b4c549428f9552263c555416195aa2a2c4c28a8c80170b6c0b082bf154e0acc54c82b115120ab453c829f05360a8415282a9051e002c6f38de51411002e0058a16851f0a3c51242a9855228ba152c2a514790a861508a4c85370a6c52e429f855629aa0b0c2bf05660a9c15682af15762af45558aa5152a2a5c5468a8514e6299416e82a3053e29145238a41146a058451942dd94aa183452842db857e0acc1538ad115a62b041688ab7154a2a5c169ca8314f625fc53e42d195822aa44c58aaa858b0b14518826b14650b1614f8a34857f2a6c1398a9c85670a9c1588a86854f0acc15f82a705460a7c52b8a5914a229145238a41146a057c51942bf855e299a159c2ad14e90ac615882af055629a2158c2ad14ed0abe52f800314c10ab6536826f14dd0aae14d82a714b50a6e150829b14950a8615282a114750a9615482a514590aa615482ab1bca378c50342ab80162852154c28f14450a9e14d82a314910a6e150829b14710a8615282a114550a9615282a71bc6378450242a78016284a152c28f14410a8e14d829f146d0a6e150829b14510a8615082a31bc2377c50142a380162842150c28f143d0a7e14d8a27053e0a846ee8ddb13fd0a860058a0c853f0a3c50d429b85360a7c6ef8ddd14010a7e0058a0e85372874147c9411431002e49e8a0a801300244e8800a850300244e7800a84ff00244e6800a84fb00244e5800a84f700244e2800a800f00244d7800a800b00144b6800684eb00144b5800684e700144b48006800700144b38006800300044b2800284e300044b1800284df00044b0800284d700044af800284d3250c49f895884cf250449e895684cb24fc4a1895484c724f44a0895284b324bc0054255925a002a129c91f00150946461800a84831da4003423d8eca001a11dc763000d08e63b0800684671d7c00342318eb6001a117c73f000508b639e800284571ce400142298d02001a113c67f000d084633e8006841719e400342098ca6000a103c651000508162dc800683ef16dc00341ed8b6a001a0f3c5b3000d078e2d8800683c316bc00341df8b0a000a0eec583000506962be8006831f15e4003418d8aee001a0c5c575000d06162b98006830715c400341678ade001a0b2c54f0005058e2a6800282c3152c001415f8a92000a0aec0070a8e00120adc0070a8a00120acc0070a8600120abc0070a8200120aac0070a7e0012097c0070a7a0012096c0030a760002095c0030a720002094c0030a6e0002093c0030a6a0002092c0030a660002091c0030a620002090c0090a5a002a085c0090a52002a07cc0090a4a002a07bc51f001103d6289800881e713d400440df892e002206ec4950011033624980088197124400440c387c20022060c3db001102f6158800481630abc00240ad85560012055c2a7000902a61528004814f0a8400240a5853e0012051c273000102861388000813f09bc000409d84d6002204dc2650011024e0b38004811b0594002408b82c60012043c161000902160af800481070574002407f82b6001203ec159000901e6092800080e7048c0004071815a0012037c0a9000901b6053800480d7028c002406981420012032c09f0009018e04e800480c3026c002405f80e6000202ec0710001016e037800080b301b4000405780d6000202ac0690001014e031800480970184002404380be0012020c05b000900fe02c8004805b015c002402980aa0012013c029000100960028025000d008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x13361978dd4881310246c784d71b0910262048d98898f131c6c684d71b05131e2048d96898b13146c584d71b0113162048d9488ff11fc26c8d1888ff0ff4693435b86b6136468b435b87fa34921acc35909b2344a1acc3fd1a410d5e1ab835905a630f21acc4e518950d5e26d8c5886a30d441ab82d318750d5e2728c4886a3136c62b434f869e0d441698c3886a31394623434f89b631521a4c349069e0b4c61b434f89ca31121a4c4db18a50ac6158834909f2300a1a4c4f518210d1e1ad834709f230021a3c4f5181d0cd61ac833509f22ffa19ac4f518190c6e1ab831b09f22ff218dc4f518150c5618a8351016a2c541a4431596722cfa189c313069e0d1c19a8b1286272ce459e42c5863613142668315058a0c4c27b417f99fe0edc67e417d82fa05fc0458452826309c40ba814b026101d6137807b00e9102e138840a88f311fc4a8444f828a113a1bbc90b129e24441c7419b86ee2542004c47900120f2c2828520812b016c2d680948333251c0cc89950335130e4a884c71386130a103c207128d02be13980ae8abb131c4a844bf897e2542264c4c912a1106e20d894e8aab001c39b45538d32251a2a8c0010e8509f613e88c68a9f21c44a7454d90e6253a13fc27f1245152e002876a8a2b21dc4a74281850214522a4c2730b75151e3d8894c8a8b1eb44a645438b5a025213bc00104ed15063d7894c8a7f09c409843e384f60f8a29ec2750d0914ee1378074805709ac015441d883a253a212c425129d108e211894e884310844a7416984ea05a20d4c1a91291067e0cf89468a7306644a340678006019a0cac195128d06760ce89468a6f09c432c426d800e09b217ec2fd129514d634a89468a671a5c4a345318d22251a297c28112550c16182894a85f70bec4a5452d91c22542295c8e512a114a600489308a4f23744a8452591ce2542291c8e312a1146646f8950898313044a8433784de162a157c0090a4102d619b80b515e62bd45758ae902c2042456a8ad9158a0abc18ecaa901762aaa05ac31d15aa148c28c80b5055e2b1c556831b098a133418a82c509ee0c4c51f89731481148e18e8ad50a322b0456282af016b2aa405a8aaa832f065c4a3451f8d460daa28ec05304cd13de27b8a52863b0c7456e44d589aa36b228dc4d51b55146618e8ade899b133453f44c5898a2a3a28bc8b51141144615b894a8907361c6c485110906253a289c94b052e120422d45119b0e22e46c4450f99060c446424509977a1bc45df450199a61f5466a44fb85ca02ac17344f997f21cc45fb441f97962f345de8bbf176226b45d44399873226241d143f581c6261c07043cf8ba61bfa1bac15108450ba6176897105d106be0d789488663252c15b83cd09310c863e887cd12b90c7e3ba877906330dd44a840eb81d625c40734301843a085a168c47d02de117a15fc3cd079e0ace2d5861c854f0fd44a842a1827607ea14fc30112950a6e20f894e851f09ac2a9413b827619ac4a340ef99060c84642400b853613e4147829f055a2c6c150831f0632002c15382b3057e2bec5748afd15520b440778aa915d229ec06240ef95062a5c0778aab15d6180c54640ef954a2a4c5518ab9159a03bc570431986322acc198816115910c7e1988161063e2b34571800b15f913e659c8b4285372d5c5aa84f9168a0a6c5a344f9855a2c5c1a5835306732ce45a042ad867213e418e8ae3055a0c7c56744f995f20c7456e8ad515ee2bac4c98ae8863b0ab45658ac905a20abe1518aae855b0a8c18c8ab485470c7427c84fb055a0abc27b82a289f7133454044f9898a2a4227bc94b129229440288a4e89eb30140038c0689cb30fc0028c4089b7252c62682cf189d136668688171a1d135e26b8d7d116635fa26bc9471afa11bc6bf44d59b52124c6d344d19b920a046e5432f9ba200246e9431f86322ae419784c505662a5218cc31f09a2133418c44d1898a2a4a266ca7b011229f2169c94b186630c41698297129d131654585ad151912f60868266896735742158d5e896321444f68852865b1ea44a64327865a0c9c13344af8292113a256c95111ba27cc47244ab898a254224cc94b06be099c02283b0892f209c4148264892b1a4c4a3449391e6135c4a844918c420784247c62d04d1073e0e681cf04c511fe477881f11cd092e38e824b128d11ee230846312b511ce10f8139040111c607380ed0e3200ec4a3446586d2099c01b80ec88bb0fcc1f8826288b7252c40b830488b325343d789ed0f61078631081e10c39114e1af82e688a31eac4a641e78f96079c3e0444f843e085a03ec20f042a01f4224c22104cd110e6ae88831abd07ee0fd897d03fd10ee48583a7129d10de38c8700885b199442b41ad933206b217fc2ff129510a65b98b8888332ef41128bbe882b242c3c384138eaa10463e589d70f89103e3d9894c83bf077c1048264881b1f2c4ec87c88817197c32c44099b2209f46c944058cbe09920f3c1e70771100e409837a87ff329c65d43fd9a3609ec68e43f99b660fe21fdc94b08fa0bfa1e8c3d11b790fe61e88dba87ef21f443d895c87eb13244d384be87c321d44a743df928e1a4c108869087bb199413443db929611f418043d19b6e09fc6dc43c58d8e1b1413243c18f120f021e1c61d13b6187a04bc6c30d82099200cc019012d081e10386908783)) (q (ReplayFast.packedGroup 6 0x4ec33482008e73043c086847a8e6f1afc39686fe8e6b207c2fc88528e6715ac35c82648e4f359c6b484431a9a3542392c74904d11c8e6ae869f1abd122e162848316b6122a390c8250a491c5e37b82e68e1f091c07146f786160c344ad46f586be0a4418246f381121142074c0e512fa03a2378c5650aae0a3a377cd5f107e35746af88410d3e069429a46e78102088410046db8e061c1c2e883c48daf252c2878c908d432db40de86a1128d1b562878c8c8da70f442bf83f90d811b364418435129d144e22d8513077d1ae647785878e8e2132005c4830b0e1b345ac86cb0d72002a366c31500151b2e0de8b448d8734a41f78d2a89072c3409d8b0e86bb120c4a542c5858a00f41ae46c19b8e0cba35cc2ad01691aa6031806101cd1a9e23a845e8d4b11d420d469f91162224134410995d604245744699904a23a234bc185034a187a34ac62303061872349c9d5081d1a4623b845e8d1f0a4c13b43c38b560f0a31ac6370c6a257218bc31704cd1a3627584ca80ef023c03b468b8b5a083a344c90f0b561f02343cb6d03922dba189cb5b09ad0a8e6638cdc82c30a8c0b083128d0b3234341cc6318ed1a065b6869f16dd19fe6ae888b1abd0106073804101c506f65b681bd16dd19f61b5841106f61d4c2d082688cf7253c14d89b30845198e4a386630d3e14ca33cc7d30b421f1a33bcd3f1aa119d65d8866d972a2e72089c11304cd07b620781ed08a119ae19087ca8cbb0b3416382628cb302440574657921613c44a7465595d62ba4329c111022e099a328cccb19c101de03b853a8c9f30843178c228c9b01340174295852a09da0c6c18d02ce187a0c7c531031e14ca325cd551acd19262ef857b07a215fc19c83f906a5191e3778268873f0e7c4dd839a84672e745d842058b561f1c11982050c45089e426822710a9191631389d70c41190e2d383368c8306943104631816e02e4131462f8e962532316c46700760b92314c2131332085208dc0b7017215e208cc11b0232256a30dc8ef12a2124c0e884aa8c2f05c4131460d92ba0fdc45788508c171a3434484b087df20f44a883ef106a253a304c7310b5a1872302c1370bff053429f45fd816e178a0fbc13702d614fa0f1c1e303ee188a11ec853047a21322fdc263039e04c22fcc87f110209a20d6c947037200e40cc41ab929206b40d545f7915a22922b7c2c1017215ba2f8c25704ba256a2f3c72b0e1a1c0a017c02f017205b401541db83b6076413145e3848e01ec07145e18e621bfa2c2c14b0a7d15e61f683eb04c515de0ca899f032d15d60da81b904cd15ce4a38247026e065a2b8c95111de209428c456f806205dc015456d8b9e0cda2b5c82b105a09922b4cd3b1aa5158e69d8d4e86b334bc68183588abf33646764521995e3322286ccaf1985142e6448c9e8a0b317c63944f598be31e226dc4f509b513e65e18bd6899b13345d644f797322eb2279cb991765122e2458b8886670ccc5b244e596962d9226cc33316bd135e5a58b5e86ab135c1aa85791a61135e26c8d3c86ab0d541ac85771a090d561a4857519dd0d2618d857319b50c6e169857119890b4e169856f19610b4e169856b19410b4e16984f919150b4e16984e518e90b4e169831b06920d5461442d385a6318218dc4d7063615a45f744d789aa158c5ec44d589a2157c5e244d1899a14845d744cd899a14145cd44cd891613dc5c5448b869a135c5ba434d86660d345b04333868a0ccc5a643d5902e0f521ecc92711790986493856c828309840a043d787b20f5a04cc3d901310a262458288827f13cc09f429d8a1a0a7208fc50d023d0a16285828485470a8c2c2431385462b6418984d115e10d161518345099a2b6a204c40909a915f62be84d48b0310242c045df8afa16022edcd5b1ad917666ac8d6c8b9b356c6b545c59ab235aa2dfcd371a9116f669b8d468b7733e423f45b999a2339a2dbcccf19cd16d66688ce48b67333c67245b1994e32f22d7cc7f1929168e6408c948b3f320464b459d86ae31aa158cbe30561166e5f282b08b272eec5e7458d97722f3a2c5cbbb17a116265c88ba48017002c5c0458780162dfa2c2cad906890a8e2c282a3156116165568ac6865f370419743539b7e0cba1a5cdc11b890ce66df8dc4816b02d45b44315816a2d9a005c0b500162daa156c315169d02d62c2833906a60d2c05a82ad1631161618a8b528b070c545a8432f9b860cba1e8cdb507a113566d284d48b03368c26a451b9b42146a2bfcd9f0a3510266bd84088afb35e420444c79aee131a2bdcd75098d13166b884c489b315e4696447f9a1611fa1adcd0906b50ff668383fd09b234521fec3fd1a4515e62bb85791a021364688457987fa347a2bbcceb0aeb335c2b9ccc10ae332b42b7cc9d0ad7321c27ccc7109cb0b4c62e4357985e0d5a1a8cc2d06a10d3e615834e89b7309c1a442d386aa136c2728c2505a630d2272c4e51885136e26d8c5085632fd4158434797e60d1a19acbf1066913d65f6831a86ab15a41aa84f517d613e45fd44f589ea30222b4cbd50ac72f042afcbab0a432e5c282cb8709ef2dc426bcb5d069b0ccc5a4434595de0c4a199c4d109ae0d341a28b1115da0cca26bcb391675134656b84cd955a2b0a162ca4105890d7651f82c4865f0d7419784d11b9d0cbe1978dd686bb0d7426684d11b99) (q (ReplayFast.packedGroup 6 0x109218ec31d09ad24361e287808cb3020432c48c5929a1f3c46246a58d4a253a1edc94b06be0f6a483c94f02a211da480c223043a256a47ec01700220db247cc21f02921e4a479c94b060a25e414f48ed9296120402782fa91d7040441843bd878e0ef2472c8e5129d034606880cf05d510fe243843f11412396240838e88df11bc456894691c72fa41278be6816b02d45ad8b62890f121c4a548e1909627dc4264361910225342fc859506c118e631c863f04d1237e0e683e90ec51f0e2d586948d27251c3888692871f253c275838e8b1f173c2e882648377252c02783cd05f506de0dd81b712b50a6e41283c511d1053e2c78336815f1f044f887c280db004c007894f0af213ac0a7829a80c301ac0368061015d2376014804b0351235e65b8d6719963554670886f0fb1234e5a384e5128e2ddc5bc81bd16b2135a467c72d0b82188a466c78706f923062808cdc8ab7251c2ad88c087870f0c465c8131193205c1ce48c78556069a462c7490b75230e1b582690ea61f2a460c1850aa5159e2b382fa917f1bc42fc48bd8ace0bfa39ac3b312b51c9647785f90e6a1eac33287249173358c26340978eda1dbc04b48b391de1d92457c72d0dfd224e456889c8b2723e413f458b8b26162c5de8bbf176a26b45d448718ede2272129c84d04a62142422c49311de1f8a3b2c9510a3227ac29242a98b9e1744154471781761c0218ecad5063a05822dfc47b0e2d16f61fb895d11f2213a0bfc17f0b7d11fe23f85be869f11fc2de4335866a0d3a18ac31516f502d605a8b7c8b7f1d942df43fd8eca35121abc3fd19b233ca1a8c3510c9e0d5c636483f86a231a23b3c35118cd0ff61fe876686b733dc1ad4487890e252241cc155107d1e1600a88448aa304ac2a8475f825620e2358c7750d611d36487890b0cae1d7a390c72112a118160ba874c8b231ad42c8856c89bb05ac3024375929e13ac1ba44b389261372164c2c910e10efe6ae8d5f09660efa2ffc3e90bfd1d2e3a58948850718bc14146a18d422dba272c58309c91abe357878491231dbc3b68264911f242c292488b921e148a43cc6b70a3121de0b1826490eb09dc131487391de2542438c3e70d1d21be67a835a90cb13c4292484986ca099411687ca908f1ddc2d3837a908b15e43474843904a23bc29248418eea254241fc5f90cce213a41ec9470ab21a4a41dc6610a6d20e609387730eaa15423d6c6f705d91ac647a86b10f591e162c88784906f0f341d2483582fe16f20bdc501129901460288948827f04fc0bd406180c201940fe4831810203aa416ccdd10371d9c67883fc90331c6440048118046006c22480910c5120364428d5e83972db40e58b6e80db01b403881fc80d701ac03781fc8e131c6440587088a3f2db45b786810a3d202e35e86bb04c9202611482688cb3008c010801b08921962393c02300421952360cd391a7e355c2ed85df07a21b041fc857f0e4e15ea403c8fb0a5d092e12588018e0627a43804551892e1d1c2a8455f8abe0d623fdc7ff0fed06764a3819f12ea06723f8c669115a2132167c2cf12951fa65d88bc682132b04084465986d21962224c21f08911f9e20d80a908451f96332884c8fc7254427581d109851e163c285a9066d1f862fc85148fbf242c23c43bf8862256a14bc297077d010e021805301c10ef61de895a8fbb33846b387db99ea35541ad87d98eca350a3ebc94702e2065a3dfc69f0bf2253c3dec14f0cf511de4a7847708351ede4a7847708451ed62198883129d1ece2eb85d504c917fe0ba85fe8f6304ec42547af8d7e1eb648788e88f5723bc40f87a4832f251c23381968f531a7c00182668f4f1adc47a88e88f4b213c4f088548f431afc48688e8832f00ec0cb479d806e114e15c84528f2f04d410f81fa8f2b1d542a847578eaa1d5a3c9c2171306084a3c8c137048e07e23abc75708351e3e12781f88e3b1c7438c80e1006d1e363a987c48f13096c0d34781903e242c474477f807611ac172477d81c601ac072448f8c56123a041c197010614e23b5c1f9010a07f2083c105020e256a361c135028614fa349c9470cd222b4298405180a2252a14bc297129504260b0834502122b52324c2e313720baa2ddc94d0d261512156c48316b625244a38b47037a0ab45b18b7686bb0d74324457d86ba15f20bfc17f0b750d66361817f06b113161ae84c486ab120c361817f058a193c1aa8d5287fb05fc1fe45838906160a26dc64f09b50d3e327834e86a3193c1a8459d8c9e167218ac48306291da624182ac86670b142418332816b120c05a42d3858a193c24182d31985133624182c50999134624182c509a10c6e162864f09060c6a26cc2c50906136226ac2c5090613545eb434d89060b141a6434589060b141a2416189060b140b04589801616222efc35d0bbd10261ae84088b030d742c044c786ba131a2bdc35d0af516fe36185be8b7b1b0c2de435b82fe0d6a23fc17f19f611fa3b3c6c31a651d963618d348b93171c2e482648ec7053c29f4761876a01023afc94f0ebb054410b475b88322f2a3acc8a7115625723a8c6f707c6256a3a7c77d0efe09923a6c477029a069a2a9c9470aa6278424a474b835226840d84743876a00c4071423f977a08fc5df4741861e00dc17542bd857a0b0c131473f92a21afc48785268e7b2bac3198ae88e77) (ReplayFast.packedGroup 6 0x287e4e18942943b04e40ca402b82da00aa50dc20f00ca085a191c3230891286665f8cc68a970dac2fc854b04d1285e1e28920942b09a4002844894271f3c1bd47458e8a151a44dc48711361d7c16782e4942332d465f8cc6927f32fc66545498b421522248c48f127e12423c6c91700660dac3c6464b8b66332c41a8ce110de352c4a78d390886192a4dbc295015d10a621484f289f305644db44cd899a106427c48e38ffe170c471475f88de207421f47538eda1d7a2a5c7530e92152a151c2a306b50ab6156899091a7234c4c84a0f8e0e277c3804995991e26524eac5c10e5a0eca28dc35f0cdd13165758ae913aa19521fcc4c507a2146c1a583f9065d283635588af8b1e22ba356c6ad09b5282e00286389413067c503c13b1099015e02b80e2940b1cb41e74a0387fa3552356c9c909f1164635685909403316c4a58c6f0a1e26e24ffc2b71295274e5a3894712922d6c0de89d293f331dc4eb49f78e5a27ce05d86fe897312e425181f8939b10a44e649ef806a067a180c257060127ae5ef859a93d335744958d5e87671aac3898704849313f41d9824893cf15e43f149b1807626c2304c8f90c11278624b88a093bb2ddc4c849db913e27e444d49d988de209445048b392a2209445949d7991a26524eac2750c710c8e191890093a7135c21449d183aa075c13149cf84ae09b24e6cb9f05610d7664885b3131e20d465b85c519960d724e5c429173d272621484f692af131428d83f88a17255c28549c598ca31da4e0c4f712a925d640d8c6319ba31dc663883b991a265465946d58daa26523eec46d12b51e9e09c835e86bb1f741ae47a1998e20b219acbdb0669191e2148b9f17610a0615b86468493092414045a98b522652337c2ed12ea0baa325c5c50fb2192c1ae465b9aba26346af45918ce620ea244c81d0911044e136810d0225123632d866f0a6d122647787a0878f09341e3828087af074c37f43d584ca0bd62d3859081ef20bc48587a6818303dc06582f5018212241ea83d7091926fe27189bd899e15724dcc5050a1526de097836b0b42100a4d8c3b505c923d6269895a90f3254447a887886370c6c280855e935f252c23e8948935b024413347358cbe2242152c223043a1cd415249ab8e62085a4d4c7530821053e35e814e934b24144ae49a1903a17da342c5b3106916a6637894b18b6143c342414f8b52053a4cdc901043111661b5859508b125be3ec896e92431dd449046d598de252c6328c770da9266640a8528932f087410c4971998e21bc66e87d9103625be6aa8d3f1173359c6a888b90da5185e3a4861691bf04dc46f496b8cae13ac292493f93ae189a471c8910c9f204c3fb457f84e609a2241c73512b60bb406083a486b316ac48b80ae869315fc1fc42c592de24fc4b588e306b2193c1628483069233b2158c96f12e20ac2360c9710d81122e4b5893f09150d764b8835c86ab25bc4b5893f11c60d52285c96f0a1516c64b785b087ff25bc1ff4333927e0cca169c96f127e25ac47182d2899b24fc4b584cc89a324fc4b584d0863725bc4b5893f11c60c6a26cc93f09b1135649f896b09a90d3649f834c82c324fc0b0442992d610a22c4c96b0b11002e4b5800b17222e9a1e8c97107a10fe64b883f8932b25bc651499392d62e3a4c8c96b1719263e4b78ca4854b0bb415280b1089106de0db826c8f5b0dac20644c992a213244d484c08c8f1cd43d640338dda191a015c033005518b61da862c8da725c42c086d2931b24ac139869e8c13052410f84af0c12084a4c5c13b109e27e43d84987915a227229cc46f0a712616477894c930724ac20e498192a21dec2b8497f88de22724bec9b505c525e6133835f04f20baa4bbc0bd12e7024c1334143811a021c0cf4133828604cc29f497192e2253c6d789191b6125c66d784f11b6125be4a68c990ef2326a4b6cbb7083d15064a687710ffe15024b5cb8303a62e123adcba9176a1d6a01cc03905cd012e025826692d30ed44a049678e621c0a4b2c03908a5258e3c7870292c31fcc3f5840e92bf1f646aa495986e2103a30bc87f10a905ce0b9861692af14144aac4f909b5254e5ca8419173a1fa24a2c2470dcd250e1e680b3073925061e680b3074124ee2e5893a8e9f1d3c4a6434588920862084c93f068a042249fcaa901762aaa493cb9f1762249a49ec76718f51cf635986b504c908de1af82370ded0d1639e834492771c643814107820e046431049398112151228ac36b0f721eec34a43e187c227bc28a49378276213249ac17502ee0db21d5c3c907560e72499c6650961235e4a883e50fc51cd61d48734864f320c1938c84868f0cd45e38bda8117022c133433591c60cd2158c8e30b162edc1588bcb0b3a2f7c2d7834707fe1d9c2d98c7b106a32442e28ca511ae0d7226dc8e309b5166e4718346817f238c2cd404991c60ac2015c0bf009200aa02cc05900ba083a498c151084d1b5e63e86d6925f25443c18526925b20a441d466d9796107c284866c92571ed43668266924711a425847a38f4627dc491492996da1a8c5b7492788322f1a492c46910951ea636687a89013063c40485328503134c14047a38f461e7c42549238f461e7c4264317990632140778316924323bc3c0491f8e1a1c6c4ae491d92020a8248dc00504d11ea63da87a892230204076407f80fe)))) (q (q (ReplayFast.packedGroup 6 0x298404a41e188fa0fec1658507115a25a4168813103a220e42b783b5078e18bc153839903360e7c1a984ed09d2205c1e4894f017602dc40e87a5110610b442687730eee04ec32f82650bf6027c13c82350cd204ec0b281630c3a078431085ad0bf2069400184950892093c39d86e7019e14ec13342358de217e413985a114ce02bc53183db0dee08d40a285be885b19e405d862f085a21340018695027619a432f85ad0b4e17ec000827904ca112437881630aca18840d28495049e1cec37380cf0a76099a348cad502c20c4c69c85011b3a110c40e884d11fe21144a98d4b066a171463186d71322332c670886f0fb235546b3858106720d242638d631aa234fc40d8cdd198e0d2c65945bf837e05a229dc37f04ae16fa294c5f9126608121fdc3fb07ca0fcc051863107de18bc2b7845d06da0b2c28383b5074a253c0eb807b0a7616b43b884030f9a1f4427c8a41102e09bc2e9847d011e14a4395872f0c1a1a443cd87f68a53299c34a85f906d61e9413a861b06be13b4294479b8cbe2242348c7fd0f3629aa306c60d1162183447d884c8a53298c05743fb8a0e0b2c47a894f0a521cb42e983d7102616ac533813112ce24d41c1869105ae0fea4b3c507033523d62e988130a5216ac3968a670ee2141c165862f08fa13e448b80af07ae22b440e829705f606ec1c1869506a610b2294c56f076a074428382cb0ba604c44b3856f10261dc42e9862f0a521cac397881d14b6207445681d11026141c2e9876f0eda23d447b88fb06a60cf419d836d0bf609c409d8a6f112123d63f587710f4a2584536887b10fa1f3447a4a5b8fee26843fc87fd14e1259e4a788e50fc6066c04f833d126a0e442fd869103d207cc170875d14ca259a294c56f0262204c3b885d30c5e2074381871b0e1a29cc2e987030e1a1c6c40e88ad0dfe074440987710a0e1fac3b7876d112e29b424988f706a6130c19e833b06da13b42fd82710a5204ec5378a5a94e71fdc4d087f9116e29c645a83f706e223dc3d24a6f8c1a1f344234a6d909a077c2284a5b9122268438187f7116e1fe452d4a6b87ee1e92534c11500cd299e028804f0c391e763ce844894cb093c38c80e294c70a5c14f4a618e72038252fc4eb02a2083a3d7c4eb12611d76275875c884f13ac23e81510f5e02b4052842694bb0294055845a94b71c6c38683f7115a207444888a50f4a22d447b891e8fd32e743f4833485a3119c16843c788c60f1a189c4e5062625da52cc65f10990ace39682b294af029405588f28f5f054410b87af074d294e2d685e111aa1f0247ac91f0e011ebe02384488f5705640ae86651012212a346c17504c504c63d787750c5e04c41f2894f0f56174c2f38a56826315bc16585070c5e11f4098833d067624d422f846f11de2094426813b0bf504c631788ef104a22b4426813b11de18bc41287a50f5e0ed416585070ba61dd423e81d10262179c39b868d0ba6179c3188001013e239443d887d14a51a361d283cb0792295c4a7837509d6054434680f308560c0447a4a5790f621f43a98a53904a174c4098a170ede17dc3fb88b706e11ebe1da87af0a0e028c25d83f314a91ebe16585070eea11f447788250f5e0744456862f109a04ec3f287f10ade04c41b68a5294ab18c41cf456f809a15ba529c1d111de25a41da877507320e7c40b80bb0c62000404f827911ca0ddc3c08a170cfa15940018557089207ec24f86290b5a1a5431287310df206942278495128a099a528c63106dd293e35b8711149910b646185f90859293638089df0e0d292e38985cb0e0128ee5e3859a93ab04244ea8ac0945f1d9c51d43b38b820eca072c03b076a03924fccc910b610ca64aa8509145d06760da819c845f08bc194448d928e091c0cb434b929631bc28789f8858f0b1c246432f86960cba524c5a50c3926be66e835a906f02cc41b48df907e31ea0b8c17111bd192e4c985b10c95226e4d7889a8f2b1d1c3ca462d858218b21a9c49311de130219cc33906a5291e575863915d129162498a2a9487271c2604a41856e20da061c0c312b528fe017836e947b058426b4a3b98f628e6648899090eb0db443a4a37997e143251ac36d063128ce01d83b501c526f627089bc9137252c44d8481129101160228066946333346704915922a2662517cb9509a210644aa49bf8fa61f22194c16510150c8e27084cf098508de4808329064508d611b82350ded171e011807d812201f20a7c5c7029d263e6ae87a91abd20ce48786988d1f0ff4360448d86761a3a1a8c8330d66123205fc0bf06a1012602483508b3b02fc2ce43d1809216721a5c3d106950ce61e883388b63263c2d84993931e32e24c8c98f196d0c5618a8992816b02d44c9459b97c2166a4bbcb79132124363c1890c88e3093c2384839937e25423c2c1591071154609385508ce700443c2459190461642124c46d04910f861f0894e887f11bc21f40f180a21cc407886208c0b18144a444db8d76208c339840a827b04ec09e42df80a20b7a038c07112ed133626684da945b206c2908cdc9457075c03d81f894172bac5748a0b0ca928a63968704944f338465f8cca944b0a3413b489b929e207444d42c389da02ba015c2c30055288e4a3816b0ae520164028806944305b40b5826289ab135426d489b929e251c01d83b5113525a615b83b512d2) (q (ReplayFast.packedGroup 6 0x25ac29186c70ad506ce2ba81b28d871af437f46af8c620e6a34fc98d110a247c0c746978d0224a413444058f2a063c37884048d1b1c443348532894b199444084b0831b07441f785c9034617e425289ed11fe12c40c6861d942a0a820f0c72d03c1183614b845a8bef20843ca44c98892016c31442198e560c82089c4c9054e0744267890109da256c2f88243052a09dc14680af0b5a16ac08982188b9317e40d184b10c361994276853f86d626a41344529859615bc1b74153896204ec2ff853f02a60f8226fc6c307bb0a4413341a38bf2214c30b83dc82270dfc0d1811289bb1bdc23d82ec89670e641b78817136e18c200cc2cb00310186224806104cd0d0e38c834288a7254435f888a886316b43e441158892045448043438b921c020e1c1c304cd0d061e483e2851702b42fb40a18e62137200cc0190a760282142c6811252230a085c04705fd02864a780a107de00644a888ef01460fa4318856f04c60ed43ba81cf0e7e14944b5807b129e0fbc31787a502a211f422a84450282042c3a686290e761cc402d824f0736174c381410b8442087c22980370c1a1122050c01912a21dd405086b70ae1028600c895111de15bc317847d014202dc08585fb0276050645688251099042e4a88775013e0ddc27740a18032253c0a8862f0142174c40985e7021625443ba84f109dd042e144867a8143042c050847d003225443ba856f11de18742188529129e0ed41d08283050a0d0c1a0805b0282111c459868d0c510a264a888ef0eea15c427788250d8a1b1c48189090f4a04c44428370828325443ba84f109dd042e23e801912a21dd404f837709dd03e612b8996814300644a888ef0ade18bc45680a1016e03e400c89510eea11f404f837709dd03e62fd8825140d028623e801912a21dd42b788ef0c3a10c4294894f00120ed41d280a105060a141a18341002601ec02d847d0a520a0c14484df0516050400c8951073a174c39b88ad05a2253c0a8862f0d2e03e408584b30d3e18a4107821f0e6204f44b1469792a223bc4a781510d2e19ec18086290d3a1a3234fc9510eea13c4277468d8442087c3ce443187960f2440b847d003225443ba856f11de18741da862f0d1a13fc34f82970d122094218469f88fa00644a8877506ee13ba346c81700322544477847d0a52253c0a887750c5e22b4346895111de1dd404f83770e411a36346829705e21a2434b867b06021a7422f82e7104a0fec01b8431109a01ec224824d0e751a76231846108f610ac48080f30542212a34bc9510eea13c4277468d88fa00644a8877506ee13ba218c94f02a21e944b5867b060210ae218842b12b518764a881d3039e148c04f83768c1b24ac2fbc0a5083907060e081bf12b516fe31883a08a7725443ba87de8a5302b4052851289df210c4a8400989de09740044513929e054421044dd8e32170438144c78c620ed41d244c3915a23fc33488e088ef1adc490442d902e0dea213c5d50d5d09fe13f895c87ab0d941ea43fb82ee1a321edc153034d0b66388870685ab0b5416c80e885c31a7419042d788ba117a14ec3e513790a660ea84dc84a720346ae423583ae01d20c6c66511022142098c8910fed02561e5839c80330fec1658507026218bc23e80190e5a16ac04a894f07ca22b411a833f126a117c0c6881714ba0ed42b7896905a20b5c170839d06da144c1d880bb03aa17fc3618051008e189c13381110102094c139813b07ca1f3c46b884503de1ec407087191011094e20884ed0aba124c0f785bb01c1063604a894f07ca0fec28382cb046a0cfc45680190b561cb4098862f0ade25a4168836d03aa05342ff813b031a13ac2ae84770f6e124c14b87b1081a1f4c34f418d831a1a5c29a4235812a253c1f28507026213ac153409580320fec1658507026218bc23e856f012a22b411a833b067e24d41b6845f03aa207416b81bb08b629741418287053a0a6420b85ff0aba04ec1294235915a25a41da891709b616ac396862f07320e7c40b80bb015e0acc11a836502ca074440e83530f4a216c2fb42538926213211ac5ab0d2a245c33c82050bf219944258493099106ee48b84db0b561cb4057837d052e163c0dd81e18b561a5448b86790a5102ae05280ab053d01860408060803307441fd8507059604c42b7809500321cc40f083fb059615bc04a80190e5e1cac398847d0a0e22b41e381d1026218bc11a833d06760cfc49a836d0bf6117c0a5813b103a1184129860d109a09ec40787cd09260dec26185ad09d2266a11ac44307f625a456a81610b0602d416585070ade02541688b4506262e8c3ad8ba90832002c2c68bd313d602fc09881d1195222b42878d390a0232fc6748d9d0c5e066c1a98d4b103a21343348953066a20fc2d183ff0b6620d42e28c6f18f632444c88ccb19c221bc3ec8d551ace160419c8349098e358c6a88d3f103633746638cb30696316c63141e1929e066c49a8426812b141c05183f314a100665d4841907f625a456a81610b0602d4005858d0ade0ed4283850f17a6074469c82cb0a0232fc67481310c5e11f441c82d119522d141898ba30eb627ac05f88ad03c20cf419d893506da17ec22f827102760b8462d87670b460ffc2d988350d22253c47284eb11ae211405281ef03e607a442682830eba18a4413828704ba163c38180190e32) (ReplayFast.packedGroup 6 0x13e440985d3076a20dc03d89d107de00643a0862d078e034423e88ad0375034603b80d508d211840c689010d2a1cac39780d10cd21cec1508243099e137206ac3cb0a0e0ed441b83c705d20c3417b823706be09d40a2836b0d2a1cc43a58217037e138c24140d188d2248c0c7871b07ed01a600c85070ade034413785a70256048c23e85cf03a201a450b80d5102603e4456877708061f343e8862d103a12941b5812102ea141c2b7836d054e13a441c847d078e112c174830d06161bdc08985f10c62098c263823500ee0bdc106835f037e06a2090c45f0b0a04ec49187a3031e21ec32186f9123e22dc489899881f30db413182a7052a0b0a06ac50701a207440958123003211f40348a1719523674221862d168a1da405a800b0eee0bd45ca8ba10b16169c13788ad18b615bc1da8501197e143c69c8ce912d21f7c3ce8ad507f6058440e845f062612945ce8bb7083e167406a85cf0eee1cb435e81e113e6232206acba9083220e42fd895317a604ec09a859b12461d9c43f88830b46291c0f183ff1a9616cc41a822e80d3173c13783b50e8215bc23e894f058e098c0a680690eee04ac09188ef0d8e0a6c27687e70bc203e2034c47d0a0e09bc4a782c707f6117c230856f04c617fc0a683b50e820f1c14e80d5071e13ac00487e309be0c040f4873909ba18a41e480690ea103e6224874c81ab04ac09486bd115d0346456819b01a21dc42e984f901aa248439286c51122207c3ca86f1142d035606885d303a21dc40cd84f908fa141c40e80d504e205d42c2889108be04ec3ca8923117e099206ac501197e141c06885d303a232a40cd8c6f0a1e316c23e88ad10261dc440e81bb175200643168b450ed202d400584190b1a2f4c1e885af07fe16cc2528d9d09f2110c2b783b51a720db429e883706a617246a58ad50c2e0584523831317461d6c4f5876718f632444c88ccb19c20d3c2e280d5031e1cd420240d582c20c4c62d87190e222b045ca895309160cd427b8c6312aa0d2c5008cb30a1a331c66e835b06ae25ba068c19b01f211f428381d112d222b400c862d076a2074252812102a623bc23b890b1242122430b86c501a205d42c2845f027604d4491873310f621f406a8815101e247c13f4153833611f428388ad103a129407c80190c5a2d143b480b5001625a456a816106262e8c2c581d119d2110c62d83b50a0232fc2878d391b3a32a40f781210336207407c847d0a0e07444b488ad0ade006439684db0b56245c0f087df102e2054407879d02ea1c0c38d870d07ee182c0a988b5112e0c843ca841104ca0a5c0e241ef97521d6c20c88390b3a2f4c4f587670b460ffc2d9883503de05d42c2845f027604d4491887f1106291c0f18d4b045d07be2838839115a0ed43a083c70ade0db43ce8399054e09dc1e483cb09da0a3426e84490486095c0f740d58cf219f440485570aca1be4320853481a30ed43a0856f0a0e0db43ce8529073212cc13b82f10b5a0a3432480d1089203543d881fc845f1714117827f8a62202401e827306be1922117c16106261c643888ac1172a254c245833509ee318c4aa86d709ea26444eb884283c711f4283817508be052c1da8741078e13ac43087af0012218c18084df0822137437b87390faa0d020e2c567051d04860cd881d01f200643168b450ed202d4005896915aa05841898ba30b1611f428381d119d222b462d83b50a0232fc2878d3901761744294839d195209c40ba88170b1e06ec3a38ba90eb6130c2c2859d12a631bc5e9813b0b3616bc399876707fe1a1434840f988fa141c0e88969115a006431683c70ade0ed419f877507360d4c1cc82a70982205c1e483cb09da133c40e84dd000e048412180f9103a02ec4f8872d0b560acc4fb83590d2a1c0c311822f03461c6c4d081e30c6e22d445b885b04fd03e6480825703de09c40ba814b0b0a0d9422f80f9027616b449180af10b622940d78163038a14d20f7c50707320d4c1da839b0c5a18c425982770b420bc40d1864901a200f4063873b04da1a8c29a419b88fa0ed400c87410ade253c16389d10fee0b842e98813033623bc40686bf1065066e1708019129e1fdc2b782c713a211f428383b50e820a7429e827102ea17fc471845f071e00243f1819b09be07bc1c886de901b253c1c784eb052e0a44224875d14a618a236fc73910611b661488309060d14f6283856f058e27441b6819a85c300644a7856f058e274423e8507115a0ed43a0862d12d21e7413881750bfe117c09d82e111de209439985d110410b8600c862d12d2253c2b782c713a21e742ff813b08fa141c0ba845f029a09c43fb88ad076a1d041e3829d101a0b84422894e85c320844138899092e2254378838f06ea13ac00487e3052e137c4c681e904e61ce4492874904d222143968915115e1c0c36c86df0dc61c6c386853d05c21042442c3010c52137437b80690681210e6658cb319c225c2410c94f0bfe04ec0a6817504e2248c426874704ca0dd44c685570aca14d40d286a3035e1cc4322480d929e15bc00c82c713a21e742ff813b04e217442c784970e8e211442647f78ade0b1c4e88507063d1f7e00b833b096613b415347b1893e18a23cec5070c6214a2102c69504091e6e148841c811f023c314443b92a2074c0e785230dfe05dc398843a8e43253c4a8890706ee))) (q (ReplayFast.packedGroup 6 0x18a227fca3719bd13c64a88a43095513b62788919129d137e31782e489bb2534097815906d61dd42a244d582b6056452344c98e2a03d218ac31516da02d43b48b47168a268c5b74439929e220c21c42dd807a0b72126c24d1299023e00a808e81f30adc07c44c78ee2238a261c7ab128d130605d8a2885a30ae4168432386462542259c46713b1030624380c081ef1dd407b4489890e22ea0ecc3ed03b21d8a241c9510a5627d428c447b91ce2542034c81700d10b36166864c858f0fac163414f8eee053a17ac77705e911de447895088c7007c00d818c88c30094010818c889f00ec2b9420f8e621cb4107444b807a038a01fc305007e0bea03ec8f901e601f419844418aee251a21dc35b19ba337c2808cab0a1910c640f888e82eb05d44a8441f91ee23ec4ae4417890e2282203c85b0f81101646e871c87f71a54134407580ea2542045c1af005a022a181c94b060625ec18241a3915a068a1f1c94f084a267421041b59a720f8a0b4c21f036a05a21fcc62f126d0f8e69f83e287d305bc4a343e3929e352c22188b885df074418042e385de253a15dc30905d60b8c16782bb08de07bc183402d835e00b40d343db8e06279437f41ef83de227a1e3c99f03510cae1958950877322b401d894686ef18c43a1826286a720944c3434192a21e0c195c45313f61cfa0e2c8ef03890c963f283b910a90c1e4a7857905df0a4447242e19432338a03fc07f08350b4e3e3860d0f890b264a784eb0f790b0e4a58a5706120ba2152c2d30abe0b142808caa853b337c40d41c9839206a214ac25b0e990a3647c8498846f087c1108237064a0cac1334289929623e4140c26706be0a44479427f88ce006c00e89648437054412d821a84f71e0c3c04113929205bc23e811284ef172c05d870e849b0c844ac422f848e1124030813903f5083645880f4840b252c24382ab05f626d417e41ef93fa22720f4c76f1122125c52c41e3973a1d6c5db866c83c315ec36941c592a21dec28c41c39a72192a0dfc8ad113906ee4a381b9006a2822047c1cf0892023a0cdcba909a906365b68b6f12921a1c0e141758d7e149a0a9c951121624ba089c1b9008e06aa083cb95175210644e040f58ffa201a079c01b003a007c19840db852e106a05ec17308ce117a004c2cb001102863b8864e80e30bfc05382fa80d30a5c17d405b8e620f6a00cc813040900460268262801301c4050806912a223bc00883ef017a1d9429d894f07ce0fa42b782630c620ed428c81d30a4a195c0a88301001200643a6844f041e0884111805b06be0ba4220847b07920e9205ec0690eea2542008c01101ea01a429d894f00120ed4038801908fa08741108223043e11241af82910a2602f4174864908f6036c1a0401180d22544412806912a223bc07980710b8214ec4a780110a4a02843a640f5876a00643a040f380d21dd44a84075878a1462008c47d02ea0044026843a80e301d422a8070810f091c519407588fa01a44a887750a76253c0a8808700d214ec4a7807505222544477877508a60ed400c8741089218b4089847d0ade05d403884ff00120544203830101e6111c03840f385ca0a04527803d01e610bc1508061049e22b42984087884613c4277407588fa01a44a8877506ee13ba038c18d1026054c034895111de1dd4229853b129e054400c847d076a15bc00481bf07de0fa41f388790a4a25ac0e782630c620c04089874100e20ed43a0807b129e00240a8847d079a0f241c1807500ee16b408383b50e82044c49581bb05d20a941af8087085e07ec10080f50905041e20e829705220eec22482670e9a09d4398851480e3066c02d8629041e0884111821f08921cc41af829105d20c1c20e846308f601440388106837f01a44a888ef0eea14ec4a7856f076a06340a9847d02ea179c409806912a223bc3ba84530a76253c0a8801908fa15c427786c50d8e13c41bb874102621edc3f38297051211243cc84310c51041e08383e28377118c23d8923120203cc150419b8592131a0c6c06912a223bc3ba84530a76253c0a88019076a15bc004818d07de0fa41f3896b0336073c318826306020eac02d86290442088c10f847b06be0ba20c6c3b500d22544477877508a614ec4a780090ade054400c847d115a0b440ba81bf00d22544477877508a6054c00c83c903760f24456847d12a223bc3ba853b129e15bc0ba8009076a0544277882509e20ddc18087b70fce0a4c0c6807b016e1d84264839a837f0e7405b84ef104a13c4481890906ee0c043db8293031a17ec13d813b09621d0434f41bb88fa254447787750a76253c2b781750012093c12687030e6225443ba84ef0e9a044c480419b859229520c6c3fb0bf6117c09d8463085612c20bac95103a6073c291829306ed054e034895111de1dd4229853b129e054400c847d017617442e985cf075615ac1da856f001221e428c896b073a0e6c0e983c5060200043a387a502ea0fa4131805b0c520884111821f08f60d7c177803702a6099a0bac9510ad614640e9894f12d6054423e88ad0e421edc34e82f105d1054e495879a829b22b440e84a4826b0ffc2d941219a96105c6a6411388c20c3417440f9876a0db441b40d59ac60fe2068c72d0d8501a603483e5129e0fc41f9879d0ee215bc1b6845d0c6208d42d684030f9a141c26383cb0792) (q (ReplayFast.packedGroup 6 0xb861d980b51a7232ac5d4816109ca13dc3ad8bb1066a27ac46f8c63147231dc66589d70b7232cc41a82e110de1f64360881b09fe26e420c89548cfb34e42908ce3118221bc3ec881b0d8101765d88a3a80af017402b416182c225dc5ad8a3c8c6f13944e5874f16890fa62c483e8881313cc2b9858b0eb61022199c3b30665180e64989908bcf324c4c945b1992616c22edcc911325167e41f859e8b4b20fc63e459d8ece167a2cdc76718f90cd65e48334862b0c545d04583862a2e8a005c315001502d605a8ba08ae702d45d144f3816a002a245c48b09e513de24584f689cb122c5cf4109821213922b7c1090b0505860b084e4805b00b44a44123824615ca292c525129515b6376878c8a7f1a9c4a8408f8036023a268c2b70e7d10c6218895082a7054c4a8444f879a179a216c8250c6d1056028873101fa188207dc7310b5a03ec31341f78b4a1af42b641cd839a07da1e9cc5b05b10df62ba81aa86ab2d6c18a82ad06aa2f4c02489eb07a6113c1be43e98b160fa2204c9eb00910fa6369804887a72e8c3ad43d1975210642c643b382c2160a1becba3173e25b216ccbd307a20f4c005835506fa162c5d08b950e5a0ecc560810905b2234a1e9cb5b06290f065d484190cf90df65d4800b083216321aac00b1746162a15fc2bf07390c4e39683b2855f00241f442ab849e2932083c4d1020d05ce09d88e081ab0aac24389490352267c29f40c1817a24844a640bd81aa0df405e85d3055d02f6362894b01aa0df405d83550b1e00042e981730a0e0b2c23386f505a20c4c01d856f017a0ed4060435581aa252c1aa42af87e60aba060c0c105cd0d564a3894d00122522194c8170cf10c4e1da82c107390abe28383f109761a1212fc25f07a60aba0cdc1d50f21041e194819a81ab252c4a485d3076a174421683c10b9e09942e08ac106fa242c05d82b70bee035400082cd04c607540fb40d5928e2d1425b8817119a180c3aa83b5056e12dc40b8689082a32fc20c896915aa2bac637850f18b604242c180b500160c4c5d1858b0eb616742d78ba90916249c2cd876718f632442d88ce91ade2534654850101ee147c4c88bd30b662e546658107066a338436a8a0110de284428688c108fe157c40d8d4107fa355c2ed84431ace15ec5ad840906aa035225bc3a1096e0e722fbc4b509760e6a216c5d1129a04b450b437d802600342e9837d017610b4167836e885b17444a68775121623bc2fb829a86fb17042838763128e0d4c3b1894d128e12dc05d82350b5a1dd43fa82cf096e02ec1da837d07421f44216437d8eea1fd41678507105e145c25b890b01760ed41d0881706fa1f1c3e689df0ad6247c36d45179152145a3b1c0bb00f6021a368c2cd04c51a7e09d80890da21e3a1e3c9490902054434f825b009e0f1a209c77308251d86317862c89ff32ac29084fe8ea335746af88890f6a15dc4a3874f837a2522108c211045212c23a5c7e1129d1d0e3c589508a0b265463785048e7f0ed441b469f9292013c240869e8e73253c14988e48e5f01ec043427d90f609f2390c80b1409117e160850708bd1c7e2e588188e3b091c23941a7878e069a0dacc6f1296143c2d741959a9617140da417d82fa065225ec13909791c3e38c82ac8deb0ed415b89428c93252c1e686488dbf040448846d78076119c1da82c109f51b4e0f189ea8d87058c29a46a783b60c6201fc03f04cd0a661f682988b3f167c6378c7a89af042426b464182a21902351c4fd0a06256a34fc94902a21e221aec7670b5e31ec1ff835c8d3b0544145469b8ee21fea348cb6313b91a1e2c78a4904c91a1615e854f876a1aba29dc77512d5054e40f8152876f103c1db853a87f311bc1fc454d929e15344fe854e8cfb2ed45e5466d892e06fa2bbc9290aed195e39586228c031664300452b8d7e14aa327c8ad114118de45688a0841f188431285ad041d022e31782ea80cb0ee42378636805b0544016875d14be0194045464d93161e9442a846f0881192e2378467114119264a5829311d9190632089488c871c7c40240198e5a16ac00c46418902069a31bc97d0c1518ae51a895083ef052c0fb4191968a06445a3444587de11144bf460d92960d7c240810b0a4916561af8291053d05762ca815c8ab313a4157c485055d146e09c851a85bf251c45685590a61098613082de8c1711bc1dc82e48387252c2878c9119d236741a581c28bff21544f18850838732fc0e145fb8cd21a6a2b5c9130e5e22dc4cc45498ad6254229fc487118d057631587d30a91056e0ad815702ba245c29f45e7902e16ac46743cf8e620f3a2f0c76f051d15be1f2856e8b9332fc2808cc719c23374437881b08fe1a3a2d1c29700fd113e4ea89d2838b07440e98825038a25320dacd55036906c62278946811b20743f8404b811a012a0d7c949035e25ec0d845858e5a0b6225ec1d103f50b6635582d88187014c05884bd018515fe2d588130e5a174c31145778d0215fc0c6457381121d3c19b4095856e025206ec39d102e0d62061c0dd018515ae412856a8117022c0a38266891b251c0b7848c8adf119c15c86a68ad723c424140bd858202f22b3c3f306d9155e233803b09f514f66a5885f1a9914ee2a285bb0112038a294c5ad0b56084a292c6f504cd146600482d1128d0c96044898512721374192451380c6) (ReplayFast.packedGroup 6 0x130635584c089132d6c15884d71395116e38587290dd61552204c7110bf50e9e41286b0850705bc141436180a2121c0d341b3943606ca1aec6ed0d5d021e4a38b450d02021a1adc50519650abe5b186bc84ab2ea427341a3866a10244f5835c80b7170402d83da82ef20740d1405b80a21cc424481d30d6e156c02d8605074e05dc0cac95107ca141c315406984aa269202dcc5b09122f4c30c83b316b62d8c35e86ab066a27ac637893d1296143c2ad894d0012251c0de8b47147a2ea44e58bb109c216a42ed86b700a211f4157805b11fe16644a78443081216744fc82b91b3a1bf435a86b3197e140466585b319c232a469c8cb3069e331c66e835b0fb2065440d8ce90ffe22443b8854108b60d8434d87b900d215322adc0510e621224359859702a225342cc87131296120432e81a9128e156c41e88ad0e7a0d94331874706d61a222cbc94f103a12245e9861907662d6c5b186bd0d56165c0de8ba90d6a1acc37d8b47147a272c5d886550b52253428084c719d2252c28783b316b62d8c35e86ab066a27ac20481b518de316c49e89f90bb616d44a784431a9635bc35b8d9d1a7220d42e281e11ace35543ec886f19c232fc66546fb8912253c0df81650e7a08ac367808c8b2f253c40e8947129e12243598713129a156c41e81bf115a19a447f873d06ca08ac2cb88568db732ac51c46d993ae179a244c71314990d9e1b381d10eb9094612884888d5b237c288428998c60a2224ac18502ce1252273c9cb09cd1a3e4e5842880bb2e7402e46198c322b5232ec1510902069a144c5a5051119565e984e08c3f143c517445b8306059c22d46158e5a286a130c2610ac1180e411840a8c030adc4a545c993ce25422e3c4490e9916e600d85c68b371dd447445459752106435645138c2a0dea288c50f147113d620c87e889cf2ec4270c419068d130e27384e112b511e601180210036093c388806087230e44674406f80de144a23bc7270319019e0dc804700cd118e510894888bf318c2cd445b8e261802210cc6509e90ede46a8a4c86870b041da8342868b253c20e89c708410d0e28386ae864f204c2e9872d0f850c5e00482cd128d0bf6240804f079a1b62170c9ad068906b64a3816f08ce06b2143cd5d110e357a141c46708bd047e287894a823b0c5c4a540fd83fe16c2077c11b0bed02f625184a90731026e07e82fa805317040144087947a2722014c6bf076a00a437d86fd0176074c36d82a900021e1c077846f010e1bf437d86db0f0e242c05e84791299021e4a7894d05c2091c01d808701ca1df4044874711de252c2a2896b056e01943e782e709f60a0c185835f050e09d425788f9023e18e404d811c85c322b44a342898c0607fe6378c7681df1bf437d86db0f0e0aa401485d31ade227445082cf045a08ac077894d03fe242c05e847883ff00ec05d894d048e0394243894b0dfa1bec36d8787076a253c0ff830905220bac14f845b11e60bf4056805111de18fc1f183b70c3e17dc3dd847a83ff253c5e986bf0d6e2e54560856f016a0f044f58c5b18de24f44a5850f007602ec6548a390b120f4405f859d13f2253428085b5076a091c3be84870dfa1bec36d878708322ea40e9844904ce06340a4813903fe124c1db896b0f9e0a2429484c515aa0ccc4ee8b9d17620d1c2d48cb3068612dc46a88170f8103be4a680ef05521bf437d86db0f0e0b844a7896b1142121c4a5889d04560c9c1488463083a10cc42a43278d7e02ec37e85d3076a1bec36d878705522274167822d129603bc170894f12d600a435b8449064e143c5e98b95158215bc05a83c113d6316c637893d08322ea45a28109173a2ec41a385a90bb616241e880bf0b3a27e428085b51ade0d0c6598ca888c705444a44343999a33a46cd85c8864f074c25b88d5102e1f042d6862912910b8605e847681df23bc4a640298ba633a45e986fb0dfa02ec35f86b7172a16241e88419175235bc001801b003a007c23180ef16b20c541e089eb017e170456086550ade2d8c4ee8b9d17620d1c2cf8c5b064e00dc1da8c6301d21694014810300a627e456a86db055213643c385111392252c63785a90e820b9c4aa85db0c5e11bc21f8d391402227417f8cb5045a205c65f8ccd198e16e4671883510de0bf45a282e085fb021c4a689851272089c1b541bb853e26ec17e40ef8b8200dc37e86fb0d7e02ec2e9894b0db61e1c00082a90d6e2e54560856f016a0f042c483d117a627ac05f81b5003e007432a804701de31bc231800319d210645d48d6f18b60c3c1da82b7127a03a43a082e713f234e4081862f08de10fc56a889d05fe0ccc1168cbf102e27745ce8bb1068e16a42ed8ccb0b7220d40dd8325010e2d1427b8955137232d46638ce310de0b820ddc947048e1cbc510898503750b861a188d111de366c17043438006130c42a817b03ce337446a881b1b361a3a095c12902561b1c1a146499296005c00a865d0c911d8e398870283eb21844c14109821225dc5ad84d683e307c40fa80e28e9f0adc4a5473f8aea29a413341a7834e2522376c2b71295015602a8a5e8dab141c3274597910217e41b585970d111b4e27184e90ded1af64ee86cb02c11a9e4e486cb09ed1a96243847d11410f9e1f382930d491a362d089be8d13253447f85448d0b204c53344ff8d1a251a19ac5730eb5))))) (q (q (q (ReplayFast.packedGroup 6 0x270c28185c104c2024c167894b059a058c09981db076a00ec1d088170792015441387470ee608b434687030076253c240815109d61cc40d981a705f2025412282f68127062c046804b129a016413085c10a06270c27e894f02a213ac47f894b059a12040b1813306a2076c1da803b056e0e841e48055104e1d1c3b98551052e1d5c1a2857900ee24ac04a82450c9901562e0831305ea253c02a812501250166025894d04c2062c4a7808d12960b340b18299081101562cc871311fe062c39e82650e0a198439883668097253c4a5808d062e062c01d82b70266012c1e385d306a20b340b181db02a213ac1da848107b61cc432e8059031602344a5803b0266012c2e983db0e5a1cc44a682f5129e05441da876d0ede224439e82710556015202cc9db03860fbc171805906e9070e4a7848113b6227423784fb05ce0164179841c82670234166818b02c6076c4a7815109d602dc05d811b0c620c1c51083510266099c1ed81b38e621852025c08d076a00ec4a7894b059a012c35b81f0812b253c0a884eb09021074215885508de0b9c1af842f0ded012e4a6808d12960ed401d82b703160b340b181db074602544e183a1129e06cc0ec80930e8e23fc1558a4d01ca1df4388837d002605ac1f682c9060e012c0e1437d8bc60dca17bc94f02a213ac20e87a90c9907660c5808d129600ec1da82710bc60dca049c1b3129e05440c584eb0902163c1ed83510e62197450d82f705f20b9c337841d08de024a0d9c94f03160fbc413882911ca163c17c83db0e62197204ac94d0316023401d82b7059a058c0ed894f02a213ac1da848111fe0eac1ce836f06fa02540b582c903b22394171813b05f20bc40d9825705ce19bc237846d0c5e10ac42543a392962534046803b129e0ed416683a703e10df61f583ed08110d861ff85b483930b8c1334163929e0fac39c40938c5e24ac2ff408d862e024c4a38693115a1c440f78163141e1cf411586cf0119024e0c5894b129e12044a388ad09fe1c441b084eb02a207241f7882710520dd417181d10b1e024c38141c9862e253447f89470d2622b43348711037e058c0e48a0e86c316144a341c98e7a1d1c42640938e62286c3ae809304ce011c0e44317862e141c0c54317929a0d844a58009128e0c5c165862d076a119c01d80a303160b9c1f9845d03b60db43188077074a0bdc1be4373859a0e8a1b0c94d0a32252a02dc7491112212a019c05b00650166409836106e6286c4b9821680af174c39686fe80ab253c275865d009a0e8c02c805700aa038a1d1c94f0af21ce4131402d8c8200b402681da86e7174c159413186e604c21a8c0470cba1cc41ed426185ea0984263433595820422143c3bf021a263a129c00b07a1057e129828705b6057a158cd5d1abe19fc21a8a0a83071a04494818284fb18bc441864c83ff07fc2f34127824a049c50642618d66292a033c35f00ce099a112c72d0d0d070e29c8a0883472efc1128bbc823b0094011811c8317254435b85488307246c0c6403383a200ca0afcd5d1abe094c39188870c6903d638a88ab01e900ce0af835100662f4c4a68541129603dc6ce8501197e31bc287844308062b546748c5b158215bc0c1818b07da0fcc69c8d4b089a35bc35e81a31951062e0c1835100662f4c4a6854112960adc07b850107a631bc28785af059a06f440e840315aa0ed447f8c5b158215bc2648409089a0fc405186bd1ade182c33783350c2e0c244f584c5127a070c631825516b613620afc9470e2219a4456818f02bd060e1a88033129a15044a580f70a0231bc2018ad50a3235bc0e68bd31b3a32fc166850f088633a462d8ac10ade13246a5844d0d7a32a469c81a2806715041a8894b056e15ac1da894d0b22245c0198183031606142b2845b04f900ce1a8894d0a82252c15b8bd30e5a1aac28480f71b3a140465f82cd0a1e31bc0de844308062b541da8ce918b62b042b784f3082600cc1f683f31a72352c2268d6f0d7a15cc130856f0ae6245c2d585090a0232fc279833f1952056c2b682b10dd2272c5ad8671148e1362130c39f09821c445a3826119522732019c9170b561cb42c886ab103a0ed447f836d08120e8c00083f10146205c1ea860b06b2059430b88a3006621ac3744413839a252c4a685191ade0d442a082b717a6142407b8d9d0a0232fc166850f18de06f4221840315aa33a462d8ac10ade13cc02884c9147e352c22684c10d7a32a438885731a722d1c244427d84fa0f543aa841301ba0c8438a84c08a8315044a7835112960b342a9894f06a2252c15b82cd076a03bc39c82990811154e14c84c88a83251c3888669115a063c0af44c9876a0db42a0862a88130ed41b6835c880725a44a541f18bc607c42e4435186a2062c0c2840904fa25342e987710ad60f6c395861308061f343e883210eb2132213ec8b5114e09f2204c351030a059c4a58409128e174c028894f0cba1cc41ed435182be25342a985d307b61cac309856b103a204c3b882f50ba623fc1bd84f90f9a1f441b585f90eb2199c1a888570f3204c22a9c94f0ba601444a5848102a2069c39883da86fb0df428c415f82be1a4a204c8ad0811115e2308a0a84c32d6c51e415f82be098416e444d958215bc5ad8b6286fb05bc22b844d0aae0df22a6c18502ce154a2a0c3eb07da0d72273c1110afd) (q (ReplayFast.packedGroup 6 0x7c666381f110de257c1b38123067203dc1a483e70ced0bd62b782f512910abe4a483b3055d0d266b4834881fb359c07e44599ace0d22226cd411aa110d669f8568885f31942d244299ade255a091cd6f024504a66b78128884f35bc2be41e193f20782209c5b103c10ffe1ff81e0881327e42d944078b6216d2201c50519690ff64eb8cb487cb093c3804351881a0d421aec3b506b906fe1f281be87ef1a9c4a4408d80460232025c09516b6136431b894908521b2c025437d86fa25321d4c6f707610e7615b83a90739025604a8948835b06b413343e782f620b211dc9510476149a1edc9e9023e08fc2854169828a05a21eac9511216207c477877508f508ee4fd8522846308ec118841087a720a444e43bb943207c20b4c13902d10d461dd835108210c5e5ca8ba908320c5c4aa41bb808e0c3c0dd43d18036007430642b592960a4c15a829e8757252c2ca826685030a044a543a7972a2d140258419068d0e8e38c8800873b0f241ce437d88b209a21b8cd3903e908b66a0822c86cf07fc2ec8357888635321aac127065d0d46276868a8557257c6b782aa8697012c1a342db85b609a217ac2f502110d266b7857a868b2164203433391ba03b2196c8270b0d0c5e4e484770d4d0bf669c8676837f0fbc0df42f9929e054427583750fce25ca17bc89111250986286826085eb1b2c34842bf81ee0cba15dccc7023e20ea04ac1610d960252155c1231ace0ce42bd80f683eb34fc0fa426199ba0d5a12ac5631ac909161fe85cc845b0ff46ab41ff8fb217320fac7d91aad07c66668ce283c3332c2db41db9996338a0ecc4f30b19070e2c4858c831713cc2c5400b8016162a099c5890b1504a66cd85de824f366c1a441239b3a177a07ecd9d0b0103de6ce834881eb13b40fa40dd8252048a064c25d0ab1024e3208948811f0adc17e408d801a023a034c3e7129d012e025848a80ab1ab44a5404b82121392019c2b7102e0e82016c02d129a0984016894d0b32012c47f8713103a0ed44a5856b0b8200cc45588a700ca1c041ed862f0e560c8419688030eb216f41fb806900a900ce18b818b011a012c4a680f7129600b44b48d3919d2140428783d318b62f4c56a83b3037a2d6c5b189dd0ae60c4c3ad89eb0b3a31bc49e89f9195228e42da88351b3a20742218cbf1a720ecc5b189dd1ade332c670886f0fb2173436081e11036359c66e8d55198e32cc2d48255147a2d1c33480330c9d01563648592806714f4258402d809601544a5894d11fe0ed42b5802d1156229c032862f00661fd41ed872b06422582019c317009601544a5894d07a6316c0c5808d17a62b042b7802d115a2d1c084857300661d6c4f5859d076a019431782cf007611bc173850f01ee140447f81bd1ade024c05d83db16b61cc426b825518c616944fc8c6f037a2f4c0848b5b09ae09542b785730eb627ac62d8c630b4a34e44b48ad519d2143c6ce844318ee275c0ff85b5106a037462d81bd17a604245ad84d704aa318c2b785730eb627ac2d2850f18ee275c0ff8ba90076367440e84810236197465482f319661ebc666867d110626e432684cd01922ba206ecd4b0b8a07846b38d550fb221bc49f8ce0812731bc18b808d005a22b44a5804b129a03dc69c8cbf19d20f4c62d8bd3158215bc5a381090ae600cc3ad89eb0b3a00ec1da850f0a020b3422181bd1ade24f44fc85b3106a2d6c560856f021215cc3ad89eb127a34e46ce84d704aa318c63b89d703fe332c670886f0fb217340f08d671aaa07c46a5402d929a0bd418b804b00aa2074016876d0ede224439e89e10cc224b442e84b0805b252c18b804b129a143c1e98c5b011a2f4c560856f037a2d6c5b189dd0ae600cc3ad89eb0b3a31bc49e89f901ee367428084431ade33a40498d39195228e42da883501ba0c5c0c5808d0096252c05d80b7103a00cc01d83b5005903766a585c503c2359c6aa87d910de338465f8cca805b120445083db10be1cc42ff862f058e0aec510802c8127012c4a5894d062e32fc1e98c5b011a2f4c560856f037a2d6c5b189dd0ae600cc3ad89eb0b3a35bc28080f71b3a32a41ff8d3919d2143c1668443127a28e42da88351996338443787d90b9a07846b38d551a9600ec1da81f08067012c02a894b129a0b3c355859113ee024c01940958666277202ac317012a252c4a689db062e0234025803b076a03d447f8055103a22dc2e980a10ff222741ed80650e5618bc1b8832107ee16f403485930c9a1b241554095811a252c0258317129a03dc6ce850111fe2f4c560856f103a06f46b78ce9130e2d6c1568b4706aa135c2b989cb12da27ac04a80b3131202ec56a889d07b611bc1dc80650e5a31bc0da8c5b0c5e2ea412a893d056e143c63185a913f20b9c0ff8d390f0a0c442da8835195232cc666867d140213345758ae909aa18fc2a54095862e02345e98ac10ade012c40e8987055a15cc0de8b4716b6135c4e5896d13d60d54674894b059a253407b8d9d0a02110c6b78c5b076a00ec15b859d0066095463185a501fa0d2c0ff85b5197e332c670886f08fe34e43ec85cd03c2359c6aa81f11a9500ce1da804b0b22062c01989c30742049c40b83d50eaa0d62019c72d0066037415f87550b1d024e213889080b3287c4a04055903a229c45a88a2809702340c5894d11fe012c389805909fa) (ReplayFast.packedGroup 6 0xb9c172809d12960c3c317884f071203942b183b500760b9c11d84cf09a6128c24f84fb061e112412381d101922522072c35f125605a44a440c9861a0c2c2f880c900de06dc37b409d929625344778243104a00ec1da82e50c5e213c42682e709f6158c1238775047612a425184d3099e02744a688ef0ede1db41e280e50ffe172c22885ef0e010396187803b048e1df41af892b02d2252204ec173074a0f2c40b86f70d3603a4072809d0af509564a7892b0cf60f7421242259296143c6378c5b172a0ecc05a83c113d624f451c84191752058411983470d0620ec2a0886f12be15bc2038835147a096433b84c11ac6089412a42599296143c6378c5b08320d1c341883b172a151450085011459025e48780970b35094665f85010f41081e3ed84c68183090c4a383530ede1db41e2842d115a209412783e50ada03043d982590816197c103818f0a660b7412883d90ac10986140801b003e1262116c1ff045a10d422c8d63084e10a419742439292090c4a689470012252a121c9490a0e090c168894a8487090c1f883f309760d0a121c94d032a251c4a58009129108ee0e8830f0612018203bc077128d0896158831a839f13ac1648425052e0a4c208863109ae0eda0e2c4f91026169c1fd41ad864e26ac34a41a180a208920cfcb450ed208cc5ad869083330f144a840eb848603aa0cbc94d19521404130419580d22522030c449048e12f4030417380760ed43f686f304ed05be0e986bf11f1054e076863301c501a601a81d112a21e0c0e981530476253c276815112960b3403481ce80ef091c0b780770272065a03bc6d7035900d6016824712960b3401a894f02e206543c18173003600840118061092601dc4a5894f02a205c4166826300d220944b54173806a253c36b8173129606641bc827e8333252c00e82cb0c1905ce1338139038901de05b807706da2094229896b0119044e0348262806b252c01a802d048e16644a5803b08ce091c36b816f0aea068409c811304cd00d6249824702de0b5c218894d037200d43b080090332067c23481728863071409c86d704cd0b5e249847d059a0b2c016824702de1b9c09b85a508ce10c428382d68b4b02dc03b836d07aa2532218c43112a1166600d8021004601820e2c03b0dae1554123846702de06842ba86e703a207144a8457d92a220942be459391de243c2c9451d915a14721aac2f506aa35322cbc94d11de231215ec3b504c60af401884fa8b2b1e0c4a844318f0610c20d1c1a3068d164e35f869888af2b5422b41b1903a261c0f7846f0361164613485910e920b9c42a846b0962124c48e45918a960c444a5458f8e9e21d2041c46f0105163624981768b170cfc3b8839e8b131f34407837a8b0f0ed44ff88ca8b0b047c41d44a58bf2129430e84b08b0724e424989850ab9160627588f88afb254448781748a5714ac4a8405d88322ea45ca83b3016a0f0402e452b921e14aa2bdc46f06a60ee450e89468aef11bc041c8ad0772020a2b7cc5b0a1e0b642d7456d849e1c1a02ec16100b90bd650185d902520bd4197451d928e091c23783b90881135e127804082fb04241198647172a05f426b40e581ca1df428e456981661b7a080c0810202039a0bec02d16b1020e4a382e706be04e4041817d0401158e01689488ab327142ac455b98de01522acc50f0db1022e045884c8aaf26bc65f8cc68aab00b44a4450b826a142a2a9c917003115464e2850f107500662e980188a9309d41af866f05ce18bc23782268a0b1fbc0f744f39026170c34d42f5824e0bd41a444e590561ae216dc63505b5104e41a84f287771b6420983bb09c90f760a483dc85771dc427c41db8a0a253a022c103006e0c3c02240fd99520a240ed83ff01f9076e65482890d0632a415d81da816328f4266403f816200fa2a0c5011461115e26c8456810f2b545a28a3d010e115a1a5c34b0d05115e56a89c908ae0fda17acd390ced002e00582f50b05133634784e0877719441dd8501099914264378508867333a4437847f067114e6674893d14721944437847f12ea0f9e1228123065e34e41f34339848a048c19c80f708b234e40fa45279a96131a291c94d0f9e1d120eccba90832076227fcd3906c213fa285c65109c9142623f84768a0b352c15544f38ca2331c437882d09e513fe41a84fe89cb20d4437844c89ab34e422181ff12be048c22c80f7065d131e69c844309c910861168d3908860d9c21042bf8db2078426a88351956171428082be86ab34e422181ff03ea0d52210c459086a131a1adc42106b50f9e0fa83e6880f140420344ff8ca221bc155444d92be07fc1aac12908b20d52155cd3908860aaa14ec29d089a157c0bd44f392be139633b8d63098317641a484c089ab1b6441d8413077603f2266ccab107510be2808c5b051231bc3288683069e20ec21744c980a2182201cc449046e00e2263c4271ac610a419744c18852109c197444d889a0d242138339085234e412a448b8aee147c18482d289131f543e44413997e104a155c5c5055510be66385c5135e0aaa17ec42f14721944437847f138a20ec663882d1406176409182fd067103f641a886f01f911de50185d902460cbc17ec0f705fa0d2222dc14f098e04940968720857f1944091886f08b60cba07ec95f03fe03f422c82be88b7257c1f3c45901ed))) (q (ReplayFast.packedGroup 6 0x25540b286d9080e26e441a84030a8221bc4af836700e60214110835f013a09a40d2864480e7025c35b81d3010e090c67481fd1952128c2908a37053901ae01c8053012e252c15b88d511a21adc46d81d3010e0ed4035830b061e0c34184844903fa253424f84a709a6133c05e881707960bc433c895b000e01cc45388ab00ca020c317810d01c216ec190856b11ca2522039c03903a6090c4a6813b016e02e44a586bf0d8a00a436388d911a2213442987330c5e163c44e813700e61efc0b286c3042e084c0d280fa80d7236446882e707f20baa029c94b056e236446886b703a6021c1da8053027601ac04b82430076251c1a983b9007a252c15b83b5096e205c4b4802911b223440a0885301ba14d411e822b04521be423883c50c720594310406b81da010c3b5806b06be020c0454053812e1adc0e98087076a07e425c84a9073d010e04b84a909460e7a01cc555007223bc4a640399292010c4a380970182090c41288e9129625a41db871915822b545a28039195201ec040894d121e34e41da8bd319d2014c05c8b5b1242253c6a68307031a0892029c0970486209447483b70e322b041a982cf1296243c69c8bd319d217dc490894f1a9a0b8c0c68b5b0449010e4a58053008600e403d894901bf07341b9405381821e02021c09701821d3c1da80ef0f02253a01cc74f00a6251c1248043007203040e88087076a037c04b80c1076a03bc3c0894e81bf037c251850303fa08dc33740df812e251c4a481cd06ba1e040b1894a80a7030404b8243076a0d4c167805301de1e044a740538486025c4a58353059e20944568417008600e44a680c111d2074404383b500a604ec39d86e703f212e4111821d09a602f41cf83cb079227cc4ad89210e62253c4a4837505f2011c0a880df0351014e04b8243076e0d4c167894b104a22b420b842d03a213b4429874110b20954011847901ca128c1cd4043807225340608243104a23a40e884ed010e0ed425d84a903f207f409d82211242010c0e8808703fa08840fc83b50e9e146c4a54043928e22b41a9841710a6252c167874104a900e641281d1010e0ed4317803911fa12a419e81f902760504426894708de0ee40cd874f05ce18c415e80ed00a6018201cc62f129a03041218097104a23a40e884ed010e0ed401c84a70946134c07480c1104a23a4276803903a2021c2398825010e00ec31784a311d2129c3a789490c9a010c04b81cd06ba027c259843f10b20e3a074c947115a0d4c21681410f4a1cec113841712960b3c42c8221043a09541cf80bd129e000c05d83cb079210ac1b58437039d010e01d84a3012e23a404383b509f60e6c021801b01c9010e17384fb04ce010c38b85f50bde1142072c1d113e61cc42e38948807318bc0e88825010e025c1da81f903fa04ec0a0884d128e11bc1dc824903361d3c27d80390a06132c051854e81831dd44a64087810e1dd44a64087810e091c4a34087849e293446886c70d8a091c060894d0276025c5e98243129625a4527824f149a1afc5ca8ad5076602d41e089eb18de10645d48247168a0584119834711be076402481b500521c0c5ad89490e6223640e983b7056e143c67488ad0cca105c62d8cbf0d06140420486d90ca221bc23f8087012e2f4c4a58969149e093c52686bf172a2b541d980b5078227ac63784191752091c5a2816104660d1c46f850f03b201240da8501197e102462d86830db21944674886f08fe19941db82b7076a036425b88170cf234e404b8243149a293c5ca86bf17522b545a28161046600a43818b5b147a252439881d317a633a4654859704d2123c34b854d0c4a09642d681f514be149c4a740879582021c4aa8a010806331c4168d3903ea0d9c072809719d2090c25181e519521d742868d4b053903960fd821f0442282c1af809d131e060c152822c81bb293446886c70d8a03061218141115a0d4c11588770a6102762d087d305a5025e121809d01ca197c04b824706a603040958890812f090c412894d0eea23bc072809d0cbe03a444885d50d8e1bfc39888ad082e1c0404b856302760744373894901ba253447780e90ede1db448640dd929e297c3ae81510b5a0cdc06e83b50d3e129c20282f881d3090c1a980e5929a23bc07280e904f6253a074c94b01d212044a440e9929a1dd4477882501ca23a42b18947048e027409d81d10dce13b401d80e9059e252c0b9862f036e253c1da82eb06be08ec0a4871d0952129c211807b0ce6118c0a141b7929a23bc072827a82e7253447780e504f603a44a38247129a1dd4477882501ca23a44a58173044e21543f58563013a04ec0e886e709da2534477877503da1bcc20781f90482129c134800304a905ce074894d0eea23bc2b18947048e027409d81d10dce252c16783b50fd61bcc04140e98486209404e813b113a14744a440e5813a0824121813b104a1b1c44889490a3a227204ec94d013a1dd42c9409d876a090c4a6882511de1dd40e880e50e9e0272072c947115a05041a9842d09ca12c4317894b059e1dbc20b829b0e820f1442c894f12920f3c2e3815100460a4407a409d9296252404e846f129a209425880e5076a23bc426862f0cde11b401d8563048e0744187823b06be0c24224849f0946133c040806f01920e2407640e58d9a05a44a4409d929a209447783b50076) (q (ReplayFast.packedGroup 6 0x2f4c4a48ad5197e32a44a6850118de252c07b83b30aaa2e5405a850f0ade316c14c81bd1a96058c51c893d13d6078c5ad869081ef2b541d98555172a02d465f8ca9129a1404637894b0ade04d42878c5b168a05840f189eb127a28e4328886f02fe03dc128883b0d062b545a28161128e2e544a5815b122e16ac0ed8481091613345ad8a3c81ef21bc0bf8443048a048c19780f706e21162044c631072202ec1c681d50166253c6a6805f017215e44a5850f011225342808cbf17a632a41c5838118b615545ca8d3918de15bc09a883503fa092c637850f00a20ec41878167168a0a644a4416795aa0ecc5ca80b5129a140465f8ca902c2078c4f5893d14721944437895f0bb2048c19780f708b2196c4f4818502ce1b9c09d8137128e22b429a41fd95aa0ecc05a8d4d129e1cb44a68501197e2f4c65481fd168a0a644a441fd82c2078c4f58419059224f451c865110de257c2ec8123065e03dc22c83491abe0ac433f867711120944248883b15820d2a0fcc95f03e71714091845903e303dc19741d583da0cec0ea863083db15f40bac33f0e8502264a68089128e00244a44089929a1de40f680890ace0b344a4408987de02240ba41ed85a22522093cb5b129200b45ca831481ef049c01c80f682df05bc4a841e7921e25420edc03903b503f601c80fc839f00e428441cb80720bf2091c0390245072601c842e836f00e419c41a980720f9a0cfc0390a71066e01c81f082e700e41554163807213fa0acc03909a905561a8895082870d4c4a8414180721722097c5c712a100a60148950825720944a840fb807214fa077c42d12a103a601c84f081cb0c944a840dd8eea254206bc0390645034e4c28950818f0aa44a840c18e6e254205ec0390631027601c82a6812f00e4255409580721572045c039097d02264878950810f24244a840858d8e2542041c82512a101ce362895080d72d6c058406180121232029ccbf02f607842094043810201bc07640398072236446888db076a252c15b8053129a010c00180370e820c3c31782e7127211bc113836a8087025c12183b50072252c15b805300f6253404088d511b21adc46d81d300860564097806100d6251c45684170cf20274192836b102e0d7c3178411017a12dc3cb82970172163a035c0391296014c0218089129a025c15b88d511a21adc46d83b50cf2137440b862f017a08ec3374061812e0adc46a88db097612d419483988087252c287824300a632a4637809717a600e435f86b7172a25a456a83b3016a0f044f58c5b127a28e404089e9129a34e420c8ba9038601240da82b7076a33a465f850107fe194441a886f0086205c25b80d3018a2b04574809504660d1c341883b198e20b4116855f0a1a28044aa83f716b61362021c05312960adc01c83b500e6090c029894d0a0232fc04089e9195201ec69c8097129625a456a82b70a1e00e435f86b7172a0ed45e98ce9008618bc3a383c504d601ac337823b094e02f41788949039a163a021c09719d232a46378bd30d7e1adc5ca8ad5076602d41e089eb18b624f451c8cbf129a1404328886f1a7210645d481c3009206d41ff88350102074c021846f115a0ee404184fb128e07cc03040838a3a2522021c15702aa291c4f48d3903fe316c56a8c6f1296025c35f8ba90d6e2e5446c88d103a62f4c674824310aa24ac4a48b5b055e08cc1a386831076331c41681f5045a11642af84270a1a0cbc500842912aa358c22b86771582352c29e80d301de120421680430f5e251c148806080e7020c029894d0102252c15b803911b2234446d83b500761524042836b00e50216029894d0102252c15b803911aa236446886b711b6074c1da803b0cde152411d826906d6127c25384a30462160a041c947115a090c4a680811296025c35f802911b2236c0e9894706a61c94192822b129e0f1427580ef1292059430481c880e718bc49c406b82ae31bc1d980b5078227ac62d893d1472194443784191752070c02481b507fe20d44a38b450d2e067c1a386831076331c416822d0abe1434500854516b628f2029c097129625a456a82b700721afc46c88d10d6e074c04383b500a601ac0fc86e70402129c26980bd129a32a440b83cb079232fc4808501010a18bc0418003089209e4318857700e62152041c8d511b619e415b88d911a21adc0e98087076a020c42a822704d208e40f340858072236c04b86b711aa021c0e9806b129a252c1da85010d7e080415b81f9017a0f2426983cb120225a440b86790dce087c1af8cbf1952129c254805315aa143c04282431a72025c6748b9508322ea40e18bd3076602d41e089eb009206d409a883518de252c0028a250c62316c33782eb05d224f44a38b4501ae031c0668a390d2e2b0457482c90ca2067c1a6886f04b22d6c1628420810b1d0422440739a72025c6748b9508322ea40e18bd3076602d41e089eb009206d409a883518de252c121892b059225245ad81cb039a067c4a38b45068e10b451e80550a7a0964328820680d700e40298d39012e1adc5ca86bf08322ea40e18bd30486252c4b48ad5076602d41e089eb009206d415b850f18de00a446a88d911a2236c674813b18b624f4035803d00760ee406b80c7128e2d1406e8535109a214c11e8ac115d20d4c21686f9045208ac1d384f7082e14f44a683c50d06) (ReplayFast.packedGroup 6 0x1474258888302d100c6461881d0ad6251c4568949031e12c4004871b0e1a21ec018864e809b253400280730ee2204c15d84ed1296158c22481d1045e0a8402680730ac60744002822f128e1124150894d057611e440e88ad031e1292026c267103a0132036c073000a1dc440982bb09da252c2b1844903a20fbc24e822f0542251c026826708f2251c1f788ad031e1292026c9470ad609d44618949001222b428b864f031e12c438d870d0063216c33540258e621cb43ae400580462534018894b000a251c4f48073168e00ec03a8ca9197e01b418480d3004a10644a48b5b076a19bc4bc80a90076252c18483b505ce11bc337862f037a34e40398563048e205c2808c6f0ade04d408e881d0ebe192c0558a5700a2013456a82b300ba029c6a5853d053212c442a80a504c502a64a784eb09021a72052c13b1489001603a8817129a01b44a580310612034c011802500e6158c4a480a9076a15ac0578b45000a091c01d866f029625e4173862f014a11bc3af8193053e0134131826f015a28aa002c2bb0ee2252c1848005168a00ec33782e7029a18bc052846f0ebe06440c3881d04d223cc05581af0a2e1cc420a81c50c7618f420f81e8815f252c03a807303a22534069803100da1dc440b8949015204544a583090046009427582910902054447983ab00a215ac107881d0c9e145c43688690f9602bc3e687d10c0e247c38141159a96049c5ad8501195231bc2b78cbf026a008c15d8183197e01cc2b18b950ed21a440f1811d004610645e989eb1a7227a405340ad892607a2054c94b004600944a782e309d60a44240815107de0eac20e804d086622b418384b104de1cd2053c563172a0e1c0e480858ed21a445e9876d0ede0d1c1198721175101d6036894b0612034c654894d18de008c012807500da252c18480d3010a26cc052894f05d211bc40e8416810b252c18480d30606252203ac3050a4a01c4052894f1a96252418480510a0215bc65f813518b60474039856308322e54409804f05662b545d483b50cde2d140b0805d046624f451c865117a60d1c341883b198e26bc23f815880db01b40ca894680db252c4a68009129100c64a6894b006206544a38009129100c6018848713b500c6069894b00e6074401880a7014a02a403a82e880630454097837904de0e0c1c3830902420ba427d8279015a00c401d8263128e0214036412f9296074408a837907060e1c184829f00a2048417680ad00ea13ec01e803b0bc219b44a3412188de11140f780bd129d04564a583090609034e15b894a810b22b40f7407588de11140f7894f05220f8a039c173010601d465f817300760ed44a582b7010625344c08073010a2244069830f05ce11bc44e40d3868204540b980d30aaa25344c08073010a22440a18b47129631bc2b78501195204d469c850f18b635344a484491302074c2ca84ef010e13b42808ba9172a05fc314812f15aa16b43988813014201740b0862317a61ff449e823302be068c28886830ca220ec1a7812080eb251c0a188ad10e21db43f9807510e62532069c94b0106034c4a3817502e60adc1da803b09f611bc44e417581061dbc3b687f300ea21cc4a640d3810605cc0a1876f0eda1fcc03a80d282e725244a58195128e00244a641218546113208ac3d5129903364a38247026e1f5a04ac6530bd6038203ec12100fa352a02fcc5b005a1bd428c850f008a140465f856f026a134402f802b1689017e69c877108322ea42808cbf172a1da405a83c113d624f451c8651069e05cc2ab883b0d060d1c11981091582204c5ad82ad0d2224ec28f8512805700ac0e6836c808b011405981d1129e02f4022805f12962f4c10b8ca91a9a037c1c8802d1a7232fc2808b9515aa0ecc05a83c1175210640e189eb017e06d409a883518de143c5a2816104660d1c02a81cb0ca221bc4af81f30ea215145ad8a3c808b253c01681d112962f4c637821709d602542698d39195205441808d4d08322ea42808cbf172a0114127824703ca2d143ae87930ed21cc412e8ad5016a058402e80f7046604d41a380550ca20d3c0e38ce9073a21bc1df81f8808b252c171894f09d607440a88301012a05d4066825f04b61604408879305c207ac022811508c9033665f8501005a07444a78ca9172a2b541d980b507822ea420c81c3017a252c5e989eb017e06d409a80cd0b5a0c7c275809505c60cf463788e5052e120410b8d391a9a0ed406f8587168a1a3405787c902c21f3c11984c5068e0154328834f044a251c45685ad02a207442e08719045207ac2248203006e0cca114c75d0e62188c28a85e507bd089656086a909ee263c4aa81f302c608920e3c5d30e0504560e383bc819b253c0e884eb012a252c17181510cf6134c3148a5f043e08840f5844904ba0d7c01b83b5056e03b408a80cd05cd08962ab895e842f14644a540579016015a0dcc247037227ba0f8c21d139d04a605b8234824707c4091812880730eec01c82be8427162c4204209805a0c5a103c013002a0cf41ae420189d614ec4a841fd89d621920f6c02d129107564558642830b0bd401c847682ff0a544a8417583a200e441c41678ab2252a0b1c551129503de1f481b48113022419d83af129a05d42b8408983da25341c683910716017c0ba80b90112252c07b845d0a32252207bc0b30c62)))) (q (q (ReplayFast.packedGroup 6 0x1ae00a8b4502c208fc1a38095129a1c9c00a8555074e2b040a78947168a2e54040816104e60744110806b002a251c38c88ad024a04b441486bb0cbe14dc29886e50bba1c22035c71f040e0274332873b05420364249806b002a251c38f83b50e3222b4139894d0ee623144a5826912d20adc3968495078501ae132826b0af20c7c462869700d5027600a89470e3222b44a682df0a62063c299849706ca09942f985ed0422148c1be4095975207b433a407d9a7232fc0bd8015168a1da40b08573031601242cf8135106a0a240cd811f107631bc3414063929a0ebc0f380c1018e12b2021c94d010621cc295403991be00e2017c357039d005604a894f01b61554081824701020ed401d82210086074426784eb128a04dc3a7807d0b8200bc0218095129e0fac00a894901be252a017c63101da054c031809d005e18c440b88130b0e270c2df402f810e00bc4a4409d86da04a4131408780a203c4159821480fb15540e88945026e1d3c4a784eb0492091c040803b004217f407180e106ee046c086810f0676027403e85030efe11ac04f82e70186032c1f14043812a253c6a680db092615540818ad5048e02045ca894d076a00ec62d88410152114c6748d39010615c410081d3129631bc4a2850f0ade04dc0528b4702c2017449e8075106a042c4a688410ae200a40e984ef010e124c04182011a7202a46748453197e05ec00d81d500862f4c03886830db21944437844d0cb6057c2b28645129205440d94043929a21042b881d30926114c0cc80010c62010c4a4410b81c201bc4a440db8aaa091c2cc894d03a60744420857081430adc4a683b5007628cc0a9845b089e0e8204ac555048e035408580db18b60b642aa8b9502062b541d980b516b60abc0f180d517a627ac2ce8247076a00ec65f817b0926269c69c8ca9088604d408a894b18de143c49e8a390ca20d3c04a8ce910de07fc091845912be02846a54115997e0b645ca810315aa0ecc05a8b5b055e078c06a8bd313d616740bd8ca9026a110c69c89a71292091c01d894d00e225142ad81370ca20d3c4a58c6f0a1e0b34341836d0b4a20ec66389af03fe048c22c895f03ea352c12884eb0af233a40218397013902864a48481059a207406a8555048e00ec4a281370b4a098c27582930af20b1c13e8930812b02044a683b5004600842e9857f012a028206dc2cf0aaa035408a80db022e269c40e88ad128a064c49b862f1361045e06a8555048e042a06dc03b048e0ed42b4894b0a1e31bc2b78c5b024e25240168b95055a078c40e8bd313d624f403a84431a722d1c65f81bd02f62d6c4a68ad5147a1a3c27086830db219441a78117129a0ed401d82470102008c01087f50fde04742bf845b01b504761398023003603544a4894d006a080402f411799d221bc0ff812308b207d4128883b1951045606a8555048e124c085c1d10b31040e01d8247076a15a206dc65301c103561ea894c81a7140451340c98c920a641314075997e01d2057c6d9080d02b6038819e8153174c039407d8d4601f2053c511026a19441a781f312be26bc2c28cc6814713b406d40998206045c2bf408f91d6139c418408b928e04e40ce407d8986027203cc1090e1e2b0201cc6830071002e0168b590016094c1898ac080eb10240f085010db501c65d484f480db25240b0815115aa096c04782e080cb252c187810a80c325240168b95024e2d144a383c103c61c7c19a402780f2009c09e813f02f1013e23587dc806b01cc0028007129a252c15d8813076a00d448b805f129100d6039856303a200141178493089225343b888130576001c4a58949009e00144a58d4b129a001c0398563048e07441da803b1292140465f8ca918de15bc09a850f088634e420c8b95004202044a2813b16b6049c01a808107ea116c408403595aa0abc0f180350ee20aec2a983270afe19c4440874b012a12c444680a0806b2ea4021823317a628ec1a38035072e0722027c26704ea04e40a28169118614740308529110606b442a825b009e035431781a70c9e226a02fc03b0ee2158c0e8822f09a6133c12384490c5216b41bd87cf009a099c4a2808d008604dc1d682cd06da18c41c483970192022c051866e809b18a42d68275028a09a43c981ac80571c0c2f48622800f253403984ed0ad60ed4036804d0926134c24d802b00622524039856303a2251409d803b103a1dc44a58519014a017c23780651156229c317884f10fa093400386d30e9e0b9a02fc563129607444a28137126e18bc44d82b713620b343378189030216942c782f3035500ae039894d0ac6013440e849b09a6124c03680050ad61dc440982bb09c613a4276894b0892074413382751186055c03a802b00ea04ec13a881d076a1dc4123871d00f625240e6851d0aea05a41d6888310aa18bc3bf866f08720c2c37b843d0be209b404c81050a86154c1bf402b928e22b44a4865f0012193c28b82f70b4e211c2c483450fa2215448f87990f3e14bc0fb832105b6195c022881d0a32013c0e8825b09a20adc1e68bd3195200ac4a388ad0c9e31bc352820500e201f402f40a5915a261c0c98937059e137a018c07301022074002856b0ee2204c15d894b089207444a3814d1292002428b80310e76197c12782f70e06083410c884680eb1dc440982bb04ea00c44a48139103a) (q (ReplayFast.packedGroup 6 0x9c00f8949103a110c00d81d1002a008c4a6850118b60b645e98563024e0f044f5859d0a1e31bc49e8075197e2d6c4a483b5172a005440b83cd15aa174c15d82af000a01c40c686830db219440198545147a2d1401a84eb00bd00ce4a6850118b628042018cc7135e11fc0d481968047008c15b81d109d618341d885d310261322011c5d3000a008c2248006806309d44a4801b03a2253400382bb0a9613ac0ab804c800f25240a2894d0ee2001c15d88130a52284c026401f903a0adc1da801b0ac607444a68003006e0c3c3a082e70c5e11bc15d8771102617e425888550276124c0fd821d0446007c1e583c907060e1c0278097128e13b40a688c2803f207415b830f076a00dc173846f129a000c2fc84b11292011c00f801d03a2005403283d1090e121432783e1128e082c124873f0aaa17e42c84027804e0c3c01b801d0006006c4a784eb056e0ed40e88015129a1d04173862f08de2524306815105de0f2c1e48383070e0094022861b099e0fbc113804f06d6251c4b08986804f00544f4801b18de174c011856f18b625343b8894f09d62f4c287856303a22e5413a8461095e160410f81490e622b5429485d310260ecc34a80b506d60f043e489eb052e24f403a8bd30ac62e5456a83b3016a0f044f5893d102625342808cbf129e34e46a683b50a1e10645d4802b158232a451c8651069e07cc4af89af198e20ec341834702fa25245a28481071e00ec16685fd0af100961c1838701d1008e00a800504cd008628083608037009c4a64015929a008c0138ce91a72253400a802318de010c5a287690aaa2e5405a83c117a627ac43980d5129e252c0128c5b127a143c0ec80bf036a006c0e9802100da01c434180af106a1b640bd8cbf0ca221bc1aa8251107632a2013c07300522602012c0830905008e011894f18b60b64139894d002a251c08f8555172a049c5ad84431a9608fc4568d39168a1da40bd8bd3004a1d2434b869103c627ac2ce8cbf03de252c637893d00ea009c04286830db219441a78159135e331c41d8ca8804f0b642ce87690d2233a44b48ad5147a133401c4025997e2f4c011894f18b60b644a68015023e15545ca84431a722d140bd8ca9004e1dc4674802502c22b544b4894a804f32a465f8bd30046253c1da8c5b05b209cc4a68015128e05342aa8b95024e2d6c2218d4b047e22b469c8b450ed205ec0138ca9197e2f4c011894f18b60b64139894d002a251c08f8555172a2d6c4a4881d1a9608fc4568d39168a05ec674809d0ea607bc03088a110e214143f5851718de27ac2d7893d026a28e4328834f02b226bc663883b0d06021435089290a3e0a140bb85f906f6151c482886711f612c40ee81df0c0604c2013c02712521a440f189eb03de18042ce894b18de03f404284cd00b20c72013ccbf023e049c221894d04d2009c0ad83c0804f27ac2ce8135106a07cc4af886f0ca228e4637893c804b049c6a581e313d6167409a883503e6257c4378651147231bc49e4023809233a45e98031138613f428183b51a7200545a28769128e1c9c1398023129a15545ca8081016a009405d85cf0b8217443368ac1059e04241d081e3129631bc07b8817079227ac287896915aa0d341d388df00ea20d44a48b5b004e00c400a8947004a173c2e8894b0a1e270c05d8049076a19b416783a117a62d143b48555172a02d42e08ac1021203dc0f189eb18de1c9c4b48ad5074e237c03a8cbf0792020427e850302f609cc23882871952316c0cf4027949a009c01981070412147c35d86e3109100ce65f8c6f02f6059c4e2865110de25340d4825114020ff2013c3bf050e03aa012cbd3002a2d143b480310aaa2e5405a894703a20884012870300f2078c4f583e90e4e1c6456089c309d6012437f8949006602cc56a83a70b3e0e141c9824f0dce0084013815116b632a423c8493115a2534040873b065a12842678ce909fa140c1da8d3904e6006c4a58c6f0a1e120446f80550a5201ac070803d0a6a01bc0288627034a023c6a6867b131a016c2588697020e1bbc0b1805280df252c4a483b10126095c37b406b8222043403786450dee22f44054033802a251c040824f0e320ed42388101022201bc37086230066252a024c03109fa140c1da8015128e0e541c3839703a2088404a88130092252c11081d1010213ac127871908f211c408086a9099e04440868087075101260128702806300c456a84eb03a20884048821b129100c62aa804917a600c2024c015168a1da40b08573172a078c5e989ea806300545a2876902c215cc0c58cbf1a72251c0bd82730036012403e8d4d0aaa110c5ad8c5b172a28f42ce81d1195201ac09a82890ca20d3c04f894d023e316c2218d39122e029400a801b129a33a404e8030814b21bc0ff812308b207d4128883b18de1a0a04fc08f125215141ad8cc7135e07fc091845903ea28040cb408f903a25342aa88ad0b1a129203ec015128e01ac03e8ce9013a027c125871f011e022408d81d10179027e04e8015128e158c5ca8ca9197e05ec5a2876902c215cc0c580490b3e04d469c872700362ea4052894b18de316c38c850f11be01543418ac10ca220ec27b834f198e029c1ed843b013d029611081d1004a1c0a03ecca918b601f204fc197030902766748095802a251c2eb85d50fea19b2012c0251291) (ReplayFast.packedGroup 6 0x62026c051076a250a025c05108aa1bd2020c05119d100c6167862f0e81009e437804a802f009c026801f008200c400b40518ba60142002c369076a03cc1988449012202041b184710ec50006000800480af000403140438002010a02ac00101a9014e00080ee80a30004039404f800205ba026c00103cd012e000844c809300041ea404580020552014c00100510106000812a807f0004072403d80020caa01dc001090500d6000847a80670004277403180020372017c0010ae100ae0008198804f00041d7402380022102010c0010105007e0008872802f000429640118b3a117c03a400f92960ae4161400b929631bc003cc5b0c3d000669c8007000233a44a68bd30aaa252c4b48ad507662e5405a800f078227ac00580bf16b60abc038859f18de32a42878055004220d4069801104a220ec62d8682801f25240078017003e155408d80b7000e00044a5896915aa0ecc5ca80b517a6037c4a38b4502c2078c4f58022801f31bc00b8089003e15540e8811b017a0e14003894d195200044a5896915aa0ecc5ca80b50a1e0adc00a8bd3088625245ad8c5b0ade183415781e313d624f451c8021001e005c044801f03a2046c05e80bb1292092c10f881d0a0602e405b814109a6253442280d712960adc1da88ad0daa217c25887a50e7618bc06780c505d60c2c37b81c103e1003e4a38b47001e32fc280819e803f001c4a78c5b05b22f4c2aa8b950002252c4b48ad5076602d45ad82af03c627ac2ce84431a9634e4654850f19d2253465f8501026a31bc41a893d03e628e400f40258076194c03340239952005c05d83a31582009a00bcca90046005a00fc01f12bd008e4a582b7076a001c00089c30742205c4b48c5b005e1cb42d580250046170401540239582001c4a5800117a615545ca896915aa0ecc05a81e313d6008c013402f92960adc1da80070002270c1d08817004635342aa8b9512d22b545e9802f00e22d6c157402f8aaa001c0008ce9129a252c2808cbf05b22f4c4b48ad507662e5405a83c113d6167409a850f0512034c0e78251107631bc3414027800e25342808cbf18b60b642ce81351a9a253c2aa8b950002252c4b48ad50a1e33a45e98c6f127a28e4069886f039e11fc128883b0d0610641a38d390096257c15881f2804b252c003800112d22b545ad82ae804731bc003894d12960adc0008501197e316c16c8bd30aaa2e544b48ad5076602d45ad82af03c627ac2ce81350886143c1da8ce9127a28e4069886f08fe00940118d4b03e634e44af4025800e25342808cbf05b22f4c2aa8b950002252c4b48ad5076602d40f189eb0b3a04d428780ac8047252440e8015129a0d64436864f128e004c450401792960adc003800119520ed44a6839f1196084c62d8c6f000e25342808cbf1296143c16c85af026a2f4c2aa8b95000225a456a83b3016a00940f189eb127a28e40698ce910de11fc00a801704a220ec3418071004e001c000894b12d215545ca8bd3004a01c42d58ad5056e253448b815b12922d6c0ed80230902251c5a2848b0161009e4a78d4d1a72257c0f9898f056219e436e815d1582252401183a6804b001c000894b12d22b545ad82ae802f001c00081b706ae005a011c33b067a252c14c86d0803f034c437401b8cf2028c3464017800e0004674886f08fe280c69c8677002d002e099800b17290066212807f007e0c1200bc5d90692048a008c007000233a4437802f0351003e4a48b5b037a02c2003c94b129a252416085070012001c4a380cd0c6201a4166836e801b03fc04d400787e211f40048283128d00164a68cbf0a02142a000c94900020014006894f000e1754068400d80220004456801f001a001400d800f002e261c1e988270f661cb41eb81bf129600544a687710b56204c279868501ae015c13586f104c6008c00c82c7056a15fc1e58389004a0b5418684d30231005e002876d0ede015a007c005001e1db43b78056801f006c1f68017001e09c40088001003e252c0028015129a261c41387b30ee21cb42d588130d0a015c378801907060e1c07d401980320bea011c94b079a23b400cc60d052e09d43d64011856e252a000c9470076006c123801f1296001400a800104e20a640b58a23026e253c045846f037220740d8835f04ce21c4167876d00460ed43374001928e007c006894b000a00541d68011001a252c00d89470076091c00f8005129a09d409c808b0a3a1104510816d00021dbc0f78445129e051c149841b0ee213b406480188003251c0068247011628840008721000900461af802700220ed43374011929609e400880aa804f00ec4a580670132099a011ca57015629740d0401f890e252c00a83b5056e2524240894f103a193c4a388a1002700ec237851d0f4e0b9a006c01f128e006c03d80b7048e0034009894b06da0284002401f816e252c15b83b50036158c03d81d704de004c0068005002a2534003871f0ba6092c4a780e70896010400f80050eda1dbc390401f8cda06fc4ed828f01ae121c02883ab04ea1dac3b884d3003e0c9c00c881306d613b42d1840c803f252c15b83cd01f2041417f85030ded001e45684db112207ba002c94b00360054013801f000a0c241af830d06220c2c22485d3000e22b42828030800f158c224894903a2251c124822f099e17c43ae8006800b))) (q (ReplayFast.packedGroup 4 0x2c41a804707a20c3c637829f102e1a0c14b86d90d1a034c4c780268007316c16c82b70a1e0ed44a6802300022d144a3802d172a001c0a8848117a6001402b8ad500ba05842ce807100160084456801f130e00bc0018047006e0f44187803103a600a414f8817007e089c14b8a6506d61c0c39880448017010402a8d4d002a32fc69c89e918de00e2003c055129d00060168b95000a2b541d980b5000e010c1e08c5b05b200045e989ea800f25340048077129a005c00f82cd004601244a78171000e13b40108034800f253c0a8808d0225000600a8001076a0adc0094001808200844a6801f007600a40e98055129e08046a680151952001c62d82b7113a0ed42ce800b02ca34e4007801d13d20002003c1b500822534010801f007600ac3a38c6f004600d402a894f090205446a68015195234e442a8007056e00340008d5d13d2263c2008065102e006a007c94f090205441af860d0cde205c1458025041d00362408151037603d2002c94d000a01544a78023005e008400f81fd009e003402a894f002a0f3402982b7090e0982006c3c7128d00161658023079a01240178033007a253c0e984ed08ea012c0268005052e0032002c447004600cc276802f03a601244a7803d11f2008c059800f051a001432c86110c1e1222006c00d0b72) (q (ReplayFast.packedGroup 1 0x251c004894c8007010415b850f129a008c0008b45005a2e5462d82d900062f4c0598ad500aa005402b8161129e353402e80710902167422f80111a72) (ReplayFast.packedGroup 0 0x252c4a480030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000820008050000800440080000000000000100850200004a0000020000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000820008050000800440080000000000000100850200004a0000020000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000820008050000800440080000000000000100850200004a0000020000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 53, 55, 58, 77, 84, 86, 91, 100, 159, 170, 174, 187, 204, 206, 215, 229, 235, 250] 0x4000820008050000800440080000000000000100850200004a0000020000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
    exact (j18.mp hpred)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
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
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j13.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j9.mp hpred)
