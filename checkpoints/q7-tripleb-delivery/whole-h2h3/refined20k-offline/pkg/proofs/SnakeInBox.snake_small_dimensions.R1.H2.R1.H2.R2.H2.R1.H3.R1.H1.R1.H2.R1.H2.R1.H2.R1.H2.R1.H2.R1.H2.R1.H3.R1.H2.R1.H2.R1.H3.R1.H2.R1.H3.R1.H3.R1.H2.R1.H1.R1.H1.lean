import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b232463889)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x2023c470881)) (.fork (leaf 0x1b627c4d893) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1ea1d439835) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xbf57723a)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1b43584d) (leaf 0x10de14426))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xbe16c2784b)) (.fork (leaf 0x1422744c821) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1de3ac7386f)) (.fork (leaf 0x15a2744688b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xdc5b1360)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xe21a433849) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xba1540e815)) (.fork (leaf 0x1be2844f89b) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021fc3d83f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe214426811) (leaf 0xce595242)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xf61dc3a873) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1d239c728e3)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe6dc638a)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 4 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 12 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ae35469893)) (.fork (leaf 0xde19c31827) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ba2f45089d) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1de39c718c7)) (.fork (leaf 0x1021e42c839) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc6d8623e)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be36c4d85b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ca2b452825) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e638c59873)) (.fork (leaf 0x1a224446889) (leaf 0x146685508))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x12781e)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1d61b435863) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xee19c1b827)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x18624c41803) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xea15429845) (leaf 0xd5da4246)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1d6394718c3)) (.fork (leaf 0x1e61ec39833) (leaf 0x1398c2))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xb6565234)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1722644b889) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xeddd4254)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 1 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 17 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d636c6588b)) (.fork (leaf 0xe61ac31823) (leaf 0x12e82c))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x6704e)) (.fork (leaf 0x17a2744d895) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfe1dc39837) (leaf 0x12be50278))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xc357f23c)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1f23646a899)) (.fork (leaf 0xe21bc3384f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023c440871)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13e23c4580f) (leaf 0x144681286))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xdf5b724c)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x105603262))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xbe16c0f81b)) (.fork (leaf 0x13e25c4781f) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1de3b4758cb)) (.fork (leaf 0x2022043c861) (leaf 0x140850))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xd1d9c336)) (leaf 0x1722dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x2023846c8a1)) (.fork (leaf 0x1e61d439853) (leaf 0x138840))) (.fork (.fork (leaf 0xd613425843) (leaf 0xb255d2b8)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe9dcc252)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 9 5 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 0 5 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 16 4 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ce1dc33847) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x15222414809)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x102a03) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xc214427811) (leaf 0xca58d240)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x10a16f) (leaf 0x13683c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1a625c49883) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xe45c124e)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1d61bc3582b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1722d41c835)) (.fork (leaf 0x1822844f899) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e23b4728ad)) (.fork (leaf 0x11e23445883) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd95ab248)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e639c718c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x124e42274))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xba56d236)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023f4768bd)) (.fork (leaf 0x17627c4e89b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xf15db256)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 2 7 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b234464889)) (.fork (leaf 0xe619c31843) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x108175) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xc157b2f4)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f23646b859)) (.fork (leaf 0xe21b42682d) (leaf 0x1348b8))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xf61cc2d853)) (.fork (leaf 0x14e29451883) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x2023c4768e9)) (.fork (leaf 0x13e2444788b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xdd5b3364)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xf21a433829) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x13e25c0f817)) (.fork (leaf 0x13e26c4b88f) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1f23a4728a9)) (.fork (leaf 0x2022043f879) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x122894)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x2023846f8d1)) (.fork (leaf 0xf61d439863) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ee3cc738e3)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13e2644b893) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xe7dc838e)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 4 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 12 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b635469893)) (.fork (leaf 0x1ce19c31847) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x14620c11803)) (.fork (leaf 0x17a2744a81d) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee39c53867)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc8589310)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1bc2782f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1da394568a5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x340580a012223846010) (leaf 0x148689288))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xe35bf24e)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1d61bc35863) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1622bc1882f)) (.fork (leaf 0x14227c4e891) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e23b4758e5)) (.fork (leaf 0x19224444809) (leaf 0x1418d2))) (.fork (.fork (leaf 0xb215422815) (leaf 0x124898)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb8569236)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1b22844c889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x12b826)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 2 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1181d1)) (.fork (leaf 0xde1a433827) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x2102202402803004)) (.fork (leaf 0x17a2744d81d) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc4d82302)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ba36c6585b)) (.fork (leaf 0xde1ac3382f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x103145) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16224447889) (leaf 0x145683504))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xe05b924c)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x10a169) (leaf 0x106e06262))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x7a0d416825)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1de3ac6586b)) (.fork (leaf 0x12622c41803) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x101153) (leaf 0x123896)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61dc39853) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xb4561234)) (leaf 0x1da2f4568a5))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x15069928c))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x12a824)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(bitC h 39 1 5 (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(pinD h 10 1 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 1 2 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e635c69893)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xda1341680d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x121812)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021c436869) (leaf 0x11762744c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1171a7) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1aa2644a893) (leaf 0x1458da))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xe5dc4250)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1d61ec3582b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xde19c27847)) (.fork (leaf 0x1c22844f891) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e23bc758af)) (.fork (leaf 0x19626c45883) (leaf 0x142854))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xdb5af24a)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e63ac71863)) (.fork (leaf 0xf21d439835) (leaf 0x125e44486))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xbd5732e4)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1762744d88b) (leaf 0x149862))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x12c8a8)) (leaf 0x38c398670c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 3 6 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b232462889)) (.fork (leaf 0xd619c31843) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ea394628a5)) (.fork (leaf 0xfa1d42a835) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xc05792f0)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1c23646b859)) (.fork (leaf 0xda1ac2682d) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc611421803) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1c22844e891) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe3bc738af)) (.fork (leaf 0x15a2744888d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xdcdb2362)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ea35469895)) (.fork (leaf 0x1d21c434867) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xea1541a815)) (.fork (leaf 0x1be2844f88f) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1021fc3785f) (leaf 0x13766727e))) (.fork (.fork (leaf 0xb615429843) (leaf 0xcf597242)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xee1d439853) (leaf 0x1378be))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3cc728e3)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1aa2744a815) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xe75c738c)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 4 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 12 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b6354698c3)) (.fork (leaf 0xee19c31847) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x11620c05803)) (.fork (leaf 0x17a2744a88d) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1de39c638a7)) (.fork (leaf 0xfa1ec3985b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc758730c)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1b634c4d85b)) (.fork (leaf 0xde19c2782f) (leaf 0x11462126a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1a228448889) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xe2dbe24e)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee3646b897)) (.fork (leaf 0x1d61b43584b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0xda1ac1682b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x13224444809) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xd65a5348)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61cc31833) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x11b806)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1422644a889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xee5d53a8)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 10 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x10d1cb)) (.fork (leaf 0xd219c31847) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x73066)) (.fork (leaf 0x13a26c4681d) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xc3d802fe)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1be3746d85b)) (.fork (leaf 0xfe1bc35867) (leaf 0x11161b268))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x2023f44087d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x12223c46889) (leaf 0x144e82502))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xdfdb824c)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x102169) (leaf 0x105e04406))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1422741081d)) (.fork (leaf 0x1be27c4781f) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1da3ac6586b)) (.fork (leaf 0x20220438841) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xd2d9e33a)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xee1cc31853) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xb355f2bc)) (leaf 0x1da2c45688d))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xeadce252)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 0 7 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 16 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b635c69853)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xba1340e80d)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1021f43d86d) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe214427811) (leaf 0xcb58f240)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1021c43786d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1ce2bc53827) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1a62cc49883) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x128820)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1d61ec35863) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x20230440841)) (.fork (leaf 0x14227c4c821) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da3945686d)) (.fork (leaf 0x19623445883) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12581a)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x125643484))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xbc5712e0)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13e2744d81b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x10aa13) (leaf 0xf25dd256)) (leaf 0x1ae31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(prev h 3 4 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1c61cc33863) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x4e01c)) (.fork (leaf 0x1422744d895) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xf21dc39837) (leaf 0x13c848))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x11e88c)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1da1b42682d) (leaf 0x110619268))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xee1cc33863)) (.fork (leaf 0x16629c51883) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x2023c4748b1)) (.fork (leaf 0x15e27c4888f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x12689c)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d21a433849) (leaf 0x131832))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xba16c0e81b)) (.fork (leaf 0x1be27c4d81f) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1d239464869)) (.fork (leaf 0x2022043e879) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd159b244)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x2023846e8d9)) (.fork (leaf 0xea1cc31853) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xb155b2b4)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16e27c4c897) (leaf 0x14685c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1298a2)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 0 3 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e635469893)) (.fork (leaf 0x1ce1dc37867) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x12222408809)) (.fork (leaf 0x1ba2744681d) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x120890)) (leaf 0x3603c0600b11582a048030)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c23746d89d)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x11562326a))) (.fork (.fork (leaf 0x101147) (leaf 0x1de39c578a7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16625449883) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xe3dc024e)) (leaf 0x10e1bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ee35c63897)) (.fork (leaf 0x1d61ec3786b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xea1cc1a833)) (.fork (leaf 0x1c22844f89d) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19226444809) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xd85a9248)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d639c718a3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13a844))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xb956b236)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x10ea1b)) (.fork (leaf 0x13e2744d893) (leaf 0x1488e0))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xf05d9256)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 14 6 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 2 5 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ce1dc34867) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x2402803004003004)) (.fork (leaf 0x17a2844e88d) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee3a473867)) (.fork (leaf 0x1021e43b839) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11f88e)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1be36c6985b)) (.fork (leaf 0xde1ac2782f) (leaf 0x13583a))) (.fork (.fork (leaf 0x10c145) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ee3cc59873)) (.fork (leaf 0x14224446889) (leaf 0x145e84506))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xe0dba24c)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1be3646b8d3)) (.fork (leaf 0xf61b435863) (leaf 0x10760740c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x7e0dc17827)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x18622c41803) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xd4da2246)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ce394718a3)) (.fork (leaf 0x1e61ec39863) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xb5563234)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x13225c4a889) (leaf 0x14785e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xecdd2254)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 1 4 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 17 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e636c698c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xde13c1780f)) (.fork (leaf 0x14227c4d897) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xcd593242)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021c434831) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1622a453889) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xe65c5388)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21b43584d) (leaf 0x10d613424))) (.fork (.fork (leaf 0x10210418821) (leaf 0xba16c2684b)) (.fork (leaf 0x1822844e899) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x13a2444688b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xdbdb035e)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1da3a4728c5)) (.fork (leaf 0xfa1d439835) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x11d80a)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x2023f470881)) (.fork (leaf 0x1762744d81b) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xf45e1258)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d232463889)) (.fork (leaf 0xe61ac33863) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x20238460881)) (.fork (leaf 0x17627c4d88b) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1da394628a5)) (.fork (leaf 0xf21d42a835) (leaf 0x128649276))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xbfd782ee)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1b43582d) (leaf 0x10e615266))) (.fork (.fork (leaf 0xa611421803) (leaf 0xde1ac2784b)) (.fork (leaf 0x1822844e891) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x13a2344580d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdcdb224a)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1aa34c62855)) (.fork (leaf 0xe21a433829) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2844f897) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d239c72869)) (.fork (leaf 0x1021fc3b86f) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xced96242)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1be36c6b89f)) (.fork (leaf 0xee1d439863) (leaf 0x13783e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1da3ac728e3)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14c691520))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xe75c7250)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 4 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 12 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ae35469853)) (.fork (leaf 0x1ce1bc33863) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17a2844e81d) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee3bc73867)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc758723e)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1b634c6585b)) (.fork (leaf 0xfe1bc3382f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x14227c4e89b)) (.fork (leaf 0x15e2a4538a3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e634c59873)) (.fork (leaf 0x16228448889) (leaf 0x144858))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xe25bd24e)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1d61ec3686b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x620bc1682b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x18628c41803) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xd5da4346)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1d6394718a3)) (.fork (leaf 0x1e61cc31853) (leaf 0x12163b272))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb6d66234)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1b22644b889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xee5d5254)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 10 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 1 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 17 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0xde1a433863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x6a054)) (.fork (leaf 0x1ba2744d88d) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xee1cc33837) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xc357f2fc)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b23544c859)) (.fork (leaf 0xe21bc2782f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2023e440879)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x15e27c4780f) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xdf5b736c)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x2d03a03c0700d219832048) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1de3b47586b)) (.fork (leaf 0x20220438861) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xd259d338)) (leaf 0x1ee2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x202384688a1)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1388c0))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb2d5e2ba)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x16e27c4b893) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xea5cd252)) (leaf 0x2023045c8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 52 [51, 50, 56, 60, 36, 116] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 9 6 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 0 6 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 16 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1b635c69893)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x19222424809)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x104a07) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xcad8e240)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x10c16f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xa212423809) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1a626c49883) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xe45c1380)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xf61ac3182b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1722dc1c837)) (.fork (leaf 0x1c22844f899) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x13623445883) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd9dac248)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e639c718a3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x125643274))) (.fork (.fork (leaf 0xda17426845) (leaf 0xbbd702de)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1b627c4e89b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x10915f) (leaf 0xf1ddc256)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 3 3 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d236464889)) (.fork (leaf 0xe619c31823) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x87)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xf21dc39867) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x11e80c)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b235c4c859)) (.fork (leaf 0xfa1b42682d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x20238440861)) (.fork (leaf 0x16629451883) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x2023c4768b1)) (.fork (leaf 0x15e2444788b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x12681c)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1b235462895)) (.fork (leaf 0x1d21e434867) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x4207c0e81b)) (.fork (leaf 0x13e26c4b81f) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1f23a472869)) (.fork (leaf 0x2022043f861) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xd0d9a244)) (leaf 0x1722d459835)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x2023846f8a1)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb0d5a2b2)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16e2644b893) (leaf 0x14d693524))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x129822)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 0 2 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 16 0 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ce19c31827) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x18620c21803)) (.fork (leaf 0x17a2744681d) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ce31c53867)) (.fork (leaf 0xfe1ec3985b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x120810)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x114e22442))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x12e25449883) (leaf 0x148689510))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xe35bf37c)) (leaf 0x3783f0600bd1682b04e03c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1be35c69897)) (.fork (leaf 0xf61bc3582b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x720dc1a833)) (.fork (leaf 0x1822844f89d) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e23b4758ad)) (.fork (leaf 0x15226444809) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xd7da8248)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1d639c718c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12363f272))) (.fork (.fork (leaf 0xda14426845) (leaf 0xb8d6a236)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x148860))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x12b8a6)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 14 5 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 2 4 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xee1a433847) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x610a212422843084)) (.fork (leaf 0x17a2844e895) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1de3a473867)) (.fork (leaf 0x1021e43b875) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11f80e)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfe1bc3584f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x107145) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1a224447889) (leaf 0x145e84286))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xe05b9370)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d61bc3686b) (leaf 0x107607262))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x15a29416825)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d638c6586b)) (.fork (leaf 0x14622c41803) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xd45a1246)) (leaf 0x1ee2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61dc39833) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xb4d62234)) (leaf 0x1da2f45688d))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ae27c4b817) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12a8a4)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 10 3 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 1 3 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e635c69853)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xbe13c0f80f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021fc3d877) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe214426849) (leaf 0x121892)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021c434851) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x15229c52889) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1aa2744a893) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xe65c5250)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xa213c2684b)) (.fork (leaf 0x14227c48821) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e23bc738af)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xdbdb024a)) (leaf 0x17e2f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xfa1d439855) (leaf 0x126645274))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xbdd742e6)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x2023fc70881)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xf3de0258)) (leaf 0x1181c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 3 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 19 3 (by decide))⟩,(bitC h 34 1 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d232462889)) (.fork (leaf 0xd619c31823) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x85)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x12964b276))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xc0d7a2f2)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b235c64859)) (.fork (leaf 0x1da1b43584d) (leaf 0x134838))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xea1cc2a853)) (.fork (leaf 0x14227448821) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023c4778e9)) (.fork (leaf 0x15a2744680d) (leaf 0x14267d284))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xdd5b324a)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xf21a433849) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e23a472869)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x122814)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1de3ac738e3)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe7dc8250)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 4 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 12 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xce18c23827) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x12620c09803)) (.fork (leaf 0x13a2544681d) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1de39c63867)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc7d8830e)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1de1bc3384f) (leaf 0x114621440))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1a22c448889) (leaf 0x147e88288))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xe2dbe37a)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be35c698c7)) (.fork (leaf 0x1d61b43582b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1622b41882d)) (.fork (leaf 0x14227c4e899) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x15224444809) (leaf 0x141852))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x124818)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1e6394718a3)) (.fork (leaf 0x1e61cc29833) (leaf 0x12263d272))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb7d68236)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1722844c889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xeedd63aa)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 2 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3a03c0700d119c33048050)) (.fork (leaf 0xd219c31827) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x79072)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1de3a4738c7)) (.fork (leaf 0xfe1dc33837) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc4581300)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ba36c6589b)) (.fork (leaf 0xde1ac3384f) (leaf 0x11161b434))) (.fork (.fork (leaf 0x102145) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1ea3cc69873)) (.fork (leaf 0x14224447889) (leaf 0x145683286))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xdfdb836e)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x104169) (leaf 0x106605262))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x14227c1081f)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de3ac7186b)) (.fork (leaf 0x20220430841) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x123816)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1d639c728e3)) (.fork (leaf 0x1e61dc39863) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x11a804)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xeb5cf252)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 104 [103, 102, 112, 120, 72, 40] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 16 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1e635c698c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x130830))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x13a2340e80d)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021f43a83d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xcbd9031e)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c23746a89d)) (.fork (leaf 0x1021c437851) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1288a0)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1d61ac3182b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xba15426845)) (.fork (leaf 0x1822844f891) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x19623c45883) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12589a)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf21d439855) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xbcd722e2)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x2023fc778df)) (.fork (leaf 0x1762744d893) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x12c828)) (leaf 0x1ce35c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 3 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d636c658c3)) (.fork (leaf 0xe61ac31843) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x5602c)) (.fork (leaf 0x13a26c4a88d) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1dc39867) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xc2d7e23c)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b235464859)) (.fork (leaf 0xe21bc3584f) (leaf 0x110619430))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xf61cc35863)) (.fork (leaf 0x1c62cc51883) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x2023c4688b1)) (.fork (leaf 0x15e27c4788b) (leaf 0x143856))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xdedb624c)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d21a433829) (leaf 0x1318b2))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1d239454869)) (.fork (leaf 0x2022043e861) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd1d9c244)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x2023846e8a1)) (.fork (leaf 0x1e61d439863) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb613425843) (leaf 0xb1d5c2b6)) (leaf 0x1622b45288d))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1468dc))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xe95cb252)) (leaf 0x2023045e8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 9 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 0 4 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 16 3 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ce1bc33827) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1322240c809)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xf61cc3585b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc9d8c240)) (leaf 0x1171b1)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x108a0f) (leaf 0x115623444))) (.fork (.fork (leaf 0x104147) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16625c49883) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xe3dc037e)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1d61bc3584b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xee1cc1b833)) (.fork (leaf 0x14227c4e821) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1922a444809) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xd8daa248)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d639c71863)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xb9d6c236)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023f4768dd)) (.fork (leaf 0x13e2744d88b) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xf0dda256)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 7 3 (by decide))⟩,(bitC h 23 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 2 6 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ce1a433847) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x640a813024043084)) (.fork (leaf 0x1422744681d) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d239c63867)) (.fork (leaf 0x1021e43a869) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc658523e)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1be36c6585b)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e638c69873)) (.fork (leaf 0x16224446889) (leaf 0x146685286))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xe0dba372)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b235c69897)) (.fork (leaf 0xda1ac3182b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xde19c17827)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x14624c41803) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xd55a3246)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1e61ec39853) (leaf 0x139842))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xb5d64234)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1422644b889) (leaf 0x1478de))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xed5d3254)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 1 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 17 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e636c69893)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x7a0d40e815)) (.fork (leaf 0x14227c4d88f) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13666527e))) (.fork (.fork (leaf 0xc214426811) (leaf 0xcdd94242)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11862926c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee3cc6b8d3)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xe6dc6250)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21b43582d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xda1ac2684b)) (.fork (leaf 0x1c22844e899) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de3ac738af)) (.fork (leaf 0x15a2444688b) (leaf 0x14167b284))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xdc5b124a)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1da3a4728a5)) (.fork (leaf 0xea1cc2a835) (leaf 0x13b846))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x11d88a)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x2023e470881)) (.fork (leaf 0x17627c4d893) (leaf 0x159eac292))) (.fork (.fork (leaf 0x10218428821) (leaf 0xf4de2258)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x37ac0ff8dec869f3a1c1a7420384063a421a7c2031d1d0d3632f8a9b0cc1065e50786e1032e1b7a1a3ca11093a0c62101ce8b04063a3219ac7490e8e077a198c839066102963ce87bd0be21e1200cc019014905e60bc81de866320dc0ef432d8dbe283a195c9cb13aa288a18dc877157e21c2188c1bd03d108fe643823f19110c3e3de8784861b20f40ef430b94220c2c53c831686170c6c50842ef8e86285a166c2cd058e076a16bc2d705dd0c260b08432860b22f44608a2285e721f417942f5915e22ac51142f3910207a2178c63b14190bbe16881da85db046c08e81e485d708bc530822a85d30d241a281da85cb0224077427185a609c2162c321064e0792161cead1d79094e1298cea8583094c67442bf84a6339a15ec25319c90aee1298ce2842b085460142b9842a300215bc21517fd0ad610a8bfc856708545fd421984322fd2158c21917e50abe10c8bf0855b08645f742ab84322fb210ec21d17ad0a9e10e8bd4852b08745e9428d843a2f42144c21d179d0a1e0058bc6850b09245b8428384922dba140c24916d909f61248b6a84f705a45a74227844e2cfa13cc227167908ee11d8b30849b08ec597421b9642093410d8b1284ef09345874275940a0a520a6ca050299028e50480a284e30f241db4265941a011c07742558cee19e4511425399be0004670424191ea23dc0ef422385f2016c1804221968e2d2404cc5c50132284a10ecbcb03de2f3210ccbe917d6058e0b18a14842f2f6452d8bda842b2fdc0fc8bf882d72edc5da8b8b14aa2e3207ec0fd1741002e0058bb11742081c005821f04922ec40b58b6116e22e0c005824902d22ec40b58bb317322e6c5c58b8d16fe2dbc1298b5e840f2dd45298b7682d72e845ab8a4916b1002e12a816b04922dcc10f8b6504822d541138b45042e085410c821d0442081c0058ebb1d722b52005c00b15c5081e1038af08443088457d421d843a2c2210cc2191631085610a8b28842f088c59b416b8492087c0b4822704762e1c5c48b7716e22d845b18b5916a22cfc59882650436085c5888b13161a2c040b58afe84cb2c843248b1c84ab092410f8169173a2e7c5c58b8d04a22e0c5b88b6304a72d3c5a38a43169109465c68b8b16ea293c5bb424d849a2bf40f58afe849b085c580424996ce07c45b4421f82d209045a941698492093410f821b042e2c8c5928b1d16222c4c5868b0102d22bfa126c23b166509261138b408483090411d8223166909061138b4284772cac0018b2c844f2ce40f68b3a8447085410f8b26842b086410a8b168433087410c8b06843b088410e8af8844308841118eb91d6e2b4a111c00b15c108861038aee843f085410d8b14842b086410a8b048433087410c8af6843b087410f8eb71d6a2b4210fc00b15bd08761038aec8437085410b8b02842b086410a8af48433086410d8eb51d662b3a10dc00b15b908661038aea842f0854579821704323ac47578aca8433002c56c4217840e2b9a10ac215042e3acc7588acc842f002c56d421595d2081e5048ae48017281456b400980122a5c005420580122a54005420380122a4c005420180122a4400541ff80122a2c0054007801229d40054005800a28cc00341f9800a28c400341f1800a28bc0034003800a28b40034001800228ac00141ef800228a400141ed8002289c00141eb8002289400141e99416281c50f41e59412281450e41df940e282c50d41db940a282450c41d78016280c00441d38016280400441d1801627fc00441cf801627f400441cb801627ec00441c1919e002a0dfc8cd001506f640580068377201c00341b99006001a0dbc801000d06d63ef800283671f7400141b18fb6000a0d7c6c9000d06ae3628006832f1b0400341958d7a001a0c6c5e9000d062e2f180068313177c00341798b66000a0bbc5af000505d62d5800282e7167c00341718b2e001a0b7c579000505b62bb800282d715cc00141698ae2000a0b3c0070ade00120b2c0070ada00120aec0070ad600120abc0070ad200120a8c0070ace00120a1c0070aca001209fc0030ac6000209ec0030ac2000209dc0030abe000209cc0030aba000208ac0030ab60002089c0090aa2002a088c0090a9e002a087c5410011042e29f8008820f14f400441038a760022080c537001103a6290800881cf147c00440e589760022071c3fb001103861fc800881bf0fdc00440db8586001206cc2c10009035e15f800481a70af400240d18576001205dc2b9000902e615b8004816f0ad400240b585620012059c285000102c61418000815f0a0400040ad84ee0022055c177000902a60b98004814f05c4002409b82de001204bc16d000902160b5800480ff05a4002407d82ca001203dc13d000101e609c800080ef02ec002407581720012038c0b7000901be05a800480db02c4002406b815e0012034c0ad0009019e055800480cb02a4002406380f60002030c0710009017e037800480bb01b4002405b80d60012025c069000900ce033800480630194002402f80c60012016c061000900ae02f8004805300c40004027805e0002012c0270001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d005e002801b000d005600080170005004e00080150005004600080130005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xb0c142842b1d450a161428eaa85870b0c1ea842b1d410f561428ea886bf0d7c731842f1cb10d7e1af8e6c85830b04730842f1cad0b061af8e6a857f0afc2188de8857f0d446fb42bd857a10c46f342bd86a237d215bc2b70862378a15bc3511be10ad615a82b70852342a15bc4511a310ad621f8d26855f0abc15a84291a110ad62288d16855f10fc69242ad855a0abc2148d06855f114468a42ad887e348a146c28d055a10a468242ad88a2344a146c43f1a41094e129828d08b2333a146c45319b909f6160827d08b2333213ec45319b509e615f827908b2332a13cc45319b109de15e827708b2332213bc45319ad093612682b7018a2f84157424d980a302a110c221056a0ab41468bde8443301460441ef84fa108c1108279049a09dc22a41ed8b0e011c50641919b9e0f4c6e6418f831e064405483a6814307b405083d4828307bc0c2815b02811076509888d083902060f6808701010cde3de83368937258c2538a108833283c3878418817f07b405f80a101010fc6119814907e20faa209c1eb08250e8e0f683d482ab05541d14009801227e2184ca1513ba0c22178c49b00120f9c29685468347283431a8a9d05e1068650781a114b2068a05ec1f1017910ce2198a1489931b9c507437386e6284a263c0010fc50816102853881e703cc50644c583e217aa261c8531425028e2ed80a28517000414544c183fe235225fc1ef02810dd61ba8a1286ef0ddc509437b86f6284a200c1ff08010de61bc8a12897b07b404040ed81da283207bc0f7141903be0778a0c81e303c450640f581ea283225dc1eb006910d621a8a14887b10f450a443b8876285221cc4391429069e0d38a0e897306845074073800601ca0cec19d141d06960d28a0e84ff07bc3484007800e09fa18ac315142112de3718a0e896b1b9450744b38dbe283a258c20513e90c7618e8a1086270c4c50844ad9352285a249c9ad142d111e4d28a16888326bc50b42959356285a140c9a7142d08ee0048546840f11042238a20818b0a540628bbf17822edc5da816b040e03145df8bb50cde2eda103ca0d02462e845d28b9104762dd40658b76818b124c1408ba1040e0a045d084ad0926031411d8b9316f209f4211822104f2093422a8277161628dc58644ad85022e842498a0d171a2e44062823a840f2e2c5c88207047503165ba80c516ed0e266d183891b49067e0cf8a0e89570b6c17181da8953033c06681da894730dc3898c388943017c0f2445588aa2c7a140c281175110b62168e80893f10b473f449385022eaa110c2211695108e2118b5a80c3010c03082fa89230b24508448f9cb639742538a1488ff35441948d52883f07b41a4841e88ef321c3b78c8888e3368c4418da488df0be405d82fa88d30ba41e683bc88cf1ef42c6870688b71c840ee81e9000a079222cccc50f86330a22bcc95192e321c6448c7b14e631ca1dac3b5149a0efa21bca0d01de292c07643c38f7a1e0219bc6070f010c6624f8a10850f0c0451a82fc8507284416483e9080509ee43f887b14450946118822c84930f0c1f183be843f12740bf847a843b03f41c94219870a220c50942178b26085618c8a1082d310dc50a414b83d615ea07ec14b0d42283a06acd51066e354a005c21708ae085410c822717ce0874141827b001605a410f8249178e2ed45e48b7504a203f45bb8b75176e2ed45a38b4901aa183450640fd969e2d8c07e8b77176e18f45ac40fd96e22d7c5b78b85173203f45d6427b84f62dfc143816b17290a0e143816b05062e645d7800b1791115e6028c0e842f308c61084571822085c6094457844e2f8c15882b9054f30146064227854e115c1408baf044e0a0c5cd4457978a0a045d48ba117862edc52b8bb48503089c5cb8b9504a208ee10d8b7a844f086c13d8b8084370a0422b8459044e08ec22a821a88b308845a6445788462d7222acb1d0b262c6a229ccd1000e334a228cd0d000a343a21fca111a360b8468e44319bba231c6ef442f885e39444ba8e52885f283c728848d1ca510b673e83fb1cf510ae74e82051d3d0a1675280091d4d0a0e13d8b85050a108c10f8b6084f70a0c215822104f510ae2118b5e84432d1c1108a0d012a2d22214ca111a0233fc1548a1488472d5c2ed8b5888432ed45db86870d0207a220fc08b010110763f588588833161437344138bde16042bd44119c6211147194343921a2adc48741958dfa0654380433d86860cf40f2440f82b20e8a206ca17134a2af44d6440b8c0e10263de86588807284416281e5009e0c2a1ffc6e1141d0ff602a831287f726f450b43f98cba06241fbc66903d10fd60f081e303b50fce23e848114410fc6522821087df283c0bf8a0f029207140d243eb8466052410943e581e603e43ce8045141d0f8617681e5008203e21ecc503046e083a1eac1e301010ec611981e1028a084a1d7ca11118e0c720c4c65d031219621d3c2c505f50e964288a1286ab21e41aa886e874708cc116407f844a08ac03f8399846a07921cac09301dd0e4e1068a3f0421090e643824319110c3641f830c87231d1c3c143838f3a0e0a1c6c79d0f050e26445888703d10e0e2f887bd0f090c5e18b8a10870330f4629437f990e08e4644437d90f22a7c439437190b2284a1b5c879154221da1afce650402399a1aac18b06210d4e6ba8d8a86a3)) (q (ReplayFast.packedGroup 6 0x2c26f44d1891e15340f784d085870b0c26d435f85860d7a160c2c3058110c6161843089fb165427e44fb8b2a13ea15ec19105790afe0c88dcb057d12562ca8e0287db1654702426f8bee17e40ef423b8a2e12541f6826f0a5a08ea07bca0d023a00fc07b45d582be12fa2e9c2730f7a077c2ff87808ba328341e880328b9b28540b0822c8b970dfc64a45c992d225b4511441982ae16341fc43ff941e10642c2870f07fd171e2d484011441132650784c907ff2aa41ff45c5941a0f4401d80ee8b870aa443c45c1864e010417f449b893628522dec2cf05aa076a2ddca170e86276c22345b9976e19bc5da45b781fa1a7c10945b58e861eec3c0435583d21fbc1aa42b98a220ae40ef45b39c7a387c71245b19c6215fc71945af9c6238cc4a3894b060916b60f7848f0566128c1c045ab91be11022d4c323064a28821b7c2c505460c7204cc7ed06de02641d245a7812602541d245a5941a03c451f80f48b47023411a82128b43283402283dd0729167e3c287890c060cd22cec47f1ab5166e101849f069e16422ccc44f142916263ce809314190ae64dc87e91211002e24782b90b3230942cb858900151666126800a8b2f073460845959bf214d46fd448f97b203f45ed42c3891e28420f7c59503de07b41614595941e0b0c02481ee87bf0f7c50645919d360a122c4c2270189161e24b847a8b07128c609404d892e10ca01bc04d006e12ea2bfc94f129a07a2091cbb702462ed22bec3cd078115ee02a81bd807212ea0b8c65f02e219620dcc1b9037915e6335866d144515de54e83708aeb0a9414543df87be22ec5094573807a12ea2b8c6730ce2288a2b7c70b0d4e1c1a197c32f03c9020e04e80828adb1c2c0f4456b8bb60892110c9db0bb221ba10dcd971b5905ae10d816b044115a66ad85679a6235122b2ce31129e38ca019c0f3006603ba0e6cc37039a30e20b4ca1502d229e421d45639102173c43a45619c2238922afcc5f18cd157609581e485b30b7c16c81da8ab7027c05e4559986e1c6461c45578a3228520c5c879031621ba2aacbb7176a154e094812f03c9154613f81de8a9f366c6d84083810612f22a6cced052633ba290c0570a41152e1e683b682e712cc0b984b4843308640f2454987762a041db454798ce31ea0dec1bd10ed06ae48481ab122115163318a9f0cb9150e33385cf0cbd15063ce878c8a7f031c06481da85271fb41498a128a7b121402282f8845708a452e822a8a77052c0ef41338f2a1e32098c1330262288229cc18103b514de01c83948a67076c1fa85328a6b23e450b451f941a031c28f4533828e05ec25f41bb921e06ec484414183b60fd40a0453181322832297ca0f0392010c0d0452b87f60a02294c96f12cd144e16980c90a250e56506825b07291496133826d1441148e3d987910f09148601c80c902fa12ea28fca0d04b6021c077451d833a298c0cf41c5838a07240f243a3810e0e8a28dca0f04b6051c0cf4515942e26e446f82808a2700ec0c384ba8a23239447381de8a1f22cc1ef8a1289b3182c3c044d7811e03ca26ace0d1c410ade6ff8dd3056d134e6d48dbc89a30aec6cc44cf9afe3662266cd7f1b25132e6ab8d6c84ef09dc6a044af9a5a3502229cd2d1a8d10fe229843e88b732346504459991a329a22acc6318ed11466318c7c859b0b346294289851230ba217cc17185d10b61448c288857305c6144429885213646d544298576135c6ca42bb857613546c042bb851a134c6b7428d851a11646ac428d84ee11446a14277885209dc14682bb19e910a62148d2e84ef108c13b84d11971108e21184cf1945108e1ea84cd191d0f561ea84cb18f10f561ea845518c90f56166842f18a90b36159842b187d0ace14482b318550a261558289183100d6007800d03d60154166803485631c640ec845a84e71ef43018780829f09cc0a7429b895e0a6a09bc533026d0a5e29882968437086c158422184362e94110842317790aae10d82ab07aa2e9a1afc35f0859136e26d842c8a1b38bc720450b9c5a3902280ce2f1c7d13fe7168e3e89fb381c70d44fb9c0e386227ccdc9057d13de6d08db689eb367c6db44f39b4236d2278cd9f1b6913be6ba8d8c89db35346b144eb9a9e3592274c2b51a71094e656825289cf32bc12944e5990a3262271cc83193113866428c9a89bf316c637400b8016312a15cc00b18910ac65d282aa84370ac410d8b7c85632de45c942859d2a0a12153ce951d3103160628c32849b0314618400b818a002c61a4227849a306a062c4df054e0ae415880c5044e2f9226fc24d183d13761268c1c850b3a5c14242039d12080a216ce770859127e739849e86bf393c1af44db9c9a0d7a160ce4b058110c672482c0857f376c15f42bd9bb20af21a8cdd706a210c46f2435186a237ca26ccd9109af35f426acd6b09a7355422ccd3f08a310a469542b599fa0ad2157ccfb055d0ab667b82ac887f33cc1464429857610fc2288cf10852340a228c4511a2110fe21f8d1e84a73304129427d997e09f213cccbb04f1114e65b82768577134415d8453196a1164663445388a63352268cc9f099f322c266cc750997318422acc51085f30ec215cc2705670a2460a42ab97760882144c42308560acc1558bdd17720a22215cc05180d108e5d183d596f22e3a0f7cb0d03dd0b0e58581ee850b) (ReplayFast.packedGroup 6 0x188603a805f0c411b3e50a8e830a323a121a5cd670696359c4118d688697284c1a58d688d9b31340f38c4e8b9731cc63f85ca8d970f4435a46c98f7a167a363c043064e1842362c043074d1b0e2ee87848d8318347144539830614e235fc3f10d751af622d843e809307b40248a0e8d770e640f2809104251ae612d85a287770ef454283ba8d6f0fa406183b88d6b0fa406183bc858f077c16384c68c4f20ec418881f0c4e0ef2159c6b3174216e415942ab873208ba091c6b30556048a359cb7501962dda358c4951a91091e16282470b510aae2dc82aa8d5f054c098865c8d57025404984c28d530bcc431886502e11a9e07e8908878f0f8c1e383b8879f0f141e7455f8f2e1e0a19ecd51067a354a1bdc27919223292037c37300de0dea13cc4fd04f110fe27e843e84fb13f413e44e789fa139a129c4fd04a509de27e8276851b13f414644bb87f6110223bc7bd0e01033e1ee8a1280a7033c02984ba88af325422b84770abd1a961fd89bb041517d62fa859903c9121e24383428bdb16642f641af82e606bc25a432f9aa2354c06a832e86331c1c382859306320c4a351c7910f3e288a287c50f0a7904ce39d81328bdb17d42f64687811a03e2042c085087919de3a186868ab702342ad4551942621f433b404d809a285208ac11502761a5c3568550868f284416283468c0b28540b086048d4308dc1188a208d3f08cc0ac85e48937125c24d469b94220c7451d82148d332844252805906251a5650b883b088d1a4e246896f141d13f6659825f1961031627e80c50d2230b2062c0c518891a4661b8c3914d230922a8c5110aa11a3e1fd89b906ed19d633a867b03d117560f084070ba91a36049825b04161a2e5358208805f00bc01581a68d13237c29546878f721e0205bc0b5016e0de2342c0db01a60de2172ca0d03b614fc17242a185420a2a2caca0f0f2a1652341c9b30af503060c180c0817b17fc30181de80db07941cc809100cb01b42d9806501790736609842f141e310462181cd184a10aa339c2c90ce51a062f8878c8cff11c46d6467d941e1c2c34e84b48cf3024c10546778fd613e21e7c3cf144119ce1e483be8cab084452282128b9b284c1bc8a4506f513964dc83ec89c313942708c87191231fc5398c7289f720444af43ed942e0a0455a8440848317fc3018240857f0afc1f642ad857e13ea13cc279055909361268c4489fb031462343ed87da13f21a8c3ed1c2d0ad61a88da91b850abe157854d056a34ea253c2af1a6d12561578d3486a30d4424a42bd9b8e0af2131ca15094e284212fc25f141e098c3d48a0c8013260c00445ab93b6155c2e6457b8b56285a20cc15108310306060857a8a0f0fec28342db85b61952209c58f0825185e7188e330822185a13ac29304e910be26e842e89af135c50646719022203c0ef466b93b60a52332c405080e076a32cc73b0501195e4dc8a168cab10142ba46539b8a0af2328c5190881193e24582048c93283401d80f48c8f237c4dc84408c8b207c50b45fd8b520c021c5c3e90781032e06585fd141906460c884fa859b0acc1668381039a3092034c38b08e2284a032c06500d2083a321cdad0c7712546e083508c73008400b87850f061f0c559809f00fd18de01080170732027c1154635928e38ca2d9c06f00ee083a036c06d00e2083a2b6c70f0ad906be0d781e88ab7008400f80170732156a1c5cda3071636922c8c021003e15542dc8a0c8a1b38247088e2b0a1a0b0c1018591069e127c2d984308c67270c25843339aa635441998a1089a7134c15b46318f721e22316c8b1115118ae50781a714720692313c3c9142518963c08aa50f110b861708a108c43035c0f2461f98f63242091ca0d171a048a121c241101e131a004c7c9001108fe121823f1441156e176855a873308cc1cc461b941a011412d80ec817310cc05c843a8a6f28341e68a0d019214da304c69d12110b1e417883303bd081e14782c70ae904860ef83350c121e0208fc11f0242081c176461788962882309c263061d0aa61548a148c230bf453b82fa8c1f016c02f80ec80c311bc03081e48c1b0fb470a460b94ee0dda302ca15093210ca300ca15093210ea2fac44d142914c607e8906812b025429845ef941e12140cf45ed8afe000c0f245eb92162aa4488419f808a067a2f4c041074f0b2c1d345e78f86001a2f2c22d148e08a22f1c14704b6082a2f0c3dd0a79177e408880f06691776131820a865b011c19645d98f421e740768041141906d6048837682f305bc0da81788baf0f341a5854883bb03bc03680f083b330dc61c81d903ba07921fbc66707ed12e60cf80970971026e105809b041d12fe148830082a7047c0908a20828b05140a984be8b2b283c34f896f096504ce3de813285530aa4508412382d60aac0918ba08a970ba42a5457785ee29fc17f430f8c0e0c3a27cca130aee130a274c5fb0f0506460c884f8856f16540c882b686a306441a844dd891e137221fc54d087d0ab62a682ac855f153415744df8a9a13a2126c48f0499089e2478226851307bc2478288818b123c06242bb83de153424782bb1b2509de0f7848f0a9a09da1eac48f03de0f52146c1ef091e15341468d6c885b07bc247842c8847123c0f78422859b123c0f782cc8567123c0f782b28557123c0f782aa82d7123c0f7816a89b7))) (q (q (ReplayFast.packedGroup 6 0xa6c284829d029e285c1dc86070b6a25bc10f8a1502c20a4c3d781110226141c3d6822b044a08cc3e1814d0d851ebe50b89b9142a05843d9816904a208ac3da85e88f5b285c40f85190a2d17a611a82330bd108861f383e3118e127450b881f00ae26e43d583d105261ebc29387b70552088446f87ac8f6f127450b881f0612145a3d7c8c7142e26e424e8647142a058440f829312de1ebc50b89b9103e02bc184857a8f5f1ebc154830704421ecc0b482510f6a11ec17d88df030a01043d68909010e0e6413085b68f6b120423e83f3088a1a84073821d120d1ece50b881f0a32145a3d7c49d142e207c1848516824f049c09681e48f5b28540b085eb091e05a412884458896111451047ab942e079c1fa8295015e0c22345c5f5016b02d421a45dd8d1617723d4c53f0779191e06980b50f49145e3238a1685e3145c13682f08f4b28540b084388f431e742f88784830f14fc1e883c0830b061c0c2424f8f2a1e22125c24f0496079231ac6351c611e6e33888a88f330f9c1dc4065811a01923cbc0d1073117a62f483988f1f097c3ce80ee868f0aa41a3461f98ce187c13c421f890a087a2a4c42f09461d2a0d7c2a910dd02ee05a80bb0d35059e0ae81670d3a06bc4834185830a076a289c53f0a91015e02b85128f1b1cec3ca878b8f062a9c3c4427d992209f23b5c4950ed51e1e33780f88e9b17c43a6475982461d623bdc04507a203c23bccd5f09dd1dde34989088eb310bc3a5471f941e096c2f74285942234f423f875884f70bcc38f827a8407080c142415780d2134a0a8c15102ad1dd66d682bc8717030c1c5475d8f7a1d723b9c4a71a9113f631484e8836f06dc0f44181830213f2315c2d30c551dc639d879709d11dbe47381208e2f2edc33a8bb48e2b1c5438b8a228edb05ac215476b9a921da66af86f28ecf363c2664745808a0f4407746eb9c1213521eacd9d1b610cfe62f83d506fe1af219cc88110ed091e350833f0671091612382450b5117b6010854d813e01fa158c2b1186d139e71885ed1c65090e61b854d187104fe1a8850c827304e409e8242822b04fc3a28114855f139c157425384a60aba26fc4e709bd0a9e12984de8407080c15344ef8dd613ba3b2c6eb1b111bce3758d86849b093437940c5818a1bca13eccab04f91bbe62186ee87cb097c1f245858b0a283237fc6ff141d1a5634a8a168da314d4295414d81fa053203bc0770da102fe04380be88b72edc5da845b0aa90b566d88d8f1b35014e16a80528143022c05047618ec218ea319c8b90c651d8e0be817b03b5014e0be805288b3324422c433986720e623b0cdad0853363c6cb441981fa082a0abc15708310fe61e682e90a910fde1fb842907f10e061c084508ebb163c37e434f916217cc1a7421b84360af20e6c1cd0ddd1bd66ae86f48e531ee431245738b7a15ca2b4c5690e511cde5db8bb50e6e155221fc75d087d116e0028674834f069c199c0fd121108fe199843f047e116a3afc3511c511d76397845a8eb734a45088d3d08fe1bda3accd450e711d5e3dd875581961e023a9c0cb0f01094613382508ea332a413e474f9c6217d4719474d8e621e5c3c346e9808a1ba23a5cc410ddd1d064b08ac312b91cfe34988df12c51cf619084be89cb285c46f84e485630ac461c47399ab61bd239bc1f90ce90ce619c86a08e6b10ac1c047338e861892106c20d14b2083a2dfc38118d113162df84c48e5f0e0422a472d9a663512395cd5b0e531bd46c1459d8b3a1bd238dc48b14411c660a482c48e2730dc61c81d903e21532388c7b90c491c366cb86428e1726e44d84279994a09e22fec2c90bf91c262b486f48e0b0c0451c82fe8847108c21f47038bb60d32380ce310dc638ca37fc70b0d3a12da294c8df0a511576092855c899702f43de83c3155e1e1213bc27708fe132a37bc4af09951ba61e882f88cb3285c4df86588d9f1cec3c14669813e07922c2c5850cd2068a366c23704620f3c37446ad8e8a09fe356827e8d67283c4b7867c8cc70fdc0d145d5984a17522b4cd3d142234a423f85688bab10b42ea459b8582166a2eac3810b060ada2cecd3d142234cc6a2859c8a9b1c6439081e889fb051c2ea449f8fd213e2247c557088102a6162825f0f3a02a220cc3f708321634214ca9f0cc50d3e338834b918622a206fc3cf14420c0406f83c0859b127c1a742b78d9a1acc16641ef86961acc36684fd056e15340f7848f085236f2286c6cf0a1916b636686b30b59132e1a584ca89df0d2c277435386960d4a144c6b305110aee1a586b30d9a13f415d42778d661b3413b43d58d661b341ea442d8d6610b2211c6b30d9a108a0b5c6b302d50e06366838089b71b3426d400b8d9a002c62d8c7089a30d2c36686b309fa1342101c6cf04050d3e367834e8deb0d2c6b846f38d9a3162377c6cd18ad1bae1a58d728dd30c0411180d907311b9e2c786fc8dcb0edc52883be8bfb0f3c2fe403583b612a401e803480a700f4029462b87a214f2146c6cd06961acc69e828c8b371b3c1af859a8153283c0a4862b01520842371c5f503e215fa370c4b7037615b223bc58d0e4211da352c6db0d491b7e4b7895e833f1a4c4b7819f141d1b6e4dc809314251b662fa84348daf285c413851488b3116413c46d58d26257a369ca7b05ed1a5614a8ac50d291b4606d80ab03c9) (ReplayFast.packedGroup 6 0x101c202853e83db285c413828083b30f341c541a7941e072401f81a683470fd41cc863c832f0f5c1ef418783b2128c507417383b60fd40af822c82ab1d0c223414f802e006c00e82828203032c3c240eb855210ca073c2c10dd638e2025c2dd0095034e3de854081671af43ad84cc80ef206c1a54063942e0a0422081e70b55012e03b822100c6285c4dc80d30a6a039c1f6828103ce11042ab8a1502c2094417889d5139601dc2f8879d0d1602cc24e85ab02aa08d411b82c501d6068c025879d0be216140d186670af215fc4b885eb06861fac34e84c4809715e421a820105460f3c1cc83010aee014422f804b038503ae0f682fd0aee0f141f9406380ee088450b89b901a614d407383ed142a1014203805703b614fc1e8828103ce11042ab816104a20bc405985ab02aa089411a823700c60b14143845d07e60f8c1e040e7903e285a06dc7bb0e860d5a069ca17093a01dc06980db01ce145c4ea89cb142a0a8c2f8866302c21e743458515052e08843a387490fd21fac2d581df046a0e642c0805103461314323857912e2065a073c0db142e1274184851681b7207c50b40d381ce040450a82f107a201dc059849d046208d411b823307320b1415187a501b60a1c2bb83f301d6034a073ca1711be285c4dc80e700ee17c43318441044216aa080c3d101661702073c81f142d029e19a828080ef029c23a807681bf283412d8744814f127450b881f142a058406f8a15014e0a8c50b89b9103e0ccc50683d1016617041cc862b0d02127402b85ff00ee149c178816108360944073846300ed039e17c85fd0f1a07b40738449043a019412f896f0965037e21d85190a2d029e24e8a17103e0c2428b407782e6230c5068307142e26e440f8333142a0584059849d07a2015c178814f0a6a101c20286590882123c1fa81db0a7e094434085c100ee0f442e08087142a0bc40b0849d07d20f8c1cf80810106176c0c383d10b821a042fa81ff050e1b3416280a708920e4c109810101bd061e21a82a905460c6c1cc81e50b5607e43e186a880ef061c031822b044a08d411b823307321f0c16282a3050e0c7c21a848107e6164c03b821e829f285c4dc881f142a283402b83d102e60c1c24e85ff0a46230c50b89b9103e0ccc50a81610166127428a85170e8e1d2428c83090b821e6c30080b90552053c1cc8847053a08aa10fc6af080107fe24083f3090e1a84073821c830f0b6c0c34173942e26e440f8333142a058450680b307a2015c17881730a6a101c202848f08f60fd429f81db04a20f1c031822b046a08dc11983f3058a0a1a0b9ca0d07a2285c4dc881f06662854178805702c202cc24e896f043e17fc0b98a171372207c1998a0d060e02cc1f1851307c625bc24e8a171372207c50a8a0d00ae17fc17883d102c2145c46f85190612094430080b9054a111404380c70ba217a41db41738772031c28b88df0a32272c4ea830904a218041528445028207fc07e83430b8205ca289c49d142e26e440f8a1500ae17fc178825f04c21e143e18a17103e145c2d586810d4111ee16d8512888b06140a0847b01fa120422283428bff285c0f383f5052a0a941844307942e26e440f8333142a0584059849d0196180c30385ff078e14441e8805705e21964140848f07720edc0f3833504a200043f485eb060e101c0ed8063045608d411b823307e60b1418180410c820792183ca170a220a040f38a15091e058424e896f0c0a18043da8307050d19062fa86408d870d4c278468b92e618ca340c47d064a0a1a122c321064e0912335c2a306420c7a320c2a3086918f604e822a83732edc38b86410c7a06e2331c1e70f7a1e02302ca170c0a0c2424782950e921442323c17f038a070a2a4c0c103b5092e29f83b682e71b8c4a386a302e50916125824486b315241ac81228bbb097c2ee45e98732018c1154509941a17c43ce81970989141e0a284e585460792262ca0d0f3a198a059c2dd01650d661c18b8c80cb0e6403281e484df1e7413743578f3a1a02199ca170e8619aa14ec5db10ed0a6e1cc812d0d4102ce0598383141909be137878281a70f8c20040b581a602d214bca17141a08842f8879d0b0a28540b089b9103e14540f38743052e155c4cd85ab02d208942f582390bb615fc440866709890a5e50b881f0a2d08863e187a083ef0e640fb85d08227014418b411187320baa059ca15022214d450b89b90166101c29f805703b60f4440f83f50b7611042478087142a14d414985eb02c2127423a8461029a044c2d5822b0b6e1f0c031825f076e181c3c24113846a08cc1d380410d160e62088ca17103e044439d85148223285c4dc80570526127408880c70226050407e814d92de237c4844113942e207c05783090a2d044650a81610526044430388c30a46044c50b881f0a32145a089c14f02d104460898111093a285c40f805713721eac1108647142a0f441de836304ea0a5c1ac835700c6053423184e50bd208aa0a7ca171372207c28a851711be1d1c3a489cb13aa17ac3cd894705e9053650b881f0a32145a089c49d142e207c05783090a2d044650b89b900ae0a4c4b78111018e044c50b881f093a02bc18485168227050446f83328223127450b881f00ae26e43d582210c8e285417883d1078202c41b18275052e0d641ab8011010e018c24e864704ea)) (q (ReplayFast.packedGroup 6 0x16163d18632825f04bc07645578da614822a6c2e903691526282864e8a47284416284a502260c4228dc3210a351486349845705f112c64b687a3116a26d4258451d92f225a44b144bf85221c12224c4bf142d0dd61ba8da488870c84193806c82a7363c2388d971b6236b4329863b057e04fa08fc11f088611240a9451b85220bfa28cc1e7066d09961328a0e8a1300840118a1105960b1415184970d35141e149862a89f3207c2eb8a12849f1cc412744cb85921e6225fc8df097d13161c4800300dd12fe4dd8300895317e42fb851088f70fec249436f898613e404a80ee86230dbc0f24143812a024c36d86ab02860c4222fc067045510e631d84338ece36ba20cc81f11be1c2a204c25f0f09052e091814a856f16b415b8a0e86d3146450a415d85260be20a1ca1302860574179881f098509361268c37018a089c6098c1114ce30e2099c3690265068e00981a283f7142450741f783f607da1a7c81b069d0fde2198a0c815728540ac85e5015605a20b3c167141d01fe010807e81a717c406943c18ef628321dfc74514190d2e242873e8603285c2498abf05010b7e4d78a16857b0b7c290421f8f4e1a2a05fc1e3017d030617180c0827320f409c406f80de368a048c5b30122087a138c01d002e061a134c023003e061a132c0450a3508963e187bb0449092602380ee845f0fec4dd86db0bc500c618e80310625088e34f814f0a9a0a0a10cc51d141d07ae15e8dad1b5e11c46bd84cc836b1524509415582aa285a098c811101e285c19a8130832b19fc15e418983f20e220a6c26312c5052e2ea83c0814f029c50b413385260d9c20c890882631ef43aa410d9426024c1b983770136034403241099c6e39bc2cd40fb942a10f4530843881c70b7422f40a99426024c1b9807991be0f12037cda500d2086202ac52d07ce0efa024c8df103e284c1e48abf107620dc02487bd0e8e167c3c0862504be032c506852304ca124c2e287450b2a0fec1b985dd05220a3c0fb83f5041d012602a8e4305a601bc2318693090a11f424088311076207c50983c9077e231c50788371072077c2c788df0706180c3de81330ba61e140c4865d03ce265412f858907b201e4506804901da28441f3813080f3284412483e70d4216dc370406f906e132c037823300aa20dc41c81df0b1e07ac46f88311c860b4c40f8a13079220ec30187bd0ba61e140f3899504be0fc4507896f0706162450683b10b6e24240dd829305f2012425b856d1422062446384690a7e131450a406f903e20ec50983c91c860b4c2c288371072077c0f5805504e22afc037828f07ea284403c828f0526390c1e483fb0152005c14e83a7141e01041c18a0c815307ac1fa858f11be0f2472186030f7a1e1412f86bb01fa24240a68955141e052c0a3804905ca18742a240798c061ef43c2825f00da005c14e83a7141e0104054406f94260f2472182d30b0a088c18082f90b9a07940718621009206d4037806b14220f24192850507f6079404881f10732077c2c788df1c86180c3de83c50a761e140f3895512b2097c35d80fd037601e40ca8a150a4a0baa03cc3f70c3601e450740a98706283204bc58f0c06102203cc56d096d015655f88df00aa1cec4dd849280ab155c506805500f20fa4508407984be155c5068e4305a620ec40f8a13079211ec3de878480ab01540f387bd0c4901562ab8a0d1062390c169883b103e284c1e486e504e20d2c721846d08c6149c29682d314260f241d08055048e284418b804f097e0e6202ac3a11c8611b4293852d05a601e41d08e4308f211b423a8091148a0154108407987b2084c50880971422390c03c84a9098a285204bc09704d204340544097942208bc07d8109013e0c5c2d4809705890d2e31383e9142102a62d48316812f025c0034055819a390c1698a1100aa0d2c50880cb0f8604343c280a9062d0d2e1178a1502120d2c0a783130a0e12a202aca1100f201f416280548b0b284c14884bf0aff035c2e645579062390c169883b103e284c22f8a1084e320c43a18711141a20dc3dc878904be1e043a9881f142620ec2ab85d3048209c407e827e8aaf20dc3a183c3022a02f22a4c28f06e5150607e868c8a471b6c249451381fa0822102c52704090e1e08d84d684e3390c13884790bdd06d65098503070e06d2262c28f05b512ce2428610890f1e14557878088f7032c2fd83bc88bf0f3435a43df87be285a22ec1e70e760faa22bc96f008a283a222c0cb0bf61682110ca11094a01641108698886714fc2e281da87ff237c36f43f3941e1e741ff43ed942e20c41efc333158a16ea0f6c9b903d90c46304831112210916162824507af024410643cf9b3a13dc0c884ff0586080c16684311c7638a43068653078f10a46d943c587f6124a1e0cc25141e30442518734810b02142194375910a22245114287942202ec19082868697284424b82a5062507be15d84d303de0d0e2388d7a86832834020811d01e10cee6d7863a863f09ac2d5429f85220c0a02ac69b062e013c02a81e5053e076a03fc01700d601fa184c69f080502664588098848f08cc11a824706760d040f2430794221a7c17ec1e5058a0a8c34d429d890a005c00d86c4852f096c33c423789561522116c25b073201940a48392844329ec18a421f9426182c1ba420198ce172c640845683ff) (q (ReplayFast.packedGroup 6 0xa9c15784950ef2284c23884f307a2096c0ee82630efe1df42cf883706fe31cc0f3839903ca061c0a4821107f60dbc247887d060e1cdc5d082890e96319c63d837b0e12360c0a9413d942211fc3a1873b18be2e3426e80c50ba2136c1538c9d0ea20abc69484951a7a1ac43bc86071b720dfc6398c110246319c63d837b0e1212f413c813d04821dfc3be859f106e28542478a0f12c6098c508895f036206cc1708167054600141908215075e164c19c826f086a113448841678e861dfc3038a0d0efa167c41b824112be0b84508813d01aa1cec1cc847f193a317c5c684dd018a17443a88d291a7a1ac41bf8c731822048c6338c7b06f61c2425e84db054e0abc24a877908e213cc0d886030e921d1c0f38e4302a6360c6c28d790eb61af415c8167122208740dc836508aa1b2c5d042799af6360c6c78e43078e39ba137c16302c209ba035c26d00d614941f185c682a736746dc8e6f02a509be2b68706827b284423f8c9d0e861cec62f8b8d09ba03142e887511a5234f4358837f18e630440918c6718f60dec38484bd09b60a9c15784950ef2181c7218e6f06fe317c5c68c110246319c63d837b0e1236e44dc8d7b1b06363c1e340d58c0e36e464e877d0efe032c3a1873b18be136c153837f18e6390c00180170036007413880d5184a09342e88751055e17c45068b8d0aaa1374616874b18ce31ec1bd84a71a520cf402083d11a62169432e811d00be1de45d0859f048210b441b84910e5e284469e87090b820bec35e84bd05261a4c704875b1b0a363c6ce8d9709ee36cc0c88653034e304409e41a7941a0b6406f8a130db61aac0d582f2827f0854540831481ab17c450680410efe1df43a180cb0c0e2844506859f106e0004120873b18be2e3426e80c50ba2136c1538c9d0ea20abc2fc801d0036155406a8d3d04e2000c6dc837f18e6390c694832707a20b2435885a50b820bec3bc8e09023a0a4c3498ba10512363c3a58c6718f60dec38484bd1b3613dc0c8813f0286037c60884550d7a1bdc6c28d971b66194c09e413f941a283c12d860501be1d8c36d81a6827b04f44dc8e6f04f104f600d8167098a36b431d8e6f027d04ee09d813d0e9209ba1a5c34b0c210b6650683cd07290056508801500260b642c443cf8f861e12091c1230e961bbc348842a878f38246cd84f70322387c6cb83c7079e194c7188e330aca04fc2cc8698816f1a1405b84348d3318ec2628dac8d2b2e842dc842c8d171d2c2cb816a8b971cbc2cb84548a1b1014152804c8957285424b80fa8673173c19c427b90fe1c5413d43fd942212ac1fe81da84f3093c0628e091af631cc0b5842f08aa172c63d82790ea21dcc69887691a8a366c39c84f71b0606441e386530c1a143431d84330dee0dfc35e464788561cba24cc4990c8d1a1e639837f0d0331ec13e416b82d61d2c37786910ed919fe1278c2d0dde17a4609876c890f283c60884a30eb1094e26d82528123284c3c08785090e079c12f80908513093c14446679ac21bca331cd610ec913be6b084ee897b357c3b244a7894e12f232ec4a71a95125624a84bc8c7f12546a54279992609e2126c24d18d5175e1268c6c8017093400540c5818a31aa228c0c500150ade15b845088ab0adc22a442f856e31a2091c123085d137609184dc82d705ac21742c7858e077a188c3111421068e00b81a2836b0b240da45b3803e175a0f6c1ed142d16b64dc85b2870f0e1c50644f991be16b2066c83109f1028606680a08bcb164c3e181170cb9102606584088adf18fc2b7425389c2179412942a798e60dfc271424f82d613720e6cc9d054e19fc00586630cce13846358c5f0f761d345c68123049e073233fc0c5044e13746098123171a1ef42f8879d0f091746639837f0ba119e608d808f01f1199e639800b06fe138a331c00b18da1382330c2ed01f1196633889668c9f1e5436740a18692028231bc6370a45190646388a107730f4416983b8845f1b6c11780cf03b5178e04985e28c7b133c33f45418a82283a29ec53d141d18ce149862a8c5b285c40f89db05bd187616e852d0f3110ce6bd84cf0865163e2c7860b8f7a1512304cc37187209c43908700895f20ec50b438b8dea34f425741b587a20e2a067c0cf03691816506808701bd0f2e1a4865714250816282825d079608121f5c25b07d50d5e3a387bd06ad0f6604983d88c031d1c1e145ff83ce032c1e145fd81961e022fccd3d142211fc276418f831e06722fbc11d007e03e21d2ca1313720e922fac3d105921ada2c4ca1107d21622283c11b0d0d0e9628383a48bd7011424283d105a611ba2f4cc2509460f4a2f2c2010ea1175e00b802100d9052e0a5845489d71e4c3d18a2280fb0fec4dd89b914260e64036807d04211196170869308ca257a018c03103c906260c4806e86eb0dd46d1424b879a092a25ec4eb1a7a3522215c123085512ee40d862c87a730b43a542d1903e123a145c2d105150dc6049820f09750dbe1b883d306dd022604484bc8bab0da441d86948ba7141c26142c78fde1f9c16345d198fe32522dbcc3718721c743918a228847317c1bf842289271d0c24945b387f61b6c1b945ad92de258a112c65d0cc2176c112453181fa14c4562890c8b3703f414989088aaf115c34985568b2b0fc4242829d0e7a07922c4ca11054a1a6224fc49f03bd) (ReplayFast.packedGroup 6 0x389470886431b2e1d6c6c24035814200d205bc8c308161cf42ed82aa81171ef450685f11c1211245c584dd18be031418185d1142e104c5078c9d0ea2304c091825306fe31cc6338c7b06f6129c169817f090a237c50a8181040a0c5417884970b2e11fc1e48e1f04d6099c0d68ba1056605440d0816503121c0401e8d3307ea076c174865d03621e1412f81a507de022c50b88df10621cf42ca806d03460fec247408b9b7213fc04589b9091e1cf409a408b811628540b0820d079607f4247822b016e138a27fca17103e01246bd84ff1a7a3512209c38314190df6338837d0826152a181ca170562283209ac1e5026a068c1b685030606076a06dc0db142d0f2e1fd83cb041b022c0f1820c860b0c1445688a88d8b285c41b88e505bd1aee69e82588b2f0a3c2cb4289851204f235ac31503c91abe6c1870d0a0119a650b86af088d18b621c85018ca60afc70485008ae70fec09a45019c2215cc33482c31c3e14022afca17137218b2254ca1713761cec18084a90abd1abe56282948b2f0d1416d443586e610a40c886530d82142c21a859686a31d7c1a844ff8ed213fa1a1c643068610e2271c09d03c910e62678438885310a427143739b1e1382106c20d06ee1e5c1b9456b8b2615122a1c86310ca0d321bec8c30a850c6e18d856b06f91a165c58ba10d0a172a350c7491072111a34ec7470f0504fe0288327027d1a6600b801b0a450bf617e8a108cf7061c21f41c9864e010c0e4438198be0e0433d469583ce0e322efc5df066d0e463ce85fb072219c2183c0ad0c720c1a241c0c50905069612f879d03490c0e01e85a90605173e2e7834c8d2322f446085fb060a13ac3d8878482cf34cc0b34647984a191a33fcb8b0cfe2832345c83111860cdc30087490f351a165c5869514191a061bf8c9d06f519fe5d085b9029519ee1bf827c8ceb387c23886430ebe382428584350b2d19ae09e8c6718f632741bd4647941e304425186468ab310ac1c18c128843237c33540e79c26039a084ce3b0211039e70f850b1c4a38f41af820301ce0b32158c7430e5105961bf8c7318be2e2c506843f0d7a156422a82b102ca10822c1c72f0b0611522dece130ae50d461a885bc8cd725bc4b146698a16387a2ccc6c10b3104f626e813c8b3338ec7088e250211140671282031c7a1402084c50d0211055e19d8e111c4a38f41af8203059a0b0471b84d502ae1d3a27fc4f30e72064427f8d8305860f542cc446588ca0bda004c9d50011166610186530b31165e16185968ccf0b34101456b86d215aa218ce43086118d633d81888acb0e1431a444f899a0ad221ace1f142a38ec71e8e311c661594712844f0869183627f8d9705861dd4306465b9b1e196a31fc4f307aa0ab431f45bd858616f22cbc50104050a260b5859705111666360859889eb384427a465b89c2365c0c884db0c7f13fc32982c30c1b1b042dec2030b3338ec280c43105990ad66d682b489ab135471c435186a214022b9c3511c551436306850089eb183471544e39b3a36ca270cd9b09e9136e6cd8db288a31144271448388a21382005c00b09c110ee26d84e0858739bc161435f9cde0d7a166ce6f059908be1fd89b9045d10be1b486d8856f00342b9427b90f609ea0d3c011034d01661648058834700340d142a18a1a285211ec23d056d0816241820484b31664508423d824610ba0d7c1af0875071e2de82a0824b071c12c8267024a08f2144c2890e9518d644387368ae30d4c279452587121c9429241af86d206bc07d429f86420a7a25fc3c9097d0a9e182879a84f3002c15342558c6a09e412a857082a7054c331463d858a07240f2463b8dc6242a30fca0d07a20a3c1724239991208e464345ed802e006c0dc4449942e1cec22445719c6238cc31a85b1129615c2134c26908b508f611e80068b8f0e2c6c145bf985a1a2a2ddc73b142d16ae6bd87688b3f1ce433145258a4a0e222ccc7730865162669881668a970b1c0f4452f8b7e0e02229c45307151496393837489ef319c34044c58f1a285a0b3c65d02cd130e23f876a897b0e642d5445f802e17b2226c81f136110fe639837f087d10d634c8e10886711fc3b4440f86fe187a1ebc37f06f50cf619e863a878f1e542ee43af8042007c00b825f0f2a1e740328a0c80e301c422f41c98392014403943959a6218fa1b2cd3308a50cf631e843285631154397859105610166252805907d219aa150c1db05d20a82197c66905550c56507817f090a14ba13cce31129638ca137ca1706620f7a108c47f142106e61978a108367285c41b85ba8363054c27741a7818e152a09ec1230bd2304a09bc117062502b62f880ac826b08d41eb40d5984a19fa056c743141a0f4406a877d0efe032c0f3859f0482000441b813d0d2628540d381b104b6011416c80df0782077404a87e913722844261848f0592155c43e82fb08de09d419182c5053207e4207869f026e19d40568134836325bc50741a7942616844b78a0e82cf199c0a9cd3d1a8904f63bf877d0b3e090406a86071c86257c4b182e1036204f4506804501960b64509825b0782098c508877f0efa167c41b8a1502a60c841518215075e1a6c0d38593137219ec1b7865b10ca0b7a0a9ca15193a1d0c39d8c5f171a137406285d10ea234a469e86b1142211fc506804501960b646bc876909b6))))) (q (q (q (ReplayFast.packedGroup 6 0xccc5c584dd18be03142e88ba1141a16e41448c670d0e120c15785f906a6284423f8d3d1a521ac43b484f318e631ec1bf8e1f193a0e0c1bd8c130e120acc6c1816507aa1d6c32984cf057e190c3af80e709a6363c2664035942e005450989b9103e0ccc5068551142a237c28a8491091e079c34f8053142a285c00a8a13103e112428a81e713720ccc46f848f09220dfc6398d7918be2e2c50883e9006a360c3848049027a319c63d8c9d06f500d601a8a170892005450989b9103e0ccc28a87470e92145c4e580431b7235e469e8a1108fe2e2c26e8c5f018a17442418d2909be13b41a98e4308e232743a886b10ed213cc1ea85010c86363c6cb4053941e0fcc3ce896f0d6607a4508814f03e20fa424d831080931a7c31b40438086283201aca15029e34f450b80151426207c224851503ce26e4199851713961d243a3837f1716137462f80c50ba231cc506855108e235e42418509193a0e643898751063e00d415785f90cd616741a982591b0613cc1ea80431b72194c15f8e1f0eb6133c321875f01ce134c6c784cc8087237c40f88b1096217ec3cd869112d2069201acc25142e112450989b9103e32741998a0d18be2e2c2ac843e802b2e2c26e844918be120c0628a15142e283401a8e4311be12440218015141e121c1f9879d09f20ffc1008c670d66098c5088d3d029e0e2423f83e9009231cc343837f18f60abc2fc8c9d02760e441bd8d291b721c243b98d3102a61de40298d7b103e26e428a82d103ce0c1a029c3731b0610a428086431b1e365a00ac043006a285c22488df0922390c5c584dd18be120c0628e1f142a284469e814f08fe0fa40248c730ba20dfc0508c9d0ea20abc2fc8d290d621de402981e7015a0054612813d18ce31ec1bd87091a62054c1b980b7142e014c3a38749006a02b446f8a0d106212c428e86710e82260c04583c9006a285c46f84911422010c1f48049142a014c3a387490ce2257c349873d0e82260c28e8a0d096220c405681e70f861ec4111806d091e26cc348408b8f0a1e4c069806d0116145a069c035142e112446f8491142234f402183e9009231cc50a8b8b09ba317c06285d1193a1d4424182af0bf2014c3a387490ce21d044c1851d141a12c4418847f1a521ac43bc837f0142005409e8c6718f60dec698870902a60dcc0568e431c3e1e4c03683750b5e382409a40b79b7202dc238881f1372145c16889d513961a7c6c7854f0ca60afc33a8d971b0a1d6c0698a1107d2317c5c58a0d0f3a1e4c3d18c13085610fc61c85b704f619b445f88b709820ca418584bf022e088a069c639058a034a05bc3731af6360c2148501016e007c3a78e090cb5034e25f81e4816f01bc3b0408b93961a4200ac26b0029014e50687bd0c49005650883e902c2014c00a822101161094299408b829e28440298059002a0e640b94049942e1ee43a183df0bfa189a021ca17089200d446f8e431716137462f8483018a28345d085b90be21ef414481510402319c5088d3d08fe34a40248a0d089200d46948a1108fe34f462f8b8b174216e41448c6709ba031410085f10f7a054450b84911c86120c70f80b718e61a1c1bf8c7b055e17e435887790086309433f84590e1234c40a98373193a18041e187850d7a1d243c986f71b0a10a404580d3141a285c1c18c13193a11246948a1108fe34f42dc8ba111be390c62f8e1f171609c436384d11c12123421a895f0bbe36e2069c7010312034c2f88a1711be1474461800900d9034e6dc8e090c7d012626f8a0f182213b43ce84a309f2034c1ab80db056608f4359838112f2260c3a48c730b060e241be86b106fe11646dc87791b1e1c2469884f102a6153c02485010c86365c6c18d851af61d6c28b821f0846272c61285790df6151209acd7b1b06363c21482ad0c19010e5068449006a284423f8b8b09ba317c0628ba10b720a24100848318ce285c24880b70d0e0abc2fc8d3d1a521ac43bc8c7318f60dfc2f887bd02a2390c70f80430e02062464e83830c020f0c1bd8c130e921c2469882b302ca054c37b83731b0a363c2148d970eea0afc1a88643056a36e4266834f1af5010e50680170036007419380430c7a19bc2a286fb069502de1588a16806b00d45084049942e207c0248d7b0d5d01b650b84b100da1e6a045ca17103e20c46bd8db90c5901b64568a2306561a0a01aca0d006a0e0c5074035942a165c0c0806d014200d2036c30308922e2c26e8c5f018a1744045813d18ce1a1c24182af184a02dc609842b18e631ec34084a70f7a28342f8848505a60f2470f8ba102a204d40c48701035a32740b28d330cba06c40fe81e70f7a17c43c2825f07e2285c3a387491062230c39e806d07f6237c004857b13961ef42f887850f461e4c34588ad144617240d241fd9b723824694845302a6363c1b9854f0322194c36081091c4a38443218d970eb636120d6ca0d0be20f0a01ac539006906964bc8658826b121416986c6816f0e0c506408b88920c0c2098315141a28542cb8a0f02fe060401a85f10f7a054438081891716137462f80c50ba232743a8837f18e6304c0918c6718f60dec5d082b302ca34cc32e8253094e06c424282d30792387c04583c303ce04d450b88df02c220c405b873d0b260e6424c857300c504d66dc8e09050a363c0a984f10a9e064432986c10212) (ReplayFast.packedGroup 6 0x19a40f684d910ca14440d4817506da143c42d40f1812e26e450a801504b618cc0618095007207640d488650af5026600a862b008a02641e040bb942a06040608015017e0e045088497046e02ec16d40c18756025c00a80c3012a00e412d89b90c6603040d488650af5025e5098097075603060ec8a14812f025c1f48a10812f0054061825b14260f3404985f7040a02541c0857d0a5a03043b88265012e03ca060ca13002a030c12d83cd012617dc060845d01e2011433c40f18bd60792060c01504b6284c04980c3079a17dc06083fb01a21a340a480f103c9030604a88df0501025e39d89bb036a284204ac831142d00e650b80c1040e1d1c01c889d012e0c3201cc015142e081c39d825b053e117404a80390292079c119839307f6174c0fc874901821ef43038633074a226444a809702e2197c19a8511031a06dc263429f802a285c103873b04b6079c0608a110f7a181c46180970cbe0cd424283d1008a00041d3808d0d7204a419442958eda10b46098383171900e61038015142e1cec0f3825b079a030450887bd0c0e0e0446180970cbe0cd401c8001142a060417481db0a7e020c2ca42078f7a181c3c041fb83ce1d0c34f41b586020a5450a853506d203d2060c1b5072e285c00a80c3008a030407881e70e761ae452c850681e3030c02280f1023613a42d240f184be141a060c015036a0eac1cb80c3070203c42d084a91422096c04985f7008a121450b883101820a7c1f0839902920fc422e820907ea1b441038a1481e300540da83ab017e096c02285270a5a0e5c50b88310186284c4dc8a150302284406081fb046e199414584ab023e03c404cc09901f106d65088a1503b200540618a17142a06041c581b50c0a08dc058862a87170054509825b018626e441886330352220c2ad88b1074a169c27e845d0bd60a0a0ecc1810702005450880c103b106f60c180c903790e0616e8a1086fb03e433780ee86ef0f3401cc0c90072096c04987870a6d01960328a171062079c00a8669142a0da40b08a11057a0a841fa417f84b605fc1bb81490bdd0dde2f586b4835301141b74065802a112412d8a17106206a400b801f004201941fd8377142228540b08181002a0af40ed82a111be123a0d4ca15035217ac00a41a9835228441be838f05390df6508801b05ba148a0d4c01503ca05240d4437791be0ccc247804886e70a840ed436b873e0e3c04080ef01f2176c337834c838b005c00f802100c906a602285eb0892096c242817f0352071428c85a286bf34f45088d7b142634a435887690512368c03783670b8108664b7821886af069470f4353942626e42a840d18d1e03442d643518a360a44190846481d3284c281820f01d20dda1a3c831142d062e0f88347031508e611c837a80a72e84029427384e6285a198ca17107e1d2422341fd86fe31cc62f824f018a17440fe427393b6124a101c7b90e86080c3128a0c840711243a1809313b6080c1398241088e276c198847b0d5a0d44119851286a3097c318434f8d2625bc22b818e869734a423f81cd09d903660b58c25094603621a0c6531b2e0afc32181a4865b097c3c442038f721e020fec16b09ed06963af850b034a07f4101432b9162169a194c1470a7e03e2097c623025d0866507825b0d26115c10c41238246151c62f844883bb0f040ee84a0832f030c283412f807e04ba07bc11d007e096c07b85a5032e169a183c6250eae16820ceca0f090a01140ce413d860e04f2132c08d023603ca030ca0f04b601142428265097201840d0431b81860f34079431588560c1e3d08b8c831f283c17d82c5029212e40c78212860b024c1308505041d0c0e39682d685e334f412c42d788fe167a169c47f02c90b361b185e085131b0c14442c38b6e1c4c455841c85831cb415bc47f0e550ad646185f3097507f616682b503f9076617481d8850b097c06d40f5823e03d20b4c59f0312092414240f5942a05a4255815909c9023e04784d701ea097c196426984aa173c2d8423f871e0d02030c2d700c103663b682b080b7016c18b403181b200c2106cba101a9052e2cf823f0295014e2168ba10e5e09a402941fb854a08da0d8c1b10a1608340fd8202856b38242b041fb859a07ec70484d48017093400542b3843e175a158c52f07ad07ae6c781ea8493153c2148471049107ae09a84291b2e07aa155cc7306fe1142144c54f050b064432981c684f70db46bd427786ca171a0a9c47102a5071e360850d034a071c333426389a6034c266425d8c12034a124cd7b0e5508f644188768313363c0c44223839e075c182422187b609742a441a7801a069a10fc0d5049e16fa106ce3d06bd07f671e843083f738f416041c79c7610c20d8ce131c4906b6699865c834b390c16141a38ef213820c4c4ef09c105ce1a984e082cb1de4278415389de13ca0a5c38b0cc504ee1c58d84826b1ce46c2411784be1e0a06dc2491419034e13b8a10816f0dac18d40a18522071a045c6850cfd01b63508a1680a7172c0a5400f801e0ada004c8c50011012601081a2808712245104035942e26cc4e58440802b285c00a8a131372207c5068551006a1ef42f885150a2e1d1c3a48049141a285c00a80351426207c28a87470e920d3c6dc80428093283c3ce896f0d6607ec3548581093d010e50984711af2285c22489b9103e)) (q (ReplayFast.packedGroup 6 0x111401c406592de1b7c0cd86a705c2057201cc0af007200540ec844907a201940538077142200e416481d901821b1c349895f1022203c04a83368183284400a8039015e0f44224806503b20d1c049803507320cdc0f381a903da03041b886bf0ce2155c4b4823b028e0a3c29f83bf031e13ac18740c1835207b4338895e80ef363c00a8039008a0f4450882c903b2284c36b81a903da19c403b832705f61a4c4af407787da00e4057844918be284c36b81a903da19c41d38c13044e03142e88a1103b20d1c28b823b002a34f41a584711af21b0c32b8c73006a0194704804506fe0f4423f8d291c3e03041cc86d703ce0d1c28b823b06d211c46398c5f063e08ac1d28ba10bb61f0c461807703fa05ac32f8c9d115e1ac42a38255047210cc2b3854f0e560ab410d40c1984a257c28e896d030603041618a1281831ec41e9854704fa1ac43b4854f055a089c1e9854703b2257c4b683470a2e08ec23882b5171a10ac39784590ace1cac6cb8775038e1c043a782550b1a023421b8544814f283c1d3896f026213ec40788a3014e02541fd8657061a0304183820f071a07da060ca1303c21a542e280bb8a9a0fd2057ca1103b202bc50780bb0072005416483d1008a11bc349895e817707641708811101e228c0538657064212fc50940af83b20084011801d0072005450a8a11074e25bc1648811101e228c0a680a707a20c441cf80d080cb00e400a825f022e096c1d981ed141e19c41d340398072283c05781d9068e00d400483ab061e1a8c4bc836a80c3284c2388d291a7a0dfc11380c50ba231cc2f4854704fa1ac4508847f1af21da42a78c25094632740c680f7087e1d6c16084cf00ca01842cc40af83b2074c0e881cf03ae00e450782ff1422285424b82dd002a072c5098347117a030400a8039141e072c5098093117a0d1c4b781d903a607440e781d707a228541b483c3035207b433882a7031e07043de8613015e163c2a280bb069a0254163858d10da07a409c81f90dfe0a4c02380db0aee03b41d686210b990306223857b0662079c0d483fb054e06fc0e085c3012628443de86130136110c34d80c0815f0f4406181fb04ca02ba0e5c1d303a2073c0e581d703ba1b5c0d481ed0305086e10d81c687b734a43ad813b1b2e136c32986c102120d0c2b042239826089a04cc0930132285a0c7c1d103a6088a057c0af1421022e224818e80a7014c04540d1861a034450b43d78842285a132c26514190c6e18d8a0c85a70b4c50842e781961902168c2d1142d0b8e3448a16837b0b9c0de403785c600da1e5c3cd00290f264b68584863f0c7c50b42b7856e2842181c30314210b061608a1085ff193c50b41778c2205dc17f41558782055206ccc1101b10556120815482e305c450b411f823e285a08dc11b142d07ee0fd8a168407080c50b435386a6285a078c0f1142d01e603c8a168783276c50b43b38d3a285a05bc0b7142d0eae2ef8a168013002450b43a787fe285a1d2c4bd142d02b60568a16845f08bc50b43978c02285a1c9c8df142d0e462988a16871f175450b438b8b5a285a1c0c4f9142d03360668a1686d714a450b41438286285a1adc6c9142d02a60548a16866b1ccc50b432b88ba285a194c81f142d0c3636d8a16860f1a9450b42fd8c4e285a17ac68f142d0b6e33b8a16822b045450b42418482285a09cc139142d0ae62da8a16853f0ae450b4281906e285a11fcabf142d08ee4ea8a16842f265450b42079326285a0f6c749142d07764138a1683b3237c50b41b7936a285a0dac9bb142d06a63a38a16832b1cac0ba418d8f7a0c520c1c2f5054d05fe14d821282ef0a4c3bb41759b1e11c4386417181260262090c2fd002e0074201411f9372237c226411b8e86276c20c8307142503ee0bf8a0e81ef0d646128c9d05621ef418a408f8ab6046c11a835b043a023a078c7430f721e02060c2170a8902ee46185ce815f0b2c24b850905fa08fc201409786d2145a04ac335142d0196267819480c3284c6bc8471089d00e601c88df142d00e600a84490bd628441e8829d066e079c50b8743045a0fec50a818107321d1c315829300ca1ef430380950072176c1c0848f0452058c0ac81e5011a1ae4353806103061e1404b853f12a600043ae812080c312145088a1500c2285c19b874303ce00e42ed801507a20a742f583990452056412d8381008a0bec3de86070b0e0ecc3c281dd0c5e1a2a04bc44904b612141e8804505f617ac0ee80f90c5e18a41d2841f012d018600a85eb14220f4414e8a15142e0cdc3a181e70072176c1cc822902b2079404682eb0302125c12d8381008a018430381ff080a109c1be88c30bca06f4189836b03b5026612d814908ba14ac3464037830600da04bc62b0bd61214022828f0c220fd40ed805f028e1afa030ca170892025c00a89b90186025412d80bb01e20e5c030814905da0262030c0bb002a096c04b86331372030c04a839700c217dc19580f680c3149c04b89b9142a08ec0608015017e096c31980c3012a0e643de806108d611cc29c800102e2079c10985a70c5622c41e080af023e03ea0b8c1ed09b21dba030c399002a096c31989b9012a00e41c08171072e005431989b9012a00e404685a70d5607940308899113621940fc87810f0a1b1417981770e8e1b7419a858b0a7505c6104821303ce) (ReplayFast.packedGroup 6 0xf2401a8c9d0052159c2cf854f0ca6071c12a858e806b001c1e486450a2a02b40f681a90a2e08ec0ec803507f6005404a829f00021fa44b485210a7e15e41b6854306dd022628f80ed07ee04a4000858f011102a600a844904b6071400381e70c8a1452053c015008a096c1e88196814b11c416a40998b1215c2017cd8f005d022e2cf81528113001c04a85148103181c01c407f86d203aa03bcd790329017e2b3816880b3365c1a1402f82ca068c23885aa805b35ec6c781728057283c608818c805331cc2074027844e17a40b58161174209ac02c832e8027284419381128023078405d4007802203c40038a0f00220bfc1bf8c11044e317c06285d118e60d642a3827d1af6284423f8d3d1a521ac43b4834b000e283c00882ff06fe004c6dc8c5f0946304464e838106f625e44c18e1f0ace062439584290ca60afc0d284390eb610fc0c68c250df21e143c8879f06ea190c6c78d96802700e4008c007141e07644b7895f114e001c50783d7002a004430c861509921bb40568624802307640038a0f12de257c6bd8a13079636e406580151b1e1124049801318e60dfc608822718be03142e88b8d024609f421d82af0bf2004434b817901fa0f5c4c189791c3e3274056837b060214ac35d81b7120217747048e330f120a243d883748023283c6088b8d024611241bf8c5f03b225bc69e8e1f07ae02b418081b7193a0dec35d8173002212dc14284b48023283c608812306f6260c38786f10a4a191c008401383b2001c507896f12be05bc08a826e80231af42a7872d056e0d02007c60f06160036016802b01d9001e508801514260114224809307ba096c00780f90192186c01380770592004401481d9002608bc00383e307ce010c1188655028e076c000828f05f214840cc85e70101001e00a802914260764008805f008a024c1ee825b001e03e406482c9002608bc13983b5000e005450980450892024c1ee825b001e03e4064861b001a009c01480110592146c0ec83a90206041c087822f005e284c07e814702ee076c162828f00fe0de2017c6b90d7e0b14052802f062d001e00880150052284c022809307ba096c00780f901920b24009822f0c36009c03b800d03b2022407e814702ee076c162832300020a3c11a804305f214840cc80070f860202044c01507ba011428d844904b6024c0cf829704261afc2828231048e17040218133080102060658015060202544af816d0202188c2a2401387ba011428d844904b60224174400f94260054022844904b6009c02f807707ba0b2428d8011005200342a981270aba004c0078a13004e00a41648013002a0f74022851b002211240ec825b012603241d083a901ba08bc0408a1301fa051c0bb861f0131020614b808b0a0a0202007c5a10be2010c1f3808b077a051c1a281db001e164c305404387ba011428d844904b60f6402186c70c220e6418285a8813318841bc408b820e005412d86b90d7e0b1401683168027017c00a83dd008a146c224825b0442004c06480dd01020f9c339808905d1004e2248221002a0f74022851b0aba049c02f825b0996004c30883d9008502262f1814706c2170435f408187ba011428d855d024e112412d80130c221c14021861f0a06178a009c5a90a060912008c0150052284c013805f00260044224825b1426024c1ee804505920d24063851b011203a43d480f900ce03841f382c503ca1844095804389121c6a014c1e303ce005412d8a130126010c0a3802907ee1ef4312407781260f7416480c30a361982021ca13002a0764224804307f61a32021c1e7060100a600a8a1301260f741478345019e02a411f82e2804f0054224825b1426024c0a481d90d1a0cac1fd8300801b284c00680cb0be21682006ca1300be32746dc844918be010c612824d002a096c0498d29039a0f7402282db0ba21d44704849503b212440608099001a11240a380150086284c02f82db03c21ae4049825b076206e42f184911a52073464e8c5f184a09342e88751092a38241bf8c731b720f746bd8ba101aa284469e8547058a1ac41bd84330e0a159c70f83670e5606246c78da307aa365c0c88653014d00363de83c3001a1e140f3832b1422009c01485370f3a11fc07c8d8f02a201dc00b85b30e02387c1af407794220054224825b008a0d3c162808b029a0c5c0c9848909160f9c0bf400d802a284c02f844904b6124403b844904b6284c04983dd008a003400880c70692078c05f846901f2020405783f1118e154c381407787ba011417481db015e0a3c17c81931422170403b86be8133112412d809307ba011406185f70cf20f841cc814901320cac104823f0789030600a83dd0a362842053c643034901de0f383c280bf111401c40438892005412d8a130126010c0a481d9065603041804043802a05ec0be8a1305d20f7402281d900860a442e680d7097e0bdc17086d4808700540bd817d00ee076450980d107f6140c282830103ce029c174825b01260f7402281db0a7e03e404181e5025a017c095804305922842021c24b0f521844085804281a305ec0be844914260ba412d809307ba0114067868d017614fc0c9822d01f2017c248861081830fec34640af94260a442bf84be814f05ec0be8449002a284c174825b07ba0a3c16785cd0dd21c140c986211422072435f40779426))) (q (q (ReplayFast.packedGroup 6 0xe440ad817707f6012450781d500ba176425a4049838601cc3e1826d0536083c12f832d020e0d6c33e8217040e0b9c0c583548023004c50783830246005401a8013141e012c6bd849d00ae004464e844918be304411380c5009e2e840b582010ea20bbc01480eb0ad210a43298d291b1e365c704847f04a603840c88c7306fe2e340244063802a00e423c81a7030901562b280148093048c7048e1f0d82142c0ab84cd01661d6c3a786bd021211542b08bb7176a18d43214011802a07642248a1301260f34180878b07f6097c1e38011021a0ebc04d82e9071e07940ad807b0171010e0918e090d82142c22a86bd0582365c32181570ac2133412e8108806b005409182c908fe001c32280131822112462f8d29039a010c64e80c31742005c057816b142a387c0fe8029094a12541ca80e11c1200d40c880510d320c9c69e8215118e159c154859f0672029427381168087005469481cd059211fc1e880070c8a004c6088a0f0892317c50a8161094a327402780af174207f40b58495005200d40ec896f0cae1b7c28a800300a2010434c83270232079c0568215118e050c0d582a90f1e0bcc3c287c3016d00d60918e1f002e363c704874f1a7a017a009c44918be013c5d0824f018a00d404085d11a5207340098c9d0ea100d600a80431426012c07d80150086284c0898657057a191450a8181006a0da40ec82de806b28540b0804906e5004e00a801700260f4416480348027005409181d90086284c32b8301015a079c1688e1f002e35e40098d290592257c1e8849501ae05b4704808500361d3c03140138bf2048c0218a1303b2195c18080950fd234f432282df142a12940b08e1f002e35e47048911018e0b2402a80631c621d3c27384150026231c03f4085802a28542528161058a148c38288c7016a02141124055894a058409f842e808b00e400a808f05ba024c1e6825b007e0114000812705d2076c29f82e50f520e8c1be85f1118e1c0a022c015035202f404a858f025e0d6a021c015079a0af402183f5051e0784174838b03ce07641804043802a112404983eb00860b1400b80150072112412d83d9040a0f3416e82bd058a0c8c19280e30d7228840a382e900a9010e00a844901260fac1648043002a011416484b28087005c50a852307c60f9c00a8a1502c2001c32b81d901020b44128804281c7049400a40ab8572180c137405b85de363c2a784291b463694034805b070a19ea047c0150072038c1a48345024101c66c782d280b734f4160404f809e01c406c404f9426001c01c801501c612bc1a2834908920f7c04781e70242283c4b78a150072005450782dd079a1adc236847908ea038c06187bd0706016c0278039002a0b741e686b708da118c143404f8156047402740ab8072005407184af068a0d2407f81e5020e193432583e902b202ac0a281af08360ff2047c039002a024c16e83cd0d6e11d429380e3018618741c78a150f7a189419680f300660e1c07a404f809e169202dc0150186156c1ae808e809f0fa4027805a81ff005404983cd01860c6c01980ff020a0442090c015024e08da06cc015142a191428a81d90cae19440fd801707d20b241e88121058a03a424d409f82aa03c2038c2dd0c8a0fa428a851707be28540f38369092e04a40958071055200c2038c4630c8a145c1b4851503ce28541ef80150d3e191406180d90612027c2ad864d0c9608f2018c07108be00c2095c039002a0f4435b41298072005423a85f4824f060450a4123807236e208fc65306ad046600a82e105261702074c0e90029045e32981c682270bbc1e0865707260ca4256410f823e284a085c5bd01cd041e12f8784820700541e0811504fe0f142a040f98d8206c204bca15012e07ea07bca0f0946317c64e802b087d03be16b8a1081d734f412c40b38b2211546c780b28073181c01c409f802a0bb41e8814f05060e6404f808d05d60f941e740db8b3e036a03ec07d142d03a6349845705f5038624a8395005d01de03b8a1281bb363c06840db82a600b206cca1105960a1a06bca111a7a031a06ac7210e1e283c12d819c81a3084412440598dee04ec02c40c79a52130a029c37f18e62e8435e843f00a61db45c6879d1825021602285530c7901fe2b1807f067100c621e808500620c72060c27b1af102fe06c8a0e81771ef409e4071823204da035c1f503e603ba031c0071b1e11c41444035802a011434982190e320bea013c4710ae1005e003806b1b7238240038035141e34f40ec80811822089c2248c5f018a174464e87510cae285450882d1017634a4358847f05560abc2fc801703ce007c01380290ace022c0c8859f002a0f4411a8e1f00d2363c322854f0ca6071c1ab8e311c661824208817508961cac09a8d790eb60c1421f8063184a00aa035c039015a1b5a031c06300e208ac133806a8177076418040af800e0bbc1e082b904821032054c4a301ed029e50784a30f7a30942628c5f18220c5421f815501e1022606585f101bd020600381d90cae09ca02fc77300bd01962a9861a806b387c05483fb0892029c5d0801504b6023462f800707a20114694864501020ccc6dc8e0903b214540f380ad142234f435c847f05920d2c07e814700ca304c0b581fd0d6200bc0c88089000e191428a80ad0a2e08ec1fd8e09010236e41998d8f00d2) (ReplayFast.packedGroup 6 0x76401a8c5f049a157c2e88751039a125404c81910b1200043a78e1f03ca17ac07b801e800b005401c83d1000228540ec82c9000a195c1688031024600140ec84711a5232740088c25006a317c12680250ba21d441ca81cd092a11fc000874f1c3e382401080f71b1e012c1b281910b3e0f6a018c1e505461cf41a8846308c200ec0d3804d02be0282002c1231a52073464e8011184a076401a8c5f049a00942e88751092a00043a78e1f1c1235ec2c4802d0322001401080f704ee10a432986c1021215843ad833c800b00541e8800103b20b2403781e5058a00142f5835101d2011c01886ff0e2d00960ec803501e20bbc0d981030179008600a81d9006a024c12d81710656052411f80790d19007e0918d3d058210a432986c1021215843218d8f1b2d000600a801f004201a42c8808d004a00041b48015009e076403683d100920054091847f1a5232740ec803518be0044612824d009e2e8410f82010ea2094c6c78e0903660a0436280290cd20fec07081e7045a0644021404986b600c4044839703be163c31180648063048c64e81d9006a317c0088c25049a013c5d0821f04021d441298d29092a11fc6c7837f1c3e38245078c11005602fc02584a3070601241ca8191087e2e34639836501de0a3406e81350ca6365c3608643036234f40f74025802a048c2c88011184a076401a8c5f049a0dfc70f87bd193a38246c7804f1742087c10082530ea234a423f8031036631cc014839501c20644012825b020e283c60880f70be2128c1b280ef0eb62e3469e80dd026a07bc15d86531b2e0cec07c402582460054704847f1a5232740ec803518be0044612824d009e2e8410f82010ea2094c01881b3005203840c88281004a363c1548235011a16442d1820f01fa0fec021862b052624244aa84c68087048c6948c9d03b200d462f8011184a093410f82010ea206cc014839518e611fc1bf8a0f182203dc251838306ca03bc5c68d3d0eb607bc02c81eb021500c600a83d1004a013c0ec8035046a02340f88021003e0d6c12f85a3041e03f41fd8301012a1df42c786230aa6186c076804708ae015c25b4025802a2854152808d0f7a079c0f181e1065a18941fb4001802a07640468a150f7a00040f381e303c20cb4312830107ee195c2cb8a12800300540918c9d03b200d462f8011184a093401283e91742087c100875104a634a424a8d8f07ce0f8c11a808d00d2387c50a8e09000203f410e82130d720fec12b8261017e012c1398617072a064407b8d3d0e5a0c0c1ed40018246005423f83d11a5232740ec803518be0044612824d004a0fa45d0821f04021d4412981f1142a0b243de8e09000212bc1ce839b013e00a4070819100860054257809f004a0e741e88235011a28543de80550246005450a84071c1211fc6948c9d03b200d462f8011184a09341f48ba1043e08043a88253095e027c01480e103220e541cd839d1b1e02342c881f11c3e0b2420b8e311a7a159c018859f07b60a5407b843f01be0b341a9824280ab08a404e80670cca0f9432485f10f09010e02684ab02c6057c69e80310cae010c4a985210dfa0a4c2c6863a8003005401c83d1142a0b2400081ff08ea0eda000c039002a0f4404681f10042285416487bd009a12ac0b1815f00aa005450a815f02c600440ec82c90f7a17f4204853f00fa00042ba809505261b9c4a9890880ab0edc041846308f201541fd865705ea033c048807503b617c43244055802a0f440ec80110592010c22b89530a4225bc0d0829308ee18ea021c01103b2015c48784670dc500c601c80150246076401a8011184a0fa45d0821f193a317c066809f005231cc12682010ea2363c2c8806906fe387c3de8a131af60fe412c803d0a9e283c608865307062e3402140258072005400881d9059200941da8035046a02340f88a150f7a0f441dc85ff081207fc2d1820f009a03f41fd816302be0c6429f805701621482012c0150246076401a808d142a125c0088c2518be093470f82c90f7a3274704847508f2149c296804d0956058c18c8d3d063a0c4c07285930dfa254c694834b08fe015417e809f18e617443a886b100ba00e400a8475009a058c50a815f00220b243de8319092e0c4c2c986fd12a6015417e83d10a5a149c0f8802101fa015c32b8a131b1e11a4018802503ce18940354031802a048c1fd8d29002234f464e8c2503b200d462f824d013e17443a886b105920c74191847f0696387c50a8e0900622e8410f80290ace167c06d819100fa08b412b80a70c2e0f6a02ec0d50e3e1c041c180bb171a037c0148647014e159c0a580db0322363c1ed4057802a0f440ec82c9121206ec149856d0a79015600a8a1502be11d401081d9006a1ef42ff8409075214fc2d1807d0b360a2a028cc9d0022309410f82b318be08043a88253017e129c608804b1b46369423880551af600b419f81668097363c0088c2500e21b0c0d68d7b0abe03da020c015182200441c18b8d09461ef464e8c2501ee0cfc1018bb70ade116a01ec03d008217c416c4049822a02aa020c015037a0ddc2b540358b7606d41804013826a04240ba8560802300e400a8449006a004c507804b1426024c1e6849d05ba07644b780570022000c00d801d00a21704020832705260a3c17d83f500c611f423184610902069c0a081db01fa)) (q (ReplayFast.packedGroup 5 0x29403b84711742194c27a826301cd00265078005802a001400083d10539000e00a87bd002e0054002800d142a00041c18093079a1ef416e800f002a048c0068e1f1c1228546c7800b193a001c0088c250bae08043a88d3d0ee6076432b8273000209c400d801d0aaa013c5d08295087e0c0c39680d10ca61b042f68253094e00bc0c88383171a024c1e68c7306fe231c1f183e70026048c0008009009e363c3de80031c12032c080879f04d20f6a009c03304b6095c1308c110c2e034c009400f803210240074019807200541e6800505ba00041dd83630b81005e50780190192005c2fe4019802a096c04983cd00021ef40028033006e0114312400d802a048c1bf800b193a004461280070bae094c1008751094e00043de800505ba006c00e855504e2000c7048a131af60f3404980190192030c06585fd020210245d080f118e6005c1c1879f171a183c69e842d04b210fc016872d056e064421486530012011460880d3067a285427a800d0616231c13481090ac2387a00cc0151426024c1e680010f7a00140278019002a048c509804f1742363c04983cd1af60dfc64e8007002230942eb82010ea2002c0ec80010f7a006c00e855504e2000c70485f1171a00cc216825f04b60cb43598a0f182201441778389008203ac02d819118e634f439682b70ca6034c19e84cd09ea134c07340198f02041c0198383141e00f40224017800a00040228a0e8017112462f80150022001c00087bd193a09c461282b1005200ac1e080f1066a0bbc01f80cb05b2043a003c00104e200446128018800b00040088a15000a112462f8c9d010200a40a7820c800b00540918e09193a020400880070892309462f824d0ba21d44694839504f20abc25380010bda076416483d1064e03a469e8567011606442cf86570b820a4c48480fd142a053c0d587bd003600742aa82710006191418082f303ce02b43558785020e082c02980c104ee1d6c214833d023d00060918e090022309464e81d91c3e00d462f824d0016005c0ec803518be0044002801f002a001400081d9006a317c00887bd193a30942f5811b030e0064014401f803e283a00bc007002e02043a785d10ea20abc69e85f901b234a45d0847f043e00a46c7805e803f304405440198176088c1e94005802a00040ec8035142a001450986570c8a157c28a82d103ce007c011823302b2025c1508229004218ac1f58275010e0a6400c80a28043048c70480051af2284c2388d29193a004461281d9006a317c126855f0ba21d440e6849501320644000874f1c3e283c6088d8f00c1007e09180151c1200146bc8a1308e234a464e8011184a) (q (ReplayFast.packedGroup 1 0x2e346bc81d90cae09cc639837f0016327461280070bae094c1008751094e006c00e85550bda09c47048005182203dc1788027032234f43968d8f009e) (ReplayFast.packedGroup 0 0x508844918be0054091800d0006002400080110706))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000860008050000800840080000000000400100840200004a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000860008050000800840080000000000400100840200004a0000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000860008050000800840080000000000400100840200004a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 58, 77, 86, 91, 100, 114, 159, 170, 175, 187, 204, 206, 215, 229, 230, 235, 250] 0x4000860008050000800840080000000000400100840200004a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j18.mp hpred)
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j17.mp hpred)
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
