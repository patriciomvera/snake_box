import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b633c6588b)) (.fork (leaf 0x1c61cc33863) (leaf 0x11a804))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xf61cc31853) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023f4768dd)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c234466891)) (.fork (leaf 0x1d61bc3582b) (leaf 0x123816))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023c4768d1)) (.fork (leaf 0x1722c454889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x18622c41803) (leaf 0x107607262))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xf61ac1d82b)) (.fork (leaf 0x19631461883) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x19e32c6384f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1c629451883) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1ee1dc39867) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722d454839) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ba3646a895)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ea3545a875)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea3b472865)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1ce33c638c3) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 97 [98, 101, 65] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 99 [97, 103, 115] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba3344684d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1de3ac7186b)) (.fork (leaf 0x17627c4d88b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235c4c859)) (.fork (leaf 0xfa1d439865) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x4e01c)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21b43284d) (leaf 0x12589a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd219c32863)) (.fork (leaf 0x1aa33462845) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d21e434867) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1161ed)) (.fork (leaf 0x1ca2d452825) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfa1ec3583b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x107151) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xee1d439833) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x10714b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1e62ec59893) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x1de3a473867)) (.fork (leaf 0x16625449883) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1de3ac678cb)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 98 [102, 106, 34] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ba344668c5)) (.fork (leaf 0xda1a432825) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x13225c4a889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x2023fc60881)) (.fork (leaf 0x17e2dc4b837) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1ae35469893)) (.fork (leaf 0xe21b43584d) (leaf 0x124818))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1d62b45588b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1e6394718c3)) (.fork (leaf 0x19226444809) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xda19426845)) (.fork (leaf 0x1ca324628c3) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1de37c6784f)) (.fork (leaf 0xd219c32849) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16a2b4528a3) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021e43a859) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe214426849) (leaf 0x19222424809)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x108a0f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1762d459833) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16224447889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x10815f) (leaf 0x1ea3946a8c5)) (leaf 0x1181c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 98 [97, 100, 114] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(bitC h 34 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xee1a433827) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x17e27c4d81f) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1be36c6589b)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x6d05a)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e636c69893)) (.fork (leaf 0x10616d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1822c456891) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1d239471865)) (.fork (leaf 0x10e18d) (leaf 0x1348b8))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1131c5) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1a233c64851)) (.fork (leaf 0x1d21a432849) (leaf 0x122814))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x10d1ef)) (.fork (leaf 0x1171a7) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021f43d83d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb215429845) (leaf 0x15a29416825)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1e61d439853) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1de39c63867)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1de3ac738e3)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(bitC h 33 1 3 (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d636c6588b)) (.fork (leaf 0x1ca1d432863) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xe618c29833) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1101d1)) (.fork (leaf 0x1d61ec3584b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1762b4558a3) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ce394718a3)) (.fork (leaf 0x13224444809) (leaf 0x10960b264))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xf61cc1d833)) (.fork (leaf 0x1c634c61883) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1be33c6384f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xc658523e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x106a0b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x18620c21803)) (.fork (leaf 0x17e2f45d83b) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b235462855)) (.fork (leaf 0xde19c2782f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16e2d459833) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ca31452865)) (.fork (leaf 0x11218f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1ae33c63847) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 97 [105, 113, 65] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 99 [103, 107, 35] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d638c5586b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1be3746d89b)) (.fork (leaf 0x1ea1d439855) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x5b036)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e635c698c3)) (.fork (leaf 0x1da1b43284d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1da3a4728e3)) (.fork (leaf 0x19a2b44888d) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x2023e440879)) (.fork (leaf 0x388390660c818a30842044) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1a233c66891)) (.fork (leaf 0x1d21c434865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1be36c6b85f)) (.fork (leaf 0xf61cc3583b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xe615429813) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61ec3a873) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x112a23)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1de39c71867)) (.fork (leaf 0x1a626c49883) (leaf 0x13783e))) (.fork (.fork (leaf 0xce19431823) (leaf 0x1ee3cc6b8d3)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 98 [97, 100, 102, 114, 66, 34] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba3446684d)) (.fork (leaf 0xd219422825) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1b22e44c889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c23646b859)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12c828))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x5)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b635469893)) (.fork (leaf 0xfa1b43584d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1da2c4568a5) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1d639c718a3)) (.fork (leaf 0x19623445883) (leaf 0x133836))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xda1ac2684b)) (.fork (leaf 0x1aa334648c5) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe21a433829) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1da3945686d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1141dd)) (.fork (leaf 0x1021e42c839) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba3544a855)) (.fork (leaf 0x1021c434831) (leaf 0x128820))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1d239c718a7)) (.fork (leaf 0x1a224446889) (leaf 0x13683c))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x1a233c668cb)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 98 [100, 102, 106] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1be3446788f)) (.fork (leaf 0xee19c23827) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1822844f891) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf21dc33837) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x610a212422843084)) (.fork (leaf 0x1822e45a8a9) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ea35469855)) (.fork (leaf 0xe21bc2782f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1e22c456831) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ca38c628a5)) (.fork (leaf 0x19e27c4888f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1ce324638c3) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1a233c48851)) (.fork (leaf 0xf61b43584b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1161ef)) (.fork (leaf 0x1d22a453889) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023846f8dd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x105e04262))) (.fork (.fork (leaf 0xba15429845) (leaf 0x620bc1682b)) (.fork (leaf 0x2023045f8b9) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1e61ec3b873) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x10ea1b)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x13e2644b893) (leaf 0x1388c0))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xb1d5c2b6)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 99 [100, 97, 115] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 96 [95, 92, 128] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 0 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d633c6584b)) (.fork (leaf 0xe61ac31823) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1e61ec39853) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1722dc4b837) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1a233448851)) (.fork (leaf 0x1d61ac3184b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2023c4748b1)) (.fork (leaf 0x1d22e454889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e639c728e3)) (.fork (leaf 0x18624c41803) (leaf 0x1328b4))) (.fork (.fork (leaf 0xb215422815) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1c631461883) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x19e32c4784f)) (.fork (leaf 0x398370680ce18823026) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1662ac51883) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfe1dc33837) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12620c09803)) (.fork (leaf 0x1722d44c839) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12789e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x10e1f5)) (.fork (leaf 0x16e2d459893) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da39452865)) (.fork (leaf 0x10d18f) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ae31c61847) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 97 [98, 113, 65] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 99 [97, 107, 35] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1d638c658ab)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x10e1d9)) (.fork (leaf 0xea1cc32855) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x5702e)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1b43282d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x19a2444688b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xee1cc33863)) (.fork (leaf 0x1ca35462845) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d21a433829) (leaf 0x121892))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1ec3983b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x10c151) (leaf 0x4207c0e81b)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf61d439863) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17a2e45a895) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d239c638a7)) (.fork (leaf 0x13625c49883) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1ba36c6a8d3)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 98 [106, 114, 34] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1da374688cd)) (.fork (leaf 0xea1a432825) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1101e9)) (.fork (leaf 0x1722644a889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b235c6a859)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x2023e478881)) (.fork (leaf 0x1ee2dc53837) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1b6354698c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1e638c59873)) (.fork (leaf 0x1d62ec5588b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e63ac738e3)) (.fork (leaf 0x11e23445883) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xde19c27847)) (.fork (leaf 0x1ca334628c3) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d21a433865) (leaf 0x120810))) (.fork (.fork (leaf 0x10613d) (leaf 0x1da394668ad)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x1021e434859) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc214426811) (leaf 0xba1340e80d)) (.fork (leaf 0x1762cc4d83b) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ba35462855)) (.fork (leaf 0x1021c436851) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1e62d459893) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x14224446889) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1de39c678c7)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 98 [97, 102, 114] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1de344678c7)) (.fork (leaf 0x1ce1a433827) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x17e27c4781f) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xf21dc39867) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x79072)) (.fork (leaf 0x1f22e45b899) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ea354698c5)) (.fork (leaf 0xe21bc3584f) (leaf 0x12689c))) (.fork (.fork (leaf 0x101147) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1e22c456891) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ea394718c5)) (.fork (leaf 0x13e2444788b) (leaf 0x110619268))) (.fork (.fork (leaf 0x10c159) (leaf 0x1be35c4f897)) (.fork (leaf 0x19e324638c3) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1c234467851)) (.fork (leaf 0x1d61bc3686b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1121ef)) (.fork (leaf 0x1622a453889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021fc3d85f) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb215429815) (leaf 0xde19c17827)) (.fork (leaf 0x1fe2fc5b89f) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1be3646b897)) (.fork (leaf 0xf61dc39863) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x2023e4748b9)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1ee39c53867)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xb0d5a2b2)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 5 (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 99 [100, 97, 103] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 95 [91, 79, 127] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 0 2 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x19a32c6288d)) (.fork (leaf 0xea1b434865) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1d239464869)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e61cc31833) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x2023fc78881)) (.fork (leaf 0x1ee2dc59837) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1762b45588b) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1d6394718c3)) (.fork (leaf 0x19224444809) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x20230440841)) (.fork (leaf 0x19a324628c3) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1de33c6384f)) (.fork (leaf 0xe21a433865) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1da3ac6686d)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021e43b859) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1322240c809)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ea3646a855)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1762d459893) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x12223c46889) (leaf 0x11462126a))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0x1ba354668c5)) (.fork (leaf 0x10d1c7) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 98 [97, 100, 102] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(bitC h 34 1 0 (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x14227c4d81f) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1ba36c6589b)) (.fork (leaf 0xfa1d432855) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x6704e)) (.fork (leaf 0x1822e45b8a9) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e635c69853)) (.fork (leaf 0x1da1b42682d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d2394718c5)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x2023fc4087f)) (.fork (leaf 0x10e1c5) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1c2344678c9)) (.fork (leaf 0xf21a432829) (leaf 0xced96242))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x10d1a7) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1be36c6789f)) (.fork (leaf 0x1021f43d875) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x10c153) (leaf 0x14227c1081f)) (.fork (leaf 0x1822fc5b89f) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1e61d439863) (leaf 0x129822))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ea2f45a895) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee3bc73867)) (.fork (leaf 0x16a2644a893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1da3ac728e3)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(bitC h 33 1 0 (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 5 (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 95 [96, 91, 79] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ba3346288d)) (.fork (leaf 0x1ca1b432845) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1da3ac7186b)) (.fork (leaf 0x17627c4d893) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1f23646b899)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x7)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e6354698c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e639c718a3)) (.fork (leaf 0x15623c45883) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ca354648c5) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf21a433849) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfa1ec3986b) (leaf 0x130830))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xde13c1780f)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1aa3144a855)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1e62dc59893) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1a22c448889) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1da3ac668cb)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 98 [100, 106, 114] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1de3446788f)) (.fork (leaf 0x1ce19c23827) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e23b4758cd)) (.fork (leaf 0x340380600a113c27048020) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfe1dc39837) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x640a813024043084)) (.fork (leaf 0x1822e45a839) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xde1ac3382f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x10e1b1) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x11161b268))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1da394568a5)) (.fork (leaf 0x1ce35c648c7) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e2344668c9)) (.fork (leaf 0x1d61b43584b) (leaf 0xd259d338))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023c4778d1)) (.fork (leaf 0x1722a452889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2023846e8d1)) (.fork (leaf 0x12622c41803) (leaf 0x106605262))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3045f0bc1702c050040) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1e61dc39853) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x2023f47a8ed)) (.fork (leaf 0x17e2e45b837) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16e27c4c897) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xb2d5e2ba)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 80 [79, 78, 72, 96, 112, 16] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 99 [100, 107, 115] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 96 [95, 94, 92, 88, 80, 32] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 0 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d633c6588b)) (.fork (leaf 0xe61ac31843) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1d239c72869)) (.fork (leaf 0x16e27c4b893) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1e61ec39863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ee2e45b897) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e234466891)) (.fork (leaf 0x1d61ec35863) (leaf 0x123896))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x2023c4748d1)) (.fork (leaf 0x1d22c454889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d639c728e3)) (.fork (leaf 0x14624c41803) (leaf 0x132834))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1622b41882d)) (.fork (leaf 0x1a631461883) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1de33c6584f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1c629c51883) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1ee1dc39837) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x11620c05803)) (.fork (leaf 0x1f22e45a899) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ba3646a855)) (.fork (leaf 0xde1ac2782f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x16e2d4598a3) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1da39462865)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1ce35c638c3) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 97 [98, 105, 65] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 99 [97, 107, 115] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da3344684d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0xfa1d439855) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x5602c)) (.fork (leaf 0x1822e45b8b5) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfa1b43284d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e63ac71863)) (.fork (leaf 0x15a2444688b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xea1cc32863)) (.fork (leaf 0x1ca33462845) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d21a433849) (leaf 0x121812))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x109151) (leaf 0x13e25c0f817)) (.fork (leaf 0x1822f45a8ad) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0x1ee3a473867)) (.fork (leaf 0x1a625449883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1b235c6a8d3)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 98 [102, 114, 34] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1da344668c5)) (.fork (leaf 0x1ca1b434865) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x10e1e9)) (.fork (leaf 0x1b22644b889) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b235c6a899)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xf15db256))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x2023f478881)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1ae35469853)) (.fork (leaf 0xfa1b435865) (leaf 0x124898))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e638c69873)) (.fork (leaf 0x1d62ec558a3) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e6394718a3)) (.fork (leaf 0x1922a444809) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xea1942a845)) (.fork (leaf 0x1aa334628c3) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de33c4784f)) (.fork (leaf 0xd219c32829) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021e43a839) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762cc5589b) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ba35462895)) (.fork (leaf 0x1021c436869) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1e62d4598a3) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1a224447889) (leaf 0x114e22442))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1be35c678c7)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 98 [97, 102, 106] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1a233c6588f)) (.fork (leaf 0x1ce1dc34867) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1b634c6589b)) (.fork (leaf 0x10c175) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x72064)) (.fork (leaf 0x1722dc54839) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xe21bc35867) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1822c456831) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1da39471865)) (.fork (leaf 0x10f18d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x102159) (leaf 0x1ea3545a895)) (.fork (leaf 0x1151c5) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1c234467891)) (.fork (leaf 0x1d21a432829) (leaf 0x122894))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1101ef)) (.fork (leaf 0x15229c52889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1be35c6785f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x131832))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x7e0dc17827)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1e61d439833) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x2023e4748d9)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1de39c53867)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1ee3cc738e3)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(bitC h 33 1 4 (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d636c6584b)) (.fork (leaf 0x1ca19431825) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f23a472869)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61cc31853) (leaf 0x12b826))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16e2cc4b837) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d61ec3582b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee3d479873)) (.fork (leaf 0x1d62b4558a3) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x15224444809) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1722dc1c837)) (.fork (leaf 0x388690ca18c31061842) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1de33c6388f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021e43b875) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x12222408809)) (.fork (leaf 0x17a2ec5589b) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ea3646a895)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1762d4598a3) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x11518f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x38c398670c818e30843046) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 97 [98, 99, 101, 105, 113, 33] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 99 [100, 97, 103, 115, 67, 35] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1d632c5586b)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ba36c6989b)) (.fork (leaf 0xf21d432855) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x6604c)) (.fork (leaf 0x1722dc5a839) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e635c69893)) (.fork (leaf 0xfa1b42682d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1822c4568a9) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x19a2b44680d) (leaf 0x10e615266))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x2023f44087d)) (.fork (leaf 0x388350660c818a30842044) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a233c66851)) (.fork (leaf 0xf21a432849) (leaf 0xce595242))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x102a03) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2a43483905a0ac14c21012) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1822fc5d89f) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1b235c698c7)) (.fork (leaf 0xea1cc31833) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ea2e45a895) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ee39c71867)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1378be))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1d239c728e3)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 98 [97, 100, 102, 106, 66, 34] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 41 [43, 45, 33, 57, 9, 105] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1da374668c5)) (.fork (leaf 0x1ca1a432825) (leaf 0xba56d236))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1de3b47586b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b235c64859)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x85)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b635469853)) (.fork (leaf 0xfa1b43582d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1da2b45282d) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e639c718c3)) (.fork (leaf 0x13623c45883) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ca334648c5) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d21c434867) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1151dd)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1822f45d8b5) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ea35462855)) (.fork (leaf 0x1021c428831) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1e62dc598a3) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1a228448889) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x1ba36c668cb)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 98 [100, 102, 114] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1be3446784f)) (.fork (leaf 0x1ce1dc33827) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1c22844f891) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfe1dc39867) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2402803004003004)) (.fork (leaf 0x1822e45a899) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1aa34c4a855)) (.fork (leaf 0xde1ac3384f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ca38c62865)) (.fork (leaf 0x19e27c4788b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1ae33c648c7) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c2344668c9)) (.fork (leaf 0x1d61ec3686b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023c4778e9)) (.fork (leaf 0x1622a452889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023846e8d9)) (.fork (leaf 0x2022043f879) (leaf 0x105e04406))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x7a0ec1682b)) (.fork (leaf 0x2023045c8b1) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ae34c63897)) (.fork (leaf 0xee1cc29833) (leaf 0x12a824))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x110a1f)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16e2644b893) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xb255d2b8)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 99 [100, 103, 107] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 96 [92, 88, 128] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 0 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d636c658c3)) (.fork (leaf 0x1ca1b432863) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23a472869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1e61ec39833) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ee2e45b837) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x1d61ac3182b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023c4688b1)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ce394718c3)) (.fork (leaf 0x18628c41803) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xee1cc1b833)) (.fork (leaf 0x1c631c61883) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1be33c6388f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1c62cc51883) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1ee1dc33837) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe214427849) (leaf 0x14620c11803)) (.fork (leaf 0x1f22e45a839) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1b235462895)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x10f1f5)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea39462865)) (.fork (leaf 0x11018f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1ce35c678c7) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 97 [99, 113, 65] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 99 [103, 107, 115] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x390360680ca18822024) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1d638c6586b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1141d9)) (.fork (leaf 0x1ea1d439865) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x5a034)) (.fork (leaf 0x1722dc5a899) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b635c69853)) (.fork (leaf 0xda1942682d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1111e3)) (.fork (leaf 0x19a2b44688b) (leaf 0x10de14266))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x2023c440871)) (.fork (leaf 0x3883906a0cc19031442044) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e2344678cd)) (.fork (leaf 0xe21a432849) (leaf 0xcd593242))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1ec3583b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe615429843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17a2d45683d) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf61d439853) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1d239c63867)) (.fork (leaf 0x16626c49883) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1be36c6b8d3)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(bitC h 48 1 2 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 98 [100, 102, 106, 114, 66, 34] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ba3446688d)) (.fork (leaf 0x1ca1d434865) (leaf 0xb956b236))) (.fork (.fork (leaf 0x10b139) (leaf 0x1111e9)) (.fork (leaf 0x1b22644a889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c23646b899)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x2023c460881)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xda1ac3282d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1d62ec5582b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1d639c718c3)) (.fork (leaf 0x13623445883) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xa213c2684b)) (.fork (leaf 0x1ca354628c3) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe21a433849) (leaf 0x120890))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1da3946686d)) (.fork (leaf 0x16a2b4548a5) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x10e1dd)) (.fork (leaf 0x1021e434839) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xda1341680d)) (.fork (leaf 0x1762ac4d83b) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ea3746a855)) (.fork (leaf 0x1021c436831) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1762dc598a3) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16224446889) (leaf 0x115623444))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x1ee39c6b8c7)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(bitC h 27 0 5 (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 98 [97, 106, 114] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1a233c6384f)) (.fork (leaf 0x1ce1dc37867) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf21dc39837) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x2102202402803004)) (.fork (leaf 0x1722dc4c839) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1aa34c62895)) (.fork (leaf 0xe21bc3382f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x107147) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1622b448831) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ea39471865)) (.fork (leaf 0x19e2444788b) (leaf 0x110619430))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ae324638c3) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1e234467891)) (.fork (leaf 0x1d61b435863) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x114a27)) (.fork (leaf 0x1722a453889) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x116a2b)) (.fork (leaf 0x1021fc3b85f) (leaf 0x105603262))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xee19c1b827)) (.fork (leaf 0x118a2f) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xf61dc39853) (leaf 0xeadce252))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ce31c53867)) (.fork (leaf 0x10f195) (leaf 0x138840))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xb155b2b4)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 99 [100, 97, 107] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(conC h 11 (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 0 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ba3346584d)) (.fork (leaf 0xda1a432845) (leaf 0x11b806))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d239454869)) (.fork (leaf 0x110197) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61cc29833) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x2023fc70881)) (.fork (leaf 0x17e2dc53837) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21b435865) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1d62ec568ab) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1d6394718a3)) (.fork (leaf 0x15226444809) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xba15426845)) (.fork (leaf 0x1aa324628c3) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de37c6788f)) (.fork (leaf 0xf21a433865) (leaf 0xc758730c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1021e43a869) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x15222414809)) (.fork (leaf 0x17e2ec5589b) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b23544a855)) (.fork (leaf 0x1de1bc2782f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x14224447889) (leaf 0x114621440))) (.fork (.fork (leaf 0x10615f) (leaf 0x1da394668c5)) (leaf 0x1101c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 98 [97, 100, 106] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xee1a433847) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13e26c4781f) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1be36c6989b)) (.fork (leaf 0x1ea1d432855) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x6a054)) (.fork (leaf 0x1822e45b899) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e636c698c3)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1622b454831) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1d2394718a5)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x134838))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1da3345688d)) (.fork (leaf 0x10f1c5) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e2344678c9)) (.fork (leaf 0x1d21e434865) (leaf 0xcf597242))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1111a7) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1021f43d86d) (leaf 0x103e00260))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xda19416825)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1b235c69897)) (.fork (leaf 0xea1cc29833) (leaf 0x1298a2))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1de39c638a7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1ea3cc728e3)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(bitC h 33 1 1 (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da3746684d)) (.fork (leaf 0x1ca1b432825) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1b627c4d893) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f23646b859)) (.fork (leaf 0xf21d439865) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x87)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e635469893)) (.fork (leaf 0x1da1b43584d) (leaf 0x12581a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x15626c45883) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x20238440861)) (.fork (leaf 0x1ca354668c5) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf21a433829) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x10e1ed)) (.fork (leaf 0x16a2b452825) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x2a0340380600a213826048) (leaf 0xba1540e815)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf61dc3a873) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2943283505a09812c2100a) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13625449883) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x1be36c678cb)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 98 [102, 106, 114] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 56, 104] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 33, 45, 53, 5, 101] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1de3446784f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1101a1) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xee1cc33837) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1de1bc35867) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3945a875)) (.fork (leaf 0x1101b1) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea3a472865)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1ae33c638c3) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1a233464851)) (.fork (leaf 0x1d61b43582b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023c4778b1)) (.fork (leaf 0x1d22a452889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023846c8d1)) (.fork (leaf 0x14622c41803) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xde1ac1782b)) (.fork (leaf 0x18e31461883) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1e61dc39833) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1722dc53897) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xb355f2bc)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 99 [97, 103, 107] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 97 [98, 99, 65] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 0 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x156a205c6d907bd102628a8b348123182c048440785a60b3c12d440584ee0e0c3dd885c88072ccc211842b0142114413a43fb964a051c25e82c885ab0b5c16a420591fe081448243df95b61c5a1eec147087d0f6e59a86d307b32aac54c43d78d561ac41b643d584fe1944345864887a71f0c47f43cb84822e2411d43b3837a2c921d3caa514b62c0a1c8c00914da2b44585438f8e720e0a1c6c7630eca2d021c5c85917aa21721c4caab155e0e521c3c99b133a09a21c1c86910c609da0c1c56903e2060c11b437d965616a4434882a86e725744b28b4086db243c1b643719292250c5a0436d922609da16ac2d504b50dae29f85410e390d8e083810904e90d865608aab0a310d76446889104d10d661b4836704b50b96598888b05c90d5e19e834304e90d467de8fcc85c30b84708434d85c2383a1a5c2e11c190d1e1708e0a86770b8470440f181e2349219cc0f11a450cde0788d20866b03c468f433381e2347215cc2b91a2d0cc615c8d14865f0ae4689432d85723442195c2b91a1d0af615e8cf886530af467b4325857a33d2190c2bd19e50c6e15e8cf0862b0b3464d4311859a3262187c2cd192d0c361668c9485f30afc63c42c5858a31a217bc2c518cd0b1e1638c5a85b30b1c62c42bb98960b6415d8c3c85e70b6461c42f196361e9a159cb1d056504be58c812e81232c7404842ef92962cc2173cb3111460b964b1893485c338140008e0685bf33ec32f8cfc859306e459242c3810201ea160c99f134209a202ccb2b0602016418442bd99da09fc67742b99a1634340a4c14916490ad667d8b7119f90ac66938d29054705f459240f19a320a0c68d40e181c23312005c00b19aa3314151800b05960b3466a80f11916326c656800b19ae32d465f42a3993e2dac65040f1998a32045b18c8280170b7c07882cd193a0b2c64782c918fe0b1463782b505620ae415e82c10546002c7e58fc917fd002e0058c0c85470a8c60d42c18582309215ec2bd18650ae615c8c4285630ac462942b585863182078c2cd05960afc16282c7196232cc64f8ca11936322c6468c8118f631a462d80f105760ad461d8c3d186e30ac0ad8c2881e3312c0788c4485bf32d466142d985b2309c13d8c2885b30ad461542cd99220a0464942cb857e0b2463e42bf85960b3415f82bb056a31346278c47187630f461b8c2b02b230a2166c2c718b90b2e1628c6a85930b2416382c318bd0b261628c6c858f31540018c56858b318c13e8c6485870ac415f8c5085630ae41588c4085730af415c8c30857b0b0415e8c2285830b041618fc91f8e2ff2161c00b18150b061518c18857f0ac415d8c3e85630ae41588c2e85730af415c8c20857b0af415f8fc71f8a2fea15fc00b18110af61518c1685770ac415a8c2c85630ae41588c1e85730ae415d8fc51f862fe215dc00b180d0ae61518c14856b0ac460e82b505723f047df8bf48573002c60142b585463042158c2b1056a3f0c7e08bf6856b002c60242b198260a8e58e8c0e80172c64600400980122eb4005429180122eac005428980122ea4005428780122e9c005428580122e7c005400780122e340054005800a2d440034283800a2d3c0034281800a2d340034003800a2d2c003400180022d24001427f80022d1c001427d80022d14001427b80022d0c0014277963e2c6c59e4275963a2c6459d426996362c7c59c425b96322c7459b425780162c4400442319602002a115caff001508a657e800a844f2a04005421b94fa002a10cc97f0015085e4be800a842b25ec005421392f2002a108c7e5000d083e3f08006841b1f74003420b8fb6001a104c7d9000d08163eb800684071f5400342018fa6001a0ffc789000507f63c3800283f71e1400141f98d06001a0fac681000d07ae33f800683c719f400341e18cf6001a0d9c677000d068e33a8006834319cc003419f8c86000a0cdc6410005066630c8006832f185400341938c26001a0c6c5e50005061e2ee80068303176c003416f8bae001a0b6c5d3000d05ae2cf800282bb166c001415b8b2e000a0acc5950005055e00385930009055600385910009054e003858d00090546003858b0009053e00385890009053600185870001052e0018585000105160018583000104e60018581000104b6001857f0001048e001857d0001047e004857b001504762bb8008823715d400441118ae2002207bc557001103ce2aa800881d70f7400440e987ae0022072c3d50011037e165800481b70b2400240c5858e0012061c2bf000902ee15e800481570a1400040a984ee0022053c275001102960ae80048147056c00240a182ae001204fc155000902760a98004813705440024099829e0012047c14d000902260a5800480ff047c00040798236000203bc0ab000901d6054800480e70294002407181460012037c0a1000901b604f800480d30274002406781360012032c0990009018e03c800080c301cc000405f80d2001202ec0670009016e032800480b3018c002405780c20012021c05d000900ae02d800480530164002402780ae0012012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xc340dc853705ee0b64179854c8963182430586010961177600087c10f15176e5258a3088572ccc557829f0855048613f83e9024e048203dc27d015e023403d446d966a149423644d59666114c26a428b80020a541f3828a8bb309fc0ba8143024100260048b0a8baf016c01581028bab2cc449b8bb9127d08e611c8b7d0479146e59386f917661bda0afc28308a604f40e3812902bd145659a851b17121452234c4690201105e20b8b32815b0a0405645118a222cd22e9c51b1669174637a8b268b9f1bcc59345cd8df22c9a003c0070ef9172e3538b228b9300043c545c7800a1f9a2b9c2910ae5035606a8b208b8b0a0430d439192d60e422e1c001051517064178b2a8b7f24fc59845bd926e2cc22dbc9391661108e2118b328b6709fc09043e1850a0f822d8c2830d0d16be13e807a819f033c59040d981b22c82068c0d11641034e0698b2081af035c590430186022caa2d6c27b005906fe0df8b2485ff0bfc59545ab927a2cc22d2c42b1665109e2138b32884b1094599442988522cca26ec28709b906ee0dd8b24835706ac59141a5834a2c8a035c00300d5069e0d38b22835306a459145a184fe192213cc00704f1167e49a8b3086130c245954307860e2caa181c303165516763518b228b371a7459145998d4a2c8a2cbc69f164516564138b2a8b2720ac5954591953a2cd22c7c0091615163654b8b348b171bc45934579953e2cd2289ca9b1669117654c8b3488af144c59a432584fa17aa187c0090af100fe22b845d167d00f601f803d165616ac59142c7864a0b1c6718cdb19b2043c59042c7861e2c8465a8cb9058e327c05a8ca08b133b2424c8eca8b0f0b6c16e825a8b0b2c940bb81410591160e598893482772c9409d81c703850fbe1f7825a882b00242b385788087017c02184148a9b1534624440b88163e422c0c40b1f1d0c3e1878cce8a6f14dc63a41b9837232122bfcb270be215ea2bec829165515ee59387270de915de73c83451cf515d66d7872b1b6115c659387250cae1be22b7cec9122a3b2a2b6cdeb04d637a22b5cdbd1b5e36c45c5455b9cf221ac73d4559964203445b280ce8aaf051c223430596560c245aa83048aab21741c587c90889149e1c1852704ed07060e08b248aa724444868b408aa32ccc14d8451084d153e2f98311964203645aa80d485f32ccc14f852508450b36261816709190b2e2d38826857f1a2c3488268857b07cc0f8825a85731a4c34a8268856b2ccc1f58495084503c613d85a081c32ccc227841681bb199c392871a81832cc449c8be51269002e15a854f01e20ae41628d09057a0c4417c800b057e0b2c1668ce919b233ac64f8cb501ba327c66c8c7101822c8206ecc79191a038464f8cd901ba3202070cc9b191232646578cbf01c2334217cc2f9195232d465e4311996a0c4465f8cd3001633aa2a7c2b11a650ad66a38d450a9e34d415a8d368a9f0b14682833106720ca61588d30858b0ca42a7830f19a60b141888cc08a9f339c1878ccd198a339466d8b6d19b10c3e1628cb519790b1e15d8ca4858b0aec17c8caa85770c3c2a78551058a0b1c2a682ba8aa314dc63b454f8372321a2a6cc4500aa311a2a5cdf7000e37e22a3ce31000a38ca2a1cb311dfa25a477d454196663d842548f6288172ccc205453d9f5a0a447d743159f6a00247db431185f232bc18a81b90596322a17cc3110a7a14dc17c453d8372322229bcc7118e6021459045339c461f247124531827a071c0e041bd964a072c02383b2837332043058c82811f2c940dc808f037914a613b828104e9149e3cc882e8a031404545851a8a431c9c39283828a331bdc593451790d62caa286c18704ed142e283873b083514263778b268a0f1cfc3a183828a070d6c1a982748a03149c59944f58a2e2cd2278cb3515ae265454b44ed8d422c8a06dcb2b06120164599842b0846036c050827489cf1f1c484405580aa2c92272cb33092e0fb421144db96660f9c21284d988a2114c13a40b7816e02e412d40a58132029422244d7927e2cc2254c4a9149a2caa26ac129082d134e5998453025210a2267c2650983058c1e544b989de139c11b44b388922dd422144b1820609dc0028362895f2cc44588627126912b64618ea089571ad43588b40893f1acc35c8b40881f22c420744999242246c13b4491933e28ba243cb73037d121639a8b40805f00bc59044839332265c13444819ac635e20ffc3e503fd11e64848bb7120d11de59281c316ea0eca23ac265020511be7ba82871eed11b61f5851a88d709b4081446996c203f2233ce9d1d61119678382851e110a967cb82a488c7099407e4461973a146222dc3eb0a250ade26882b68347068c7d042a583463e7a0ffc5250a35066e0ff819a83f30a9459941e196461a840f0869e83d707ac59141a183422c8a0f5c1f903d61a72225cb2503862dd41d9439b87322e4c1cd443d964a130c1d9441f850e107a21ccf4108aa3d0a20fc48f089a12cc26e440b9f1614bc7c64289923a2d020d1cf9b05123e720d0c1a103461a721efc8ab083d06ce45183df15b6081438e81b304ed07de0a481f7081510860f48236883f22a413441c383862c9220ec96d1271106e43288671681066e0cd826888331efc42a4417884e2e4c2144415828e12f40e244139662228c4b1893e881f22bc134440d8512)) (q (ReplayFast.packedGroup 6 0x28ba39ec32906711cee6c28d8c8e73099411d400994d6002239bca4b145d1cd63c985c88e67132c592473190b22f4c42d472d8b72216238ac24702c608ea387cb270e4a092a384c04703751c1e79884390c9e3ce47a586bc8e07384c0fc8e148e033bbc1e18ef08d77113c35d46ff9212064c47f46fd8492091459f46f9921224143dd860104ed192e32585a08de71c8c37946f78e4a1a2a125cb270496091c28c86571645099e13384c7061d1bd613280f88de71ca45a045af9d823b5203ec07d0b5d1bc676a8ee68ddf0994369c17b046d0abe15785c28d672c8c36986b28dcb1eec484820f10bd1b86370836d12091b8e1c182770f76217a370cbb70c021a820b7c59702de166236dca3f14922d0236bc2bf145d1b4e5dd84ec8da33ca479c8f4a8d9b1f1c534885e8d970ea413a46bf9ed6132c7b646bd8c1e18340d1861106520a9419c46bb889a2cfa267c247099d1ae639382768d6b1adc2cd46b38b36167412582a307951aa659585a914961a9e2be8bcd0b25084610889068d4b113425b84468d471c9c300871c8d430db413b87bb12111a7e2d4857d0d3b061c27646999646195c28d8724859b125c16646978c0a0c9225ac4b50919096612282590795065e2c581970a3112fe25f84c310a91a2e333871e8d1329ac2c74687842e2d0410dc21b044e28c2342ca3d146d0fb629283ec8d072c8c0d28b6f03550efe1c18731077d1a062d380f08803268c2008b348cff050c2d9467d8eba1a3c3ac45278a4e2caa33dc72117821c72243c52f0a4a144a237c05700b6035a1f7cb25090e0eca1f6c52f08b909be1f683ee84bb09741378b3e85432cac1508a5d05e211bc53041ff83fe2cd233cc1ef03da096a01acb2b006a19ca33bc2970b8505060a085b287ff0ffc1fe825a8ceb071c0e582748ce72cac14f84a7060119c61f9866f8a4a1472297c52f166519b6019817f0b5919ae3638b26877f106c3968382874f0efc4a78b2a852325341488765074d036659080d916be034a331c08301a914de7a285368cc33c8c79943479e2e3bcc1a3465d9d9a3b8232dcea51d7d19667528eb88bfb39fc74a42f785ee39a22fbce531cd1152e7298e6e8a8f152c2a345f59b6a37222f9cdb51b9d17ae29e8d9e8bd336246cf45e79b123692199c3331af10ac61588d548bcb34ec6aa45e38562353a2f0cd3b1a9d177e2b685fd1d9d15b629985f71d7514ce29985f51d4d14ce19d85f31d2d0cee19685eb1d010cb617b856d1cd50bde29982f7065a0cec70d45338a66395217bc54905ee17a46f045498a92179c6e545498a8217946db45418a7a178c6d0453d8a7a17846c5453d8666177c6bd452980021f0442f88130f150cce19583331ac90cae158832b1aa10b0e13e801306b20b0a158c31b056234f2016c00f001a09ec027840700590f364b983cc89a30d6c438887906a614a20fbc60b04d607da237c9770f650b664bb895a84e729dc3d8413584e604d204bc273012d04ce26881328263152409840938a92024a15dc2bb19920b642a08ce086370aec18d853d1995102e237840a8c2711bc309460f8c1e184a32acf3d1ea1194e79f8f4e8c9f3cf47a7464d9e3a3cba324cf1d1e59191e775834c8c8b3b1c76d46439d8a3b6a320cec71db118fe7628ed88c7b3a74759463b9cea3a2a31cce771d1518ce73b8e8c8c5b0cdc72f42e19baa0b82315cdd705c118866d68dc08c3b36ac6e0461b9b5a370a30ccd811b29002e0058d708c2f002c6b742bb8c2e0aec6534617994632ea18acfa506290ce67d1831486633e947d443299f463ea2162c2c51ab10bce1628d5680170b140058d5a858f0bcc69f42c58c2e0ca419c8331058e0b14683461785e6350a30ac2f31a810c567d3831483473e640d1440b9f12102a309cf87081516067c285808c233e0c2c0446f9ebe11ba307cf5d08dd15367ad854c8c1b3d642a645379eae14da2a1cf550a6d0d3677c834c86973bdc1a544659dea11942a18f0088cb119478645fd9d6e17de75185f59d2617ce73e85eb9cce15b62998e50866f388419b43359c3e0cd2197ce1d065d151e70c832c8a670cec2b685471c2e14cc71345478a8e38d22b6ce411c850b866f382e086433794190430d9bc60c322a5cddf05ed0cee2f4833b0a9637742b68dec8a97152c6fd45e99b8e179e6d985e59b3a178e6c385e19aee177e6b083339a9a0cae1588d388637337c16c42b18a820ac4199832b19fe337418d42b1856234aa2a0ccc70a7b328c65b41b9986e06e21a8cc3503710c561a883150a7a3eca18ac3151f750d461a885410a7a3ec22a0c3151f7111be2378f730a823da2237c46f1ef915362a68f710a823d9a2a6c46f1ef514de29b8f6f0a823d9229bc46f1ef10d361a685431e090d362328f1086970d2c2a18f02869711947874347868e150c77f434788ca3c2a19bc337068e14cc71743478a8e38f219bce411c950cd619a83370a6638b219bc5471c750cd67208e48865f0cbc19a85331c550cd62a38e38865f3904723432d865a0cbc2998e28865f151c71b432d9c823912170c2e1065a15b46fa432d8a96380a190c34d064215b46f943218a963802186c34b061a15b46f8430d8a9637fa17bc34705ee15b46f742f78a9637f2179c2f3066e0b1c681832e85e70ac469742d985b20cd419683211a010b661588d2c8373) (q (ReplayFast.packedGroup 6 0xfcc12d46718cde19c41f8825a82332c9c08c858a91972b9c56d851507ca2cd2427c5ef109d1e760268474817f051409686c30f3902f605e80bf04b502d605a8b20919303fc5ac8100918b191c32448bb9c9e395a45cc0ff16b6040a45bced1113f1f9c77184649137357424f8d5e912b35740ef8d5e9127014c23148919d920ebc7654889966225b42cf46f19d821bc41a548878ab62caa442ce79173639ea32ec65d068d220659888a70b3d21fe0298b2490772c940bd883a90fb18a4313848290f71a4c4cc8a2c90ef1e1c51b4875821e2c8209fc453027e110a3eec7dd164104665e28508822b1aec08a811909b10316062827490e73b243c08eca90c736642ba8da31b710c6e5908cb506351b4630685318fca1b42031c3a7164212d4031803b10c5018e59084b5010600c43ee807500c60e6a055c5311649018e055806304b5218e4a38b2a90b70b042e440c3887e030c2234857964e1c942e7485191422294134484f914a181c192484b86ce212614982cf0f050c060198300807f042c086803f06c5211e5988625108d1df6249877c8ad736fc2b58d991b4508fe11f8b67046d211e59888a312ce160a422cb3112e6228c2c147ff84b602dc2d647419b5e1d046d841a59646091c0d2465f870e1ffa095c12b0cbe2c8a421c0af0162096a420ced51e963b9c79c834b107b1f94794483b89860b2241bc4bd087d20d6314862704d120ce14e882681f303e45b280fa9063182c47f467f82ee19fa417c3a7128e0e62416c1d70d7520ae4b188fe90532b6c5504827873a2d7c1cb48258ede1c5a411c3a70b7901260248468810b0214590481d8d9e2aac550480390062c9240dc6d915b22a8240bc6cf164d204e555858a901f2cac599829f01b520363e185c890172c940df8b59038120265908039077a035a403ca4b1471139e4b184e6900b0e9c4a383949007011c400c26d05911ffe56b8aa08ffb2c8c09581a680cf03f403380f8825704ac59947fb917602141cc47f99cc63a0c742855b1c9e17da34bc61f0d2d1fde56c858c896b034403780d2891f123c25a47f587120a7c599429996560a6418447f38216043459f47f181be09d222dcb350a4a116a3f7c3c309ad0c6e3d2831a8fdb16ec34047eb96560bfc5cc83068fd325b4312859e81530e9c4b985be814f02a405383b28f8b2c9409e81c7037d1c1e14182768e0307e42e446bf8d7e1c1a35ec6bf0d79191e3808646868f1f1438083468a6f1afc29b45438d7e150a232c70108c9185616f86148a8f1c0c2a3432f8e060cba19ac703066918b6381862c85e70b7c17942c785be0b1a158c1b905be0ac2162c2df058914ce0dc870305be14cc75c432d85be1c0c0dc832c85ef06e416f870305ed17ae16f81b90bd5150616f81b90a8115b60dc870305be15b219dc1b905be1c0c19d8e948bc706e416f85e28a930b7c0dc854886670b7c0dc833286570b7c0dc832a86370b7c0dc831a85770b7c0dc82ba8a7b0b7c0dc853d1b49186600586188c1f1afc307440b8d7e102a309c6bf0c25153635f854c8c1b1afc306464d8f8a1932324c7c50c910d2e380834a869b1c04776834c8fcf1f1478c47e58f8a3c6a3f1c47f095228c23f0cb310c3e22c42cf47df82ea05e412d4745966609d426c829b08491d063a2874104ed0f8619f83e1167d1f7606b8b5301a91cd63e087348fb712f40a182c88fb306ec5bf81c289a339e42688e7a8faf2cac1a18039060d1f5659a86d915b616323e9c60112051f460bd8261047d16d613180b304790d060dc82df1a960cca19fc33f06822cfa2d1c963128103c62da85a301e11f3e0a381c08f9b15dc7368e4d1cad1ee60d18611054a1ee23dbc719178a1c5a36bc2b914591b263648b268c2f292c36b400b85be185c3e68d490f961edc00547cd85e6002a3e5c1cf1a691f1678984011e290b7e5998cfb19fa1f1416f8b268f8b04ac59146bf8d7e2c920dcc1b916411c0659087008f733eac18a47b7858e0b12301c61f0c060c9238ac0b304ca1c523dac06700ca03523d9c203041e241a022c045005e16b23d8c20d0402241a265c4cb097a28c23d7c3b707822cfa3d6c17b02fa28ba3d5c3a70ba9133e05984ce8f532b644ca8aa08f4f132c25e8a368f1b1e343dc85c88f4b336c0878cd88f472c84229845109b20d8c01780d88f43187c31182688f3f083c10189008f3b09a4241866907a91e6e06580c70729013e027878e8f33083410089088f2f2b6c57385d28f2b2cd4451878a8f232c8c13482bf0ca205ba3c7c0310b5916ae1d385aa842319442cb4209841208423c5cb3515b6144a3c4c4bd09191e1e2548b328f0b0a5c3c141e38b16078c2e84783855a170a3c0c0df075e09d23bfcad90ded0d261a482748a3b14fc28e477d891e2cfa369c2610da500265698008832723fc3728909032609da072c0e50d751dee30488fe8ef310e47a547778f1e172216cc2d914c11dce79a8f468ed735740ee8d5e8ec3352c2f0475f89461d32206c6bb0a5610323accb270ec61c8c28d474d8a5a15ca3a4c6bb0965173e59385cf1776174215dccb505750d4601e80d083730d4401e81b88d5f35743578d5e8e8f2c8c0b18682839f35740e78d5e8d072c8c13a8675006e1a0a221c443172a111a354c5a90d3a1aa23a1cb230cae1abc2cc45ff922617fc482473f951a) (ReplayFast.packedGroup 6 0x1b14301447188e23d0a2a4c64f1d8215224e7c4811b1d27364948a30939712042f449938a8621062c082a48bfb264c2fe47b99d062704754454990821af22a3c83d1f02151a186cdcd0619151e79c8f4b0c1a1ee2239c5490a8d11c6238847304e9272641a82e4938f0134058866c900f2654283475b8eb61742283c68f100d0e3e283838e938b195c28d4931955624c2016c0330059270e4b184d6903b265456b881c935b17dc2fe47938f2620324d5c15d09050f1612483c50ae5269636186c504d123c659a8aab11e1261e6d7872b1b6117fe095816e884f25c42ff432d8b4a109c297832c8fa7244c3e949758a9a1ee21a3c40b0b020d1a437c9750b1d1cf64b389408e070a0413b461180061ae217bc2f70bf9177e43882768ba72cd428f85350ba5119639387250de621bc13b434783460a9439e42df8c220a92162c9ab134a261c23241b99356261c4d282c5068e1c0c0dc82df0bbe3b821a0c9a5130e0d0235fc9ad0d7d1af64d686bc8bfb26ac2fe463d935618f2233c9ab08cd0ac64c382b08a6726ac4c389a5058a14ca17bc987134a0bda2f5c987134a17aa2a0c987134a15022b6c9ab134a261c162856c8bc7261c2f14549930e26942a44333930e2694199432b930e0caa15dc987057512064d284808a7b26944c3853c8c33269430c400b934a002c6c08d96834726b40d142a5935a0a924e0c9ab1d3126fe4d28d7e937b26946be49bb93563a6a4dcc9710b762152285c0550e610e3e285838f083526de59a85d3170e115a35cc7250d71162e09385b2865b04ac2c542a1934a26ac4c3832d0bfa26bc15047b9935a184c3dc49b58e6612f451649b392da16da3b7c9a5130e178c24087cb066517ce2f9830c8cfb1b7c4d088ac84df1dbc360867c80b70b5413740298052016c23b49b19656129c17f49af9cc622124d6cf9315ce3e524d5ce8f1662229c748456b9b5215aa4d4c14915ce27d422145138a4a2cd429783ed17e6144a4d3c169164905060938140934b35cc3648d7493072cd44c1851093473b543684999907a3ce2180c3bd0601263e1de898e856b2ccc14f82b4932717dc2fac5f50a8d2646599829f0a4a1692184c29f0611263e01c830a931b196432e498b9642020c1de87dc9313261c66287a5065524064818be71201172613488510b910c6e18d8987993e02d465049858ece39c2368c8e90da1260e5d184f493032ccc13a829d080525fe590810912c1017602e896092fb39e42818e7a92f70c346dc8dcc92f339e433f8e7a92ef227c792462b8f422222113c2270b1915ee59983e505f1078e2bd81e28af3049c2114073872a01cc1ce4465858a119416f87030372177c772430d858a0c322a3c2c50a8d0c86162832086770b1431542e1858a0b82196c2c506590bde16282f685430b1419d4227978e15e2105c22704160a824b7c99512d729a451b426f84de25a624a848c8a47148c2b946d38ad21b4a4b0cb21006e0362414c8a310510f6659a889707b1256e02986f492af2cd439dc8a30b191a9e6de856b0aea1cea293cb2b0706149c2d486a6925312a420084228fa32b9430389288da71f445b386d292a7357435b8d5e921f1eec487847890f339e443c8e7a92a32cc44a384d68b97172c5d78598825704ac593493b9662251c49d45ff8bfe1a824a7cb310c520b9a4a5c00504ed24fe04d8448927b2ccc15a8495014302842d24837828e20da49dcb3112c624f249cc73314d205ca49bc08b117124d622883628b4319a42d04933895228ba498c6c70f5124be59886230c4124b62648172915b2cd4456858c925714bc292859087bb1ca438d42c59bb609446ec42c3858a352c6a942a98552170a0b9c53f07b9013e0b9804e839b210c16141c9839a072459f492991fe2f8c4804927946e2f0c5164925964e2aac36385ce92470af446685b2922f34dc2f28b231ace35a40e78d490bc12376570858e83c7078c13b47e584d6098438e478f91520f4a144c91705111a661b682770f7a2422310cb311146259c2cf461b8c42186c6d78db11b4e2e2c6cc45b583d216d2108c78f164609ec2d68269007a0842326c699164d192646e8b328c8f191c326434d869a1932197c34d0c910c36186832e85e70bcc6b542c5858a35b2326c7e50c9924763f28f2a866f11947668ee4866b0cd438183371cc11f9e19a8e5c8ecf0cd472d446588ca1f9a1a5cee9069509463b3825116411d9e5918767164d1c064cf870091fb2c84084884301ad1a5e44585ef0d2d1fa63f48b30809f02c402747db82ee1f6a1f3c3e70f09212e24a84a709522c8c3478a2e8cdb0b5c33645578a7e155a161c00d05850fde16d83f6817f053405f47d987fa212a383c8a50d2d19fe438850310f21c1a1fcc3f90cfd1d7e3ec8b248bf71b142f685fb064900264b780088d4f1a9c59543bb87761d7a178c1f905e1179630a85e48cc7198c59040ff811603fa427c6c5109d23ee56b857881f704045b480fa91ef258c59848f58946128459f48f395b6144a478c6cf08b91e0e59a856908ad0fde1fb878291d33b9c1a543db966a26841ed48e782f2239602885ac91c72c8401980d691c32cd44478aab0f171b1c3c548df911e2b6c48248d5911e0b0446a48dd884a169409584a90b2d14760f4851c91ab2aac3638828919f02fc13440cf81ae2d9c06748cd87e2)))) (q (q (ReplayFast.packedGroup 6 0x25b40604acd94d221f45164a47948e28c2564ca4f158f2de40dd49d980e627641ce4ac5857a02f4377407b810201ea561c96315ae1f1c45186fe9583096c3ef805103890c26595849506112afe156828a957b0aac496467b8de61b0433d47378d1e1cda4f7cf4b1e7220f447489ef1dad2aee5348926927f24fc21f4ab9820603f4305897315b6228c47f4a779d963b243b187650dbb246448f8b408c071b74301453386c600fc53b402d805a096a0dcc5330cba06e42b78ea094f729ec13a428d851a0aa255bcb3304ea0a6c2014ab58cc214da559cb2100720424069453d8a7a0c32558c96308f12abe14b8a90906320c4081441992c61062556ced3113d2aa601e80d6927b09b449b475f96660a7c49e4089811202743af4aa792ce0f4a409c813164d026659282750cea02644054a9f964a19d413a813d10152a7602a8854953718a431385dd870e09a420785dc9533020c3ee4a5f8b0e297a03ec08700f92a5e59984970af315e45994a939666125c20140db80e6036a1c8c771072110262048b3494b72c94261805314b512961e084a494c328c4523cbf1145d130612384c091cb096c203882f8fbe2392353cb310b6e2c84041882e8a872c940b18a60872f18545928d4b1aa6291a07dcd8d1b521a9a03ac543166101be54880fb00ea01bc1cb4a9180ca01b41cb4a8b92c61f1c42a4a8984d21e843404a8796421bf406c49df852e2cca051c13d1016028c222453d863618546a9833d1b1e14f44ef8b2694eb29d459841a7834e2c8a542c29d0ce9178e66287a50bc51cbe39783be950739344364a5784de058c591431592ce0c523b5cd5d1abe2c943b58a568fef2cd436c87f695031b642c644f1966a228c2784a7f80a6099442280fc8e9b077427644a5894a1d3253ec4a9092e25ba500c7c9087d0d3e1a782d1165628044458b30881314fc2044a7b89b229de1558448869f29dc59a8b2715560d3c47945078582141a1a7ca77111e2cd21a4c34f06911cf6445873c94ef29dc5958b33092a130c1f5817b0ad2123253cc36304ea021c45c4a779662222c500409b8136109404e808903890286050842294eb222c500409b8146026c0e24a73870e1682538c74307650ce632b833894df081435c4a4f84d6293a2d6c0b10b5929b6312826e94c307240e04a5f809e096a34fc69f1655296e13685848fa72b943e941f5964e195c2cc81f50a35296632b86fa92ef3b444bb877287b32cd436783d891e72cd436c88f294af075413a46998d5e254c34c469d8d3a09da09bc1d1167d04963d98276802f049409b801694ab09b41fd484f8c4e213a529cb3112ce18942c147739e6210e43b94a3582fe28d2528c09b0146202a527c1490591293613586f6948f1d843e5833c948b04f40ea875e948704f40e247198e321c6c5e440f181e209a2302c60511fd1d862f28761137927d604789f494831f2447f4937820e24da51dc6bb13f9199609e84530885192e332864a946b05dc12d45fd9b0636342fe8b268e6b266c39a40ff820e03fa519cdb9064127063b389c0820b1fcc59f825f020926ce4d98b3094572c8465a8988944f006c00c801d0d052896743863c944717d42ba8b2694372c9c2f58a1a943f156c7274a1b8aea17d24e6c9cd145921b6731855b13591196436846490c7363443143158c1224120d1c1a30629285e0848402942b24145e989029427182c4644a1186420cd21a5ced10695090e0598242941f1f9c73841ef9da60d2a03dc1ef00f5148e1278522941b07d413b4721976e1c8237dc6c10d72146a2fec5e713bd0ce636086b90df50ca61948338890312042f485fc9417218c1864a0997a61f4a503cba508ad090e12381630485281615d85e0938339c443cce87137d1d0675a86588bef27544e088790bee1d042fa4a0194022cc2501ce4d139128064b1895093ff3b0c76a49fd8f9212ca4fdcae310dd27262a589d50ab51a2657186889377093435d492381d20f3242dc9c91661005e00b801312450736009801503990cee09c814b10b50cd619d833485c30b8419a462d867618b2198c2e10c59068e0d183308653068c194463d937618f24fbc9bb1d5d26fe4dd8eac85e70bcc4df42c3858626fa190cdd3064126f66b489bc8c93257c324462b8c562cc2403ca69100d270e4e18b308cfb19f459a430186022caa4ebc3e302ce125c3c4425384a2094a44cc89913ad00b6058802c8fb71f6c59242b38f920aca097c12b025d268e01b81090396011c03548259d82268a2d1c9470b45012608480488b87182441242a7854e170a4fac36301f927ce0b2816104b511c62388f4093e336e42f949ef9d6a3af22a4ceb50a9127b633486c30e35279e4b186cc93731f1c4dc49e58902179a4f1cb310a87251c2df43478c1a150c1a341a98d721c6a0d3c1a916a6069a48bc9171379270674289c091e32cd416088f08d7f20f435f49e188020f9447849df8aea36e22c0c6b90e390a9620585430346160419882a50629257e59985a516de10924a1cb311286257c2df424384ca090a0a0c1610281274e11f83cb01720af248ec91d1e71177e73c8e7b10f2177a442cd3716462c946a581cf13a51fe64e088850ff1277673689d4822f045c08a49db9ba20c824ecc05f01890cf66b389bc85330cf414c49d78bde27424eace831381274e2f0848093a3) (q (ReplayFast.packedGroup 6 0x2c9402984c910012d86156892c96bb1264001878096b71da436e4b5985860c6c30a4b1b90322162578c2d102f62c4a531c053087928f6128875d047921d666d887519b1263e599829f092a0f8c050840306ae263a41dca63147a28e225dcb2500a620ea20ac26309760f242a2841492db2b1c16448b181f6276a433cd8301f521963798b550d111f864b687e08bdb22c42f645c98f861722431caf10d9520ae58d8ec882b30564588472f8f8e20aa155c2ab08a226ea31ccb3101521f72319c6330c7226bc73845e186361782242c147157d0efe43388650e5e12141df4801964a051c400430d9b8a218c1864b579aa60cf2190c86306412d563b886f295f7189c3148afa96a70084011801d1666149454c4b5186320c0a5a7c4591cad14761f2851c969b0a4420d405980b22caa5a5c7510b3d2d26598883505cd2d1e2928b35164e1b1c4ca8b14968b258c3df88fe8bef152c2fb4b0d9b4e36f2144c28904ed2776731855b13b917de58685f696872cd40f48460967b045454f470392a61c0a59dc0b316412ca602581cb038916362c68b34957f2ca4592487f90fe2afa59cc16d10bd2cde304896704092cbe4b3877a965b2c940298b2502862ca626482c88c0b28044834519914a1812230cb350a7e1182153cb270d9e1462147c28f054d1336266830e963f015439982c8963b16dc5f385bc96371b747654b1981662c82582ca4b16092c5e0eb8b3e962b14bc292845c8ce72cac1de803b0ce52c4e24a84c309191d8629583ab072517ce208844488bf0e1c2c6441d9662107222cc3411b0617a418d87610bfa2c9c2f98986807f00fc22c845f0fe50d4e435835316552c464b18854961f04ac17c41a584ea19d401b81a493fb21741c589fc961b26bc4ea466b9cda27543358e7a96172c940bf804d0f251cee59a844715ce1cea26ac4d508622c2601087ce960f02d42cf490b95ce2b5c4c14591932e164203ac075166120763008913121502e605c80331039070e59281c116ba070a582c68f148d2a9e3048ae5154d2c0e58082bf148d2c064cb8a368e071abc381876a95ff28bc57ec7e10581218e0f48b271b06218a2b9c2490ae52bee13487bf0b91262e590810713152be62c480030d9528264b18075911601d24f7c36d0f76222c55849df8d460e0a47dcae715b61182438c0251649150e30587b6894b2cd415e845a804b2ccc0128171092e0f8c05a8b21048e25fc2188b21048e25fc598801f10e110c626a8a5c82e314bc29288f28157299453586f2804b2ccc47d89d7092e0f8c25e80b50156006400f80211662228c4538b21166a11b42e982650f9e091c25281070a4a14ec1db80d9004a1cb44ef854308621692055cb3302e20f8c25e80b504ca2cc44518b21166a091c292897f0156297247dcb310ad22cd44518b310c52189c2b48b3505821f52438c02114e6258a396cb35057a13d224ec49d05aa1e2238fc6690b421ba438f41ad838e04a40d644e596660a5c272416590d21cb209dcb2502ca09b4026813a90c30a741d483928e832cd429283e5081104fe29f83e5027d1b5e3c38a47092a2cca35ecaf509a119167548ec30c8a231432789ef0d7912fe24f84ec868b0d1417341238272048c4ca8a690dad0d1625f815d02d60d122c6cad711f62f1c2c6466b93aa17dc4388e78868b2c8459587c712c626545348a8b145a28e443082d1068a1e1c1828b33053d12fe53488a312c61d044a78b210f8e2b5c50482e70b7e05740ad886110aa21a440a84bf02f62c9225fcb2504ca12fc029808f0cd623fc05984b115c20f2c2784ae184a2091c0f04abf829220ea504c8a312c605ac2cf4741932a167c534816b14591a363a08ed28d031a343404755816a1d541204a078c02244c56d888f1412237a27acb35140e13d254ccb3307ca2972539c59f0b7e02d41d387ce94bb2ccc13a84d915c129562928b328e2f05240a3871693f709b402981c492ab2ccc24b84d48f9f2c841b18a9904e90b5e59284bd0f9d00d659582d7006917e65918129038e069a2f6c5ed0bf20c923c4c1670f110bce1798d5d05860b1c69b8d351706357a1afcb2b10d60d7a417cb2116560ef44aa44a9966612a452e420388a6080a40ec011105d14f60968a728147028c5924333866614f20fac1f516451a7e34f8b228df71bec593472f84ae1cba3c9ca551649168e44585a2802f003c00b45238782148a2c8c88d0f251446447881c88c32cd4230851088bb2cd42c88be908b901ee1b4807a913b0b3c55f407d815e01f2252c24f0949180e45886028e431c8438f4735913a1cd2027c2dd009d22be3ba89fa867722bc19d46cb8d963b2247dc8fb16692bde00e80190ed52bd6011801f0ed51a1653186848d7f2ccc79086be95e713642ab450195ce1402501ca031655016624a805895032a0459a477b95ca1dea578c2830b112bbe0fc895e92eb3dfc4ba49bb88922ddc2224203964211441b18203049e26ea576c56907d60b32575c65915592ba635b84ec95c30a744af46cb9d96224436541bd9666021404184d90659045e1498394822b2c9413281bc8227045408b811309b1080e4b0866309b1080610082030b252b76083866285530a3c154474d83961d324dcca6913712b5614b842480ef01dc036820695a300e417f4abb932a2aea015c1c100560b22060cb310c4a) (ReplayFast.packedGroup 6 0x34d42f2488792fa221a31eca2500ae18f245eca05139506ee43c876700af26bc736402780ae009c0dd446b91ae3a82046c08d00a60d8c057846a916302e412d4185830a0112246c56907d61232418c733164a09b40a380471061225e38e8a4f0e3122160958b330a4a0ad2423c83f0b810c6e18d89bd1a961782269c4d3156d20c64b68b24903f2c9c4bd8574903707e417f419392c6064a40bc5a915d120362fa876b13951fde592805304ca023a3f8c33d0f960aea3f3c9cb0f9617a20eac67504ea075410144bb8e0a3662107cb2504ca12ea106c20d041e164a3f0c5e11395119623286b88f332294397478f9662258c452859e885310a45c884248f13264405087f08eff368c519473b828e155c39d42bb857626f46a58a048edf17944e78b671a69139630c84e48a7b179c38f861b077e14f23b4ca7316610ac61e982b08ecf3a244df47559d1227da31ece890c791d4e74389f68c671f9c319474f8fce39ca179c7670c65002e179800a85870b0c6c8471f8586364a2f3c2c300150d061a085e68bd30d042f445e58682363a18dc31b0bc9185618d861485770aec2f2470185a2263a0d2c1630349117e22f8b348de30b4458946df932e203236cc49712651afe44b89308cdb298c59245fd91422d122f6c61f0bd917163f08b3085330a64595451995ba2c821e1c15713dd0e265048b3085a71b243aa40b985a602e20b0c389166904860b08120819f033c5904227844e2cd21cbc6010b890e464b3851886772c74598401782ea005a137c26f063618541618917072222141e185fd142109be598833b0c4a09ba19dccb50636185416183970cda0cec1e1466d996a0c6c30a82c3072e0e44508833b0bf9197e4b388511281192e410881f0b2d172e4288a528677352c5928cc50f4a1dba170c5cb1b8a352c179833b05c2360c4ed8d9101f60c6c1cb45cb964a0c6c1cb85cb1a96211c66287a5196a1dba2e5cd4b05e60e441e185fd1421162e2a8867489cb186c27244dd813a13722a0cb591b8a0e446c982e113b6360c07d453d93b60b82272c8b105c113365258a2e87a70aec30a43c39b26363c2b543bf9b3215d458643918016364c30d41ad894e06b21c4c9950fed0e1e18d86150586002c6c18d910c3618b41cb80fa8677002c30d8d831b210bc60e481a68243050c09042cd8a82288a139ca83165508a67318e6d0ff108567908641118a1bc435f42038b962c8a06acb2107860352009c01316410516592826b02922b22091c4e514bd00d641a880c805b2a5c52f401395ae048c0098b31129e189c451896309ce2a6c2df8799117a085459386cf0cbe2a9440382f1105e09cc4ac40138026228c598401396462cc4599802d02460fac3e3801315ae189c3148963106a2a6c1c3800103f229a401a86cf164d00d64958a9704b6297c3f7803510be20442094123805a2ccc0098ad7016a2cc43128b251662228c397860b12c6267413f87c70826048c16a8587165629a442f88150d2628e2091c12d028a09fc1f587c70ad2048c5348193059a014c591820300a60d9c33b83270de9080e12d866d0a0e2caa0c9c9130325048e36f8693133a0fac2b4864b1646125c3c4402d964a2aec5998b2314d2265451689a7005a2c8c05a820307ca2b5c0168a6910f6048c1ef8b2314fa17e436c87c7071202d4114826d06762c8c53e85f90212041c4c0433b82d60154023885512e603fc4c04229805a26544b78ad714d228b43a9887b02460f7c55082290e9e002459187c7071202d419d89730d9a1bfc1df433b87be2d4c1b188c90c161cbc5984203965600ec14f83bd13622cc45618963131619fc366416b81fa25cc418402d96620e44380816b07be14f459189a70e9e1d4c592838900262b5c05a8627106a1f0c19d81f900022ccc4ca8aa10a5e2c8c46d8b2707ca257c0168b2300a60f4c05483c9078e080a1e9c4c901be29444fa836304da23243bf860b16ba240a016c8270a0a13f4266802d16662c8c05483c7040500b62878995154214bc59181f912be2c9c59984c914a22d4c4ca8aa1154a2a8c02989f506c609b4464860b03ee0f4c2c5802d1655133613883c909991c064ca8a2d14d11b664ca8817125514f64ca868f14d228b2288c4070e6e2caa1c8c39114d10e6609585a087231a4c4ca8a2c87131894598401380262cc44b1401380f60034009808106b209f429e860b039a13cc5938b31132a228c40d8aa50a221b6456b87c70722139c3f7838907321fd40fc870116562a6c15c871f10762d6a29ecb3100f609f456b878f05721b644ca88a3106a206c334853d0e361ba459343d396621a143b484d707a6251413482b90e3e2d544f6476992ca25741b9867b8ed219ea2bccb231666049c0b08579150a069a4fcc5f906c511565998a6913f211542d24ad584be09c43be48059656164c2be81f910092ad656a8b328a07140c17f468b956a2102020c27506c6010423440078ec6001a131c0b304c624da1dfc383077e1a2a49cc93916492b1e59284c9028e2d8c1368053158d1c26592826d0e112db601e803b0b2d2dae590884306c6020c4714b698c12259c47f4b398b5213b2346cea10cb61a32489cb3910a917162f88727122617125b3c1cf16491fe63fc89d4898b267c517430f879213141874b658b521aca2f7c0850bde045e1de811696c7))) (q (ReplayFast.packedGroup 6 0xc92153c6cf054d047e08f840c8d1b00445b5467b926e1aa22e4c68d1655095e12b867a87df17241344255890609520dfc3ef037d14462c38510834b06945914745948a2c920d6c16303590ce63ae83388dab1dc446e4485890a2c922f6c4970ecd158640b8b22893716843fd44938ac2124a16ec55d0935055e0ab8b26830b0b740c2442988522cca1a0c5e506810f0e36a85ec8173054c1e1400d801a02e2340c6290d011bc63788a728bcb0c6c2f24223966a1b3c56d8222893b1274223445d966a1b3c22e884b0855088e45682228a2f091c3a3435b86b6145a35ecd4b0bc51aa607f87cd12e62a72111cb33053e2c5442580730805009e01381091006088c06c43df87be23ca285cec91d96224436588630752071c4348a9f08ee1ccc285468d94961aa22ffc003156e1d143c385fe82ab1b040aa42159f0215d46cc85e70c3a1c7c1df862d0c76119c10a8879130a1dfc6c18d8c8cc3041c55b45f18212011c0b5448194d2249c4d5885482ab05542f885de82ab2ccc541815509a21bec0f184530d7906562648194886325e424040df81be20ca0c8ca9f032210c209dcb33025204ec2298ab504b514de1f2868f1496176c265883115e50cae7268b3308723cc47318ea11e420cac2fa82730d1a196444f8f250ee6153420581a3108214dc330865d03722bd457c49d7996a360c564433d85620cf2356cac51d51110e01f84c90a6604f42214645870619121fec3fd16c1177625385dc8d57162435586ac8a472cac72685228b5b080c0b78a0c83eb25c442e419782de065c0fa827687170e2c58f885e893b2b9c52089ba885b2b9450489de86af1b044fb430f8a7609c4187433f86ae0cfc04187608767275c292849707ea271c4c5829f05c6268c26c842d024e12741ac897c837f06fc1d9814904d61eda1eecacf07b905fe029817f05ba16b224fc49f0385296e5858a5a8d6b2c8c2d486b494b7296c03d8ad688e71e946628d8308e5286e7548a1b0ff12b5e1ff8b6104b528ce24c890093172cec4c549399006294413a40358c52214401a43e98c0e23fa0f2ce631b0610ea0a0c1e507d20502004c771001104860f881208eff36642ba877e8c8b1cc442e87c9127115ce2ad8e63130a28947988b3308723c847c08e5713ba015c322856f1d6a0852249c4930a5a0f042b949c1946615d23f0cd4b0fc109760b3825d03920b5a4a3ce4d1656398c2ad89c08a4f2cac4a3852695931e9466285e30fcd148e72b89dc8937126c2914ac5859a1fe24d7c68f149626ba4a5c6af12a6252a195c32b0fcd015e3a980570ea92b0e1a189a295431a3c5248a4694b3352c23941578eba05440ab8a5895372ccc253898b086127f635d89fc8e6b398c39a855b05ed29ce7318a0f14e52a5e0958812951717d43fcce591cda1fe20d6c247007606b24d6ca8313592a160118021110d2a0e0a781510bbd05560aa81570bbd29f600c801b110d29ce43c8a1f0375252e4a5876a94cf15d46cc89cf1b4627c46c189ca851f161c147827494c71f6445849b1965600ec1de829f0ce62e5c4d84a538d8218043938896949f1fcc0b5479995ca181c3cc4a1190a228422e5c5cb166115267c08548945b2cc4313878e88b332d459087a51b3211622d1c8350b450ce60a88157067122f65918d350d5e22f22fbc5f50bed288e02a8149037d28462fd8268903f279440f4a0995ca1bda4fbc6f30e4127d6538827693df15d451949bf95ea1abc57c40598a4a016206fc0df12bd26ce3dd86b8935f29a42418a38934f122c1fd41958cca29ea0c4c195031211da4cecd8301f51ab6356858893370a7c2928072931f22c44bec3bd01021fd2378ca0f0de125de4bd89868d7b14bc09584288877393c35e41bb9cae06ea21bc43708760b2235ec6bd0cd61abc4e546bd9c9e2cac736866b13aa1af44e5496f9d7a25da446c88d0dbd03167648ecb10c60eb41d28b1680b32cac14f839d0612016403980c48d5b1ab441541bb8e9e06ea4b6c65704051916750864492b3299451f8a3090eb393c66282bb0376395c43a85e5141524ce534887a907320e42db439d853e14941ce47f5853e14941ca42a78b9a0a9c04287f49263331472781bb10ea2d3a3e6c08b020e040a395c72b0a351f0659988cd0b491dee1d385be8ecf1e1c51847358bd217d47278b2b135a1af415046f190f21f343b346678a7614d459f45dd853e0c2a2d0c8a71661010605880408b1f2c8c24b85f888ab29a454544358c4a0e9c4d941cb8d2628ba025c1cb009601aa212cb3b1125103e1f586f084ab09a415c85a084a7299c56f858e8477021406a423783f219220a5c875054104e64b8877a8263013433c40bd857a08fa053cad902720534598840f1336029c2978b270d8e2a82053cb250272052c0a68b310bba103c4cd87c10002029c09c814b029a2cc42ee81f9081e266c3e083f515b22cc45348b33092a11543338192814f2cac39a80a700260b9a053c1f902f62b645988569165e1cbc3058265014e07c411f8b20814f09940bd8b33097a0fd42b48ac5017a01343ce82370476029c164808f0a1e1e6c0a4843508aa10944af8493025e094c098825492573aa475589ad1d42251c727444188822e94222491794ce237239cc0b30e71236e1208b810479051638e81450e351fc63d282b10fe228cc1908da30486) (q (ReplayFast.packedGroup 6 0x33141e987a5067a1c7c1df8d990aea179c6a585e30ede1dfc19a889f08ce368c59984391e623d4c7908e4d05d615cc4f88d83159108be59983e50a4a0a7c410864908a2114c26c83630072011c404874d010a01ac2e682f5161d010659a8b33008207a43a04041966601045958b35077a266c14f868f0a4a1d7458c811b166601045958b35077a1fd4042826f1c9e3a8475a81108237046c3eb81090646224a08dcb2b16660f940ca84d9080614d429d86490942128c01e87f311260c8c18c830682231d7436085711b063b746a58cb501cb398c2ba8cc507a60b0c1df8d99166610e479887a51ea63c8419e8ac91b1a1dfc6d1889f13e2119c5398e570c8639b4462864f0d52068c206860d1e96266447485af0c3a162475e8a830f71010659a8b3307ca1a3c2928a4b0996039408d81470e8204fc13689b7157a155c1fe8679045e24dc26c87a300821c2408883c9078e20b21a8c8cb0ea2150c23a433d85761f2c19e42b1918a27c432781bb0da108ce0298083020e0e6c116c06d08e908565998385120612620cdc64f11d2151a08dcea116621a3c5258a31145e039408d8e4d1b3233141e985750bce2ccc65a87a51a96178c158871f133a18b43b7877f05e6119c4298681107e258c59a84391e623d4c76e85251e423ad40cd8b5f0fde201442885a9033e14dc31f88c50c9e1aa40d1840d0c1a3d2c4cc88e90b5e06ec6cc8cb5198a1e946a585e305621dbc6d1857513e2360c564419b966203943478a4b1462214c340884d107e28b44ac8b33163228bc08d8b350a4a25b410a822d11962ccc1f38b3110a61a0442689630eba1b0458c868f1496132c1f2852508d2066c24d8b3110a61a04428827f114220fc58c8053149608cc0fc83850b2608941a8423396661d7458c868f0a4a0e54040825b04660842116cb3307ce2cc459a8525107e1d743608b191496046c4b688530d02213451689630d1e132c1f284f50f2e11a40cd849b1662214c340885104fe228441f8b1900a6292c11681f9070a164c10f8350845b2ccc3ae8b190d1e14941ca808104b608b410845379d9623b4765858911de1c9438c449b8936209c2e681f9108e25344a2886488d3014c23c88ff0c1626f437a84d9064e0be6222813d102d0856598896316661d7458c80530d1e292c26583e506460c7c44986f50212182c0ca84d903222b9c22288ff029204f40cd871906c61c9c00285ac82372cd459983bd133625f45988b330eba2c641f2884914961a3c2928963145a2134429868111962ccc14f8b3107ca149408d8851033609fc5b688e482372ccc2df88ff1042182c32489bd09b1039665a868f1496132c59a8b3308723cc466283d30f4a3d4c76e8ea11e42398c2ad8d4b0bc60ac438f899d0c360394726862d0c76119c08d87410642251c10a83e50aae114c0a38a4b0d1e1d744488af910e614dc3a18708842b1904462864f0d52068c206860d1e9626644748eb50b5d046e750855b1cc62ccc66283d3196a1e946a585e305621c7c4ce861b01ca3934316863b08ce2cd42928edd1ea608543b78a4b0d1e132c21c8f311e423ad417540e58ab6398c65a868f1496132c59a8b3307ca3b742928ea1077a09bc14f87f5073a266c31d808508ce282417c81470a7e1d042ab80c3045e114c26c8363008e2acc38484690222075c08d80e485f33a842ad8e6304de18ec2338b331b062cd41de87f5010a0a7c65a8d4b0bc633143d282b10ede0f4c38f899d0d1e0f9421c8f311ea63b74292875d1e4236643bf86c10aea368c564857113e23ad45398643118a193c35482f9034528266c18d4b0bc633143d282b10ede2ccc1e9871f133a2cd41f284391e621a3c7a9875d1e4213d44db86c90642366475a85710aea368c56489f114e6190c462864f0d520ca417cc40d0c1a3d2c4cc88e90b5e2be42c4845305db16a432442eb9c9a352c7508d990efe15d46d189470c86231432786a9034610343068f4b133223a42d7861d1d923b2c4488ebd07523aa43b589dd1cae27c42f58233167a34d210ac71f0c362ccc4ce855b1cc62cd41f284f5136e0c8475a8335113e08542b98ec91d962244533892112950b8e5998525077a0a7c1ce899b05d60b8c17682f90f1204ac0848047134601ac0ee859891e7242437f816b0be226ac47949f78a9a10324efc4bd02f60994396804d14a629c44208476915b3c94456419196660f942928b53032126f6084804708e926ae04183af073525b6041810715522012481c0030b52136432448f380aa21741c18283102f09d41d488328cab195440b48dd8ca6151a368c6a90b5e1b440d146ab8b5e1aaa368c6d10819209641282de915b3c8459987fb0ef218342068329081610e4329489f9cc618ec50f82f29083158413b41379d923b2c36583ad074a04da1efc6510dd20f7a41ec6431d7a231430e86ab8c9e23a4307899903463d2c35546e18dc20db44b98bd31426240a40bc60f1e960ca4355c60d05bd15b659185890d5625b2162c56d1da60b1219bced1066d0ac615889bc9007354c4de4653907a194a3fdc83d1e751d9e7618ed68c873b04321461d9d823b5a2f3c5e70c39002e005861c8c33186430e461b8bce186a3a3c6190c35183e7bf860e8c273dfc30942df9efe0b7a354cf810c1d16f67c08612881b3e0416f42138b3e084c2de4325810a) (ReplayFast.packedGroup 6 0x193c2f1876f0efe368c4a385af11d226647a585bd034610342a687731e4a22dc75e8ea913ba395c4f88d83159100765988963198a0f4c3d280411dba1d74599807f077a0e9c3bd8b2b067622845258835196a194419e871f133a00740fc829d06fa16542e0803d10d603941b18275008e268c074806a803b2ccc66283d30f4a01fc1de8b2b196a0cf438f899d16620e9c19d89630ef6228441a865104fe292c1db875d16322cd402083eb1dba149475a809301e60424023822d0c16007424b8096803b007459584bd0406165c0ee803d00d6044423d847f0f2e06fa088cb330b4a108c226835f025e04d41b240f3966633141e987a5196a0cf438f899d01262cac59a83eb0a4a2a4c201827508fa11ec00282a90f2e277a075c3bd0fe903a60ee820281cb2cac75a8130812f25fc0ce842281272cac59a8b3307d6008c4aa816f026101fe59a8b3300820fac292807f16662cd40208eb51cc62c646cc8cc507a615d42f384391e621e941f58edd0a4a3a847908a4b0ab632d419e871f133a024c52586c1166a2ccc02083eb0a4a1d744428495053e1d7c3fa839d12fa0b8c5b68403132202142b8830b003a042402380f316ba03ac1d8822d012e0ed2049ce4d0c5a18ec23380e503f20a741be876b026209d41b18047045a044404083851b0602447648d8d012618fc3bf8da3079e23144a3864f0b5e23a44cc8f4b0b7a068c206854d0ee63c9445b8ebd1d52277472b826513e203f42f48515023a0f3469a80e9134504467508e630ab633141e9871f133a36642ba85e71c9a18b431d8467196a292c3ae8b1908723cc43d287dd01ae34d401e8a2b0bca07840888589128e18fc2d788c511d2193c4cc8f4b0b7a068c206854d0ee63c9445b8ebd1d5227745338e5680ff2cac24a829f056a25f406d848905aa01fc22d41318ed63a84731855b1b3233141e985750bce3934316863b08ce32d459984391e621e9459a83eb1e420a0c4aa85891a6a18fc2f288c50efe193c6a5894708b211cc2d78e5704e623a44ee8eab0cb619644cc88b70cba3d2c79285bd0ee6068c2a6868a81cb3a84731855b166633141e9871f133a36642ba85e71c9a18b431d8467196a1b0421c8f310f4a2cd41f585250eba3c8441383951b0602146c685710efe368c10a89471d96190c2d788c511d2193c4cc8f4b0b7a068c206854d0ee63c9445b8ebd1d52277472b89f10bd21e0c69a821f12aa25fc54c4097812e0242020cb3114da2cc43478b33166a01045828b2b077a03944cd8130845b2c6423a41fd802e22c2072cb3100821a3c59a813116662c14595829f077a1a3c29287f5073a25f404281fd148e1e1c07241fd8d821a3c3ae87c714d2258c36a89cd1226217c550812b08ca17320fdc03d0c9104c64b18acd110103960728789020700e41a182fe81cb2cac14f840107e62334288830080831a3c76e8b33166a1494020836701ca051c29f826d020603941368b350a7e051c0208b31114e2ccc1f2868f0eba292c26585570186114c0988b1901fe02a408d413196622cd402080e516660f943478a4b0996155c26c814704da229c4b18b07004d040e59583bd053e07ec041810701160e4c58c8103026201da0fdc26f1ea62c645998b2b053e0ef47278b350a7e0f940fd84c9027e24b453d87d7063a01220fdcb33053e0ef459a8eb507ca10e47988cc507a61e942928ea11e42398c65a833d0e3e064453e810910122acc31d837508ce360c764863f01f6231432786a9034610343068f4b133223a42d78879130a0c84112846083232ccc1f284d90806155c3c384ca8237020c140801906c609b449e87cd0f9e03fc06b805512e600f40f08644822327046c189e481cb1a3c5998b350a4a1d7458c80e500a6046c0728b3116661d7458c8b350082229c347852514961cdc08882810106041c449863912e602a444080d7007a165c0f084ed0ca220d40fe81fb08f20ebc1c982fb0b260834286411b96560ef414f811b0106041c0c8411b96662cd459583bd053e149408d4191845a0e4a088ccc507a61e9465a833d0e3e0efc598868f149628c40728d990aea179c599875d0d822c6459a80411d6a229c21c8f311ea63b747508f2112c625644e18a6b109a25344a28d4b0de6178c117876f1c9a1dfc6d1862d05e6119c088800315ee04244498319134634d42b685eb0c7e0ac2088cd4b00a6132459a8eb516660f9421c8f31198a3a84790819509b2064457384f71a6a1bfc47f894b0c1617ac37a89f1064e06ec2228643027a2314365854881cb2cc45998b19166a0104453852512c622043f782eb16560a7c0728083020e0e4c47183af06b22ac413f82f481cb2ccc1758b2b053e09bc7278b35196a1d743608b191d6a0f9476e85251d4204443c38403021220240428d830ae2352c072411185d62cac1378e4f198a0f4c3d28cb5067a1c7c1df8e630eba2c646cc8eb51e621a3c7a98edd1d42352c2f1876f0efe227c4c2846705fa0424404808502210bf65958cb5166a2ccc1f284390a4a3a847908a9b09b234d4214812b02de218c31f88c50c9e1aa40d1840d0c1a3d2c4cc88e9126216ba17ac7bf10690bae59a8041166232d445389630fde270c347895916661d743608b191d6a0f9476e8a4b0bb625344a284cb14d61bcc175822f0106262c08380d70c960bf458742eb9d42))))) (q (q (q (ReplayFast.packedGroup 6 0x7459583bd092a0a7c3af82d10532203c1b18083072601b4116401d803a010459a8b3307d601842928569136d007659a8b31114e010403d806104da014c261801d0b0a0d644b1827b0b06189c4d7406180c22cc44b1406180c22cd4020807b02f6041c02984c3003a2ccc2928b310d1e02fc116806d0112168445088350d4d038e4d5847880c309945988061114e010400e807b0b061b043ab887f1696135c3908945129a21f4129883b0de501861328041166a15a400e807b00a60104599845b08da038c084843702ee2cec45c8061146a161c1f340e380f6010400e80e302f60102071cb33098628b422d8b3507d626bc13d81f3094a07c43fb828e818b27b4428407b9662258c00e8b35166601041f58525018a01ec13681470a7e038c45383670fde28d40728b0b0cf103960748a35028e09b44b187c70b060e2c26b881112c61f1c585879304b6015413f80e510a903a65958495053e1d7c03b8043156d038e59a80c504da010459983eb003a149459889b708aa01544d340438072010c3f54077810601dc1c940c596662cc400e8b3500820fac57280e3018903964f48afa81c7258c3e388a711fe182c59985250d1e2c6422a8a69137a220402a819310fa08b41418a39020e1e1c4c040c5818a010400e8b3112c62cd459983eb0a4a115436680550a2a2ccc1f5843301c61b04216826b086d038e5958495132103160bd8040803b1a3c00e409b9d5201fa049c0c5000604da03cc40d0651012e16d8784803b2cd4020801d14b62ccc02084bd166a0fac00e81470a7e030c0b9826d0a4a2cc44b1804b114e0d9c15982b707a201e40208b35003a01ec0258367146a2cc44538b330eba258c3f784bd07d6155c22981470a7e030c5258b07023624e203ccb2b138e19e4230856316662cac24a87ef09122c1c184880f124603fa025cb35003a01ec599804107d614943a081ed00962cd4599801d00820fac29289b7046a12f429f81470d4a155c061855d0ac62cc44b18b33089e114c0a3826d097a0fac3ae8a4b09160b5c1fd893900aa0a0408d8645076e09743a1404b96560ef424a829f05aa036a00ecb351666149400e804b0106041c03c80530126010459a836706d228d459888a7097a0222049cb2b077a0a7c116806d07250226029810701060a045998b350a4a1d745988b19045a292c449860b00da25cc31c80a901ea0e4c06b8a7103f20a7c01e859309da061c09240799662258c00e88a70fde012c08380831122008400f8019166a3ad46cc8cc507a615d42f38b3308723cc43d2804107d63b74292875d1d423c8458c87690b3e32d406b8d35067a26242f2803d0e3e025c2b5877f14e60cd444f85af08ce23a431f89990c8e194c7a585bd034610342a687731e4a22dc75e8ea900f2292c4ee85971cae221472640799656125414f89c713220e4c1ac878104fe0bd423c404b80822ccc59a852500961c045958053003a0d9c1b48a35097a2c6403c837906f60a74044836304ea08b444980d708de03d401781c502860d6203cc04116662cd4292804b0e022cac58c8053003a0d9c1b48a35097a0fac01682650136017c084818511260d6415e8323064e050c2ec85f30919017e525875d1666136417680e48097010459a801d06ce0da451a8b31114e12f459983eb0a4a258c3f7805f198a0f4c5998b31166a01043d2804b0e3e0efc00e88a712c6135c65a8eb51b3215d42f384391e623b747508f210b0615a401287f10126360c69a8335113e39344a385e90682119c32189f1118a395c32789dd1d523af43b388e913323d2c2de8329081a15343b98f25116e2ab47648ecb0cb20ea4436876b14b1017e5958495053e0ad44e3840306b200e403c87eb00be202a04bcd991b4615d43d28cc513e2360c3f3409380822cd43ae8b33110a0ecc325407f8c863af446287670335012e65a833c803b01045998b350a4a2cc458c801d00a6012c0418107046603ac449822d074e2cac4b98087152201b4525877b03f20a5c35388a10b2a20d401e827f02fe096a025c01d00a62cc4599875d1632010459a85250e022cac52580ed074e0cec314809303f20a742e08595007a012c1db83c1166614943808b2b00a612f41f5875d1662006c3328955027a114c29a853b088a01fc18980a910a219440ea8203083e199c12f874480970d8c13a83491126012c03580a903ba03a44284093876e2ccc58c8b3507d614940718093092e025c54c4093966a2ccc29283b701c60fdc59883a70e022cac52580530eba2c641f5869f04ca024c07240ed808200745998b350a4a1c045958b1901da0a5c14e8089012609d2076c041003a2ccc59a85250eba2c641f583f70ad21e0c252821f02fe1e8c0fd40e98ca21662072c4bd1666065413a898115ce001423f8a5313e9038e02984bd16660fac33280a10a6a11fc56a809a81272cd42b481850e590226525805316661d7458c84bd07d619944aa813d08a614d429d844500fe0f1c18e80930102038c0958597007a035c076808881c7105c23f8ad50efa07440e24093827a12f451a8265002e123456081d10ef901fe0298b3311261bd4086810b01c61df40448416803b00747508e6316662cd404180eb1656156c7268d99198a0f4c2ba85e70f4a32d419e871f133a18b431d8467112210e47988edd1e423ad431f88c51a96) (q (ReplayFast.packedGroup 6 0x245918b19003a007c030401b96622ccc00d840107ca2cd445187d480372c6400d80091646268c123805c80372c645988027114601dc1e083b710461dec05486290c4e25744b282c10faa2cc40138b330d9e006c0298009164613245a98163153e041c49e80671192097c138860b03ee2b6c41486bb028a111c55286f3050e199a03bc01b004e1b3c59888a300122c8c599801f032a2b9c243801d00ed007e00f8b0880ef014c26487c514b9007659984d516de062c0c785190ab213640408ab513e5006e0138b3100122c8c00d80e901d9006e598802700122c8c0748b31004e228c4b1801b00122c8c599808909b201dc598800916461b3c4b188a30fde2c1c04c84c7096e1ccc599808909b22cac0528b2b00122c8c123816316662cc445189630112136458387ef09aa29744af878716de17b443b8283038e07e40d586930d2a1d5c4cf803d0b260072076cb311146258c0048b23160e1fbc599849709aa05c2074c1091146258c583824712c101de22e894f00ed0296297852d0a562c5424387f3133e26845738ad315961f7441a84b3010a25043e4894d10be106c1c7875a8133228c4b180890132258c4518b3302d2253c03b83ed0db2135204ccb3302e20182044c01f00421da2030ca5d00462a7a00dc00916462d4c59980610032006c28b40619662002401380610e66228c4b18b07166614943f78b2309aa1e1c2f687a70d2a01da030c8a312c62c8c5a9876916a62ccc292801f027a057c0948453014a2ad422387c915ce13fc47f860b039a27cc04c40318ee627da013c02700a600245918b3309922cd45a985251632058c12382650242289c014801f020e29e423a80d90062096c1ac8aae805319d45218274804f2ccc0048b23004e059c59a8b53092e27e4598895512c62c641238871034a020c06a85b6804f2ccc59a852500122c8c7a98b1902c6091c513802700122c8c0b18b33048e289c75a8b3504ca2c6473185251a6e0b1c66282bb0e3e186c3d284391e623a84790855b0a163b7465a8a9b0bca39342b5862d0c76119c31f88c50c9e1aa40d1840d0c1a3d2c4cc88e90b5e251c4f78d830681009e54d8b2a803b28441c14009803a2cc400488a30fd1002600e8b3100120d1401482e680132ccc598801d0d9e258c4a7800900ee2c52004c01d00122cac0138b311666253c4b1829f077a09940bd8061008601dc5988963004e12f40048b2b1666125400e86cf07c62c6414f83bd11461d741118adb011101de25782c08087010c595406196660024595802707c612540bd84bd01d1009e00e86cf16622ccc013840107ca255c56d402796660184292802680c30074347806116660024595829f077a01dc013405f926e1324029819509b22b9c29c854500be26ea013c061028e1a3c1328b1900122cac1de801d145a253c1608027044501de0a38265163207a429f8077145a253c0c882c1004f26d401340619666007459888a301da0182088c00d06b2263a085c175001a1f641ac897d0fbd03b620083e50fa9018600e868f16660024595806101da1e1c42584c513422d22076c01d0d1e03a44da899f13422d22074cb3300122cac14f8b31003a228c0b885a508a202841b1896315b62c641de86cf0eba03b40de840307260e541d780890cfa03a44844089880606f41c983af072a02240a184fd14022422076c2651632000c02385f1045a1eec30586b9112d022659985a508a202841b181bd08060e4c1ca806d0f3a0d62030cb31003a228c599868f00122cac0b1817902ea022456d835900c22a02044c0890f0e212c26289a116910226599800916560a7c598801d114605c4211812b014216944b1868f04ca2c641de875d00e6022415385ff13650186516894f0581002600e86cf1662002445184f10026258c2cf40498e862102014c8a30c4e03b2004c00900c2130c5988b33003a0f8c451802904c2051c59d817b092610544fd810b0092075c2eb8973078e182c35d849c821724dc1558053032a136413a8ae70a7226ec0e9805f8f92293a014c00900a60184261801d0d9e2cc43ae8adb02f62c641328a530052041c033847514fe25cc3058757004a1d4438b81b3038a292c2b0402980c22cc400e80091496017c0308b31003a00a4004405f91462ccc0b883e30d1e099458c817b15b6014c26186cf0eba1fdc3ed843d00be07742eb874d022a0614101860b0b4e0d641ef88968053228c599817107c609945998b1902f6014c261820f0fee052402f802906a229fa02fc68f166609d452e829d00bd038e3bd80e281ff2314792864f0ee60a9207ac667074220ca004c01d100e0074598875d001209844b188a3160e1fbc07a8019003e00841408083020e1f343e780cf00aa0b9c01e8a4b0eae165c0f0865107062d243df885c81eb007459880611146258c583800904c228b44a784bd028e009c25e8b330d9e2cc41f184d905821cea079ca2d0b3e03b6009845e81d31efc5a440e5892a10aa044cadb01c617c426c407b846e164a004cb31003a104c4a2806100f6022452584bd0c4e18a44b1829104ca1d5c01287510d9e2b6c351875d0012141c53283570292070458f85610e861012044c17b00c101ee00e82e680c32cc400e868f099a26845258491106a0b9a00ecb31003a29b2020c7c70271007659a8b3300820fac292807b00a6) (ReplayFast.packedGroup 6 0x304009801d04c62c64009801d006a00b201bc5af118a23a4013403596662cc4004810711160e244e18b2b05de129c01d87dd00ca23241918b50805b00740048b311646004c0838b331632224c4b98053045a0f1c1e480650c16222c4f0807516561b0458c868f12b2250c4e18311129221945a5824504921c8438e86bb135100760098b310012222c4b18b07003a0e244e18b2b05de00ec12384b4804f3c845998f310872237200ecb3100122c8c347801d159a0b9200ecb3116461a3c4ac80091116258c5838013020e2ccc00d80091662222c5918389165609bc72782e50c5228b476e8b3313c210e47988cc507a61e9465a833d0e3e34d42f2856b0eba398c4c38f530ade3c846cc877f11aa368c44f89851b06055c0aa85e9144a27c472b8e6d13aa015c32088c50c9e1aa40d1840d0c1a3d2c4cc88e91d6a16ba00dc8e10a7e051c136808b1116270c4a483891656250c4f0875d12c61b0443281e9040e146c03886510622216c11287bf06c211e446085ce80272cc4004888b00262cd41ec83db133e216a009c00916621b0400d801311162ccc4f0802711162ccc499801d1656129c56184d905ca270c42d8acd111a1d2c0fc88d30659009e00d8ae500262cc4004888b1666258c3e3893313ce207400e8b2b094e00ec33f89c310b60bbc40d888c803b16442d1401b80262cc4004888b1666278400d826d028e14fc00e84c907fa04fc55e8a7b011a27cc594401d803614fc0048b331662222c4f0801312c62c1c1c489c316560bbc01389a310622acc1ad8355003a0934127885f098e28ea013c00916622ccc1c48b2b0026222c4f084a709b2264200dc01b165629d4004401b9666004c0048b311116278400d8ac3032a007c27084df0485006e66283d3003634dc15d871f077e2ccc6c18d8d0efe09bc6cc8da30aea1e940048b31196a17a44f88633109e3cc40098f530ade398c5078edd07120b9472786291cae2354736863d004e27540d68886804f2ccc21c8f210eaa1904462864f0d52068c206860d1e9626644748eb50b5d007e59984a709a500762ab817309b21f244d1835b10bd006e59889630012222c34789590eba2ccc4f080130d82099400d8b2b094e250c4e1894910ca058c00e80470a3604ac34d855109962a7a00ecb33094e06242c5847680372cc44b180750011006629f800309b2155c25987330f92244a009c0091662222c591868f12b21d744a189c31292235c46c89630d8221942e840098012006c5988b3307ca0062004c00916460074563801280332cd436784f080272cc40048b231666004c00d8b470c4a259c4408027048e007c04181070031007e59880130c4a295c00d86c100122c8c00e8ae50b86052433a82650385006619d8b1901a9004e01b800916462cc400e8b33092e013c00d802d0d82228c289816100262bb416e803500c6208c16d8019003e02bc4218067024e143c1fc403780362cc40168b330d82228c0048b23003a26c40b089950f52004c3428aa5154621142cf821306e6095c3058b1912b500b6004801d16462ccc59a8061092e013c0168035966614945918021004e15e41ac402d966a2ccc0048b23003a01844d881671662130c24b801b15ca014c52982dd0b1e1494360836300da18a431380b510fa00dc00c801f005a2c8c5998167092e006400f83b701060f2431c88a110a2095413f812b0246105c0d38423010e07241c080f7015900b60808035010e0d9c1bc802c80db0024599806100c600245918b3100320cec1d38b19003d00de00d8ae50d8200245918b3104ea19d400180370ffa095445087c30f1a17c4526827680cf020c591849702ce014c039839b052e01b41d583a314be049c0d381c9079209c407c40639646059c2c782470d05018659a800916462d4c0048b231666007400d8b3100ce2cd429280630c4e018405a805306c601dc45380990032020c00f863907820edc1bc80fd12be09c412f86ba81332cd40048b231666006c59880670a4a018c3138061048e1a0a03bcb310012006c5998b350a4a007403180670c4e01841b1887d016a18a402986c100ee00d45918b330032007c1db83c101060f2431c88a110a20ae41cc86d901c20bc203bcb310012006c5998b350a4a2c8c03180670c4e01841238682806b21f405a8ae501fa0404135860b15221edc0fc86690069019e03180091646007459a807700122c8c00e806300a6019a03bcb5306c601dc4408973084901de19d800916462ccc59883a7166a14941328247144e1a0c3e78073015e02c414b8b2d04b5018659985f90f0e291c34a848300c1019e26487c480c700240b18b2280c32c8c59985f90f0e28dc0e5873307de2944577402796660a7406f401d80362cc44b1801d11460d14079401d803a006c5988455166a002459189551666125c0b384bd16a61f1c4b18a6910be2c64123812110e215a40d2848d10722204031845a803b006c3e38b3112c629a442f8455001200745168a6910f61f1c4b1885f0d2a0ae4428848316021b7c26b87870a5208c4105401d959a291c10d88390462085c40a882f05b212a200dc01b16621894599801d07ca2cd4173401d9662006c00e88a30fd1007658c801d00122c8c123897e803b2cd458c8b330a4a00743998b31003610d40048b2309aa17b434986950b950076598801b086a))) (q (ReplayFast.packedGroup 6 0x119c00a80871c9a06ec3218e570aea13240298f3117121d046cc82651d6a3b742af856508723d4c7508d4b08ee023c0318a031d523af43b388e9069a193c35481a3081a18347a5891d116e1b2c0ed8092810f099444e8b2d022101be00a8ea1198a0f4c00484cf1a6a0aec38f861b1b8a042c726833102ea05e41ac899d13b60bcc233801317121d042ba8d991d6a3b7421c8f311ea61e946a58cb50bca282c0dd8e5700c6280c754807f1e41018e6e289d70be9005600484cf1646352c65a8eb51dba3a8469a87a5198a37146c1834107a60aec38f84e501f6276c44f84671cc610e47988f530aea25ec53986431e4201fc4628ea9004e1fe447482cd137e16ba009c0150012004c037817d02ea05e41ac8b31002a018c59588a312c600240598adb002613242678b2314960f942928a31109a038c234406f861e13241f2826501661ce412c823f0fee092427f806e80ef0c3c02983e504ca02cc39c8259047e092427f844311262ae41e38a3a802b00240598013061e13241f28265002a1ce412c823f049201dc27d866500dd01de004801501663b7439c824904b20f9475a8ea1198a133c69a82bb0a8237141e9871f1b0603ec4ed80631c9a0bcc2338d8d1686282c0dd86431cae36642ba84391e623d4c3d281ff196a17a42fa8a031d523af43b388e9069a193c3548329081a18347a5891d116e2ab4448865900da352c150406f8a66224c1e383270e91005600483e51686149405980130992014c267817502f20d64396801507ce0a5c156832300de256c23180910212025426c8133088204f40978ab480270024059806316563c842678d4b1d42331469a82bb0a8237141e9871f04ca360c07d89db1c9a0bcc2338d8d1ea615d403b8013001202cc598806316563c842678b231a960a44525826502fa28c44ac8a6b00e23ad47508063165639340048dc5198a133c69a82bb1b063634292817502f20d6428e8a0b1cae27747548d990aea28141e9871f01f6276c4a3854105e6119c21c8f311ea6190c75e8767065e193c1a589991e960d1c3b98f251dba013a03bc4211b32282c72b89dd1d523ad46e284cf1a6a275c2fa8273198a0aec1e9871f1b0603ec4ed8ea1128e10e479886431d7a1d9c197864f00ee3c943b98659068e07bc29840779656156c7318e4d1d42133c69a87a5198a371465a89d7058a17d457b8af504e61b2c32c833680e32c8c4158a770ada1ac45b2406d8a4a225407a876a8027018c0048dc5198a133c69a82bb07a61c7c6c180fb13b63a847268d8d07ca2d0c5058eb50aea15041798d9908723d4c3d28edd0025018e75080091b8a33142678d3505760f4c38f80b304ca360c07d89db0a82019c44f84671cc60a7c1de8d8d07ca10e479885251ea62c8c3d2806300da002413280671d42371466284cf1a6a0aec1e9871f1b0603ec4ed8541113e119c73183bd1b1a10e479885251ea62c8c3d2817502f20d6428e839d13363664505857514e63ad479086431dba231465a864f0bd217d43fc8ea91d7a1d9c47489991e961834205832913261dcc79288b7155a3b2c32c892112f2252c6a582f680db1ce42108259047e1b1c1288d991416143c27f857514e603ac1ce8f21010a15c465a8eb50bd2190c2fa87f91d523af43b3832f0c9e3b7447489991e961834205832913261dcc79288b71d962be41d683a5027a02842298447098e23d2033c00d0fb2042c05e40639d4200246e28cc5099e34d415d83d30e3e360c07d89db0a8236341f28b43141618cc2338eb514e6190c76e8cc51a6a0aec6c18d8d07ca2d0c5058ea107a61c7c07d89db14e6398c2ba8d991d6a10e47988f5316461e940318e4f1cae352c502843b1d523af43b388e90c8e193c3548329081a18347a5891d116e2ab47648ecb1122196449083a90ed610c2031cb230aea34d42ad8d4b196a17a42fa87f91d523af43b388e90c8e193c3548329081a18347a5891d116e2ab47648ecb11221964490894b05ed018679088ac809f3a8445b8aad1d923b2c44886590752203413940139e62119c69a82bb07a61c7c07d89db128e190c5958e4d1cae27747548ebd0ece23a4323864f0d520ca42068cb50c1a17a47a585f5123a09cc575400980260304004402d9d6a11e42d784ad11d23aa43298ebd0d5222dc0d18f25081a1fec3bc860c804b2314355401b8e221c4c47f401380122cc4009801b005a2c8c01282e4806b2a142ef83630dee09ac0b5402d95ca222c1a780bf13ce115442d89630f8e270c0b6888d132e1ddc40e88d111a60ce413b401d811a2b5a00dc00900362c8c009802505c9006e00984bd00122ccc598888b13c20d3c4b18b0705ca28b431488f1003a051c2ab853f02e6030c22987c906c6222c51682e50c5223c44e1896313c211e445f88c106720db400c891314ca006a00ec01300120b940128b31001228b417286291116250c0168651029a258c00e86c111161d743ac851b0e521b6c3c8890f0df500b60098009069e2cc442d87bf1cc6258c599888b13c225447278cb5145a0b9431487a5198a34d42f28a2b012e395c7368b2b04de0f4c19e871f077e1dfc44f8a0f0c7a23544e18edd0eba10e4798856f1e42055c0aa89d500ae1904462864f1d6a16bc47489991e9616f40d1840d0a9a1dcc79288b71d7a3aa42568478803b1dc434440138012) (q (ReplayFast.packedGroup 6 0xaec6c18f53002a36342da8a0b1b322ccc69a82bb07a61c7c6c180fb13b6398c50785750ade3ad421c8f211e621e9465a85e90bea396411480570b5e0cbc32786a9065210343068f4b13323b744744077944a18f402cc55b117500560bc8175166608741ac84f50a49004e00482650166004c0bd856907961bbc598801509e60164261805300ee2b6459987f71146258c3bd808c80ef00240098569002a0164598817b00ee2cca02cc013002a01640538009099e2cc45918799068a233a02ccb3308723c847988ea1002600240598265030615a437781f300b233142678d3505760c340bd84bd00b6393472b89dd1d52371421085751b061e946cc8cb50bd217d4139865b07a61c7c433832114e61d9c75a865903de26647a585410c66119c321832f0c9e28ac76e8eb51d4200246e28d350bd217d4139865b0ab63c84599808b02a2352c195408b9a6a3a8475a855b08723cc40278f250ee6153420581a30d16352c0484015802600240598265030615a437781f3166205ec1e58251099e2c8c04580150986014c5728b3300b2149452580bf012a053c0a9866d0fee01244b1869110a21dec046409581160024009817b04ca02cc2b4842103060f2c37781f3002a2b942c3805310fe2cc43648095114e0d9c3ff80c9117205ac30587bd0351025600480150126004c0bd8265016615a437781f30306161c1e58b3307d6123c12482590cce11b2049c0b3078e043444940158012004c05985690dde07cc132818300b2022c00a8b3280b32ccc1f585251656271c1de82d50ebe0d6402c40158f8e004c00480b304ca15a43778b3112c605ec57287990a4a0f2c2678b23017e29a45258015122616844508851057e09ec0ac8ae1057a1b8c14b86011466209a048ce4d1d6a398c2f481b90bea2bdc13988631319022e00983f5097a3cc47508cc50012133c69a82bb07a61c7c0bd856910ce02cc37783210a820c34319846704ca10842ba818303e636641e58d830f4a37145998f210872016c75a8edd165639340dd8e570c86231432780910b0e0c3c247808b0b5e23a44cc8f4b0b7a068c206854d0ee63c9445b8ebd1d5227242fa8cb50bd1024659584391e623a8469a89dd1d523af43b388e913323d2c2de81a3081a15343b98f251456013a02dc9c700b5004e0098b32808f06d40db843e8027004c00484cf1646011c55d406f853e149424c83ad000601ba023c009099e011c5918b2b14962cc400984cf164629a43cc8b02802b2b9422a87c714d2015400a80cb02d5011e0438046811f0a7c1de833e811b1f1c273816b018e21841b1408784ca042c3ec8b2d022101be47a8788808f2cc40098a6908aa01541de8525001209940598047114e0d9c1b487df07960052023c3e50a4a14542198047054610da023c3e50dae264200ac7c712c62b9423c816b0be2064c08380c70506218413a40138012004c2af856507ca2cc413280b3002a13e40378259008e014c2218893078e1aec25987c91571011e7508cc507a600242678d3505761c7c6e28265016601bc1e58d8309ca03ec4ed80471c9a0bcc2338b2b0026005427c8edd0aca0f9421c8f311ea61e944a38cb50682021c0a389770d4a395c4ee8ea9011619044ff88e9069a3ad43278ebd116e24747a5860d0816068c4c987731e4a3c82043c009099e00540238b2b1a6a2cc45158cb50ab6104c6e28cc505760f4c38f8d8301f6276c75089471cc6139472682f308ce363476e84391e623d4c3d28d99141615d42f48e570bea3c8433582731256196c3b388e913323d2c75a808681173b2476583a5075a1bf2043c60d08723cc4321804f01fd011e0378013002a14140438013002a14141de899b001202cc1ce8eb5099e34d4132806f079603ac65a80851b8a331415d83d30e3e360c07d89db09ca094459888a31dba0f942928f531d422c8c3d28e63113e258c233808d0012004c00a8b3112c614141de899b01660e74075808504ca01bc1e58525053e1e6c12884f911460f942678b2304ca02cc46586c70ae223cc3e484b308a613645ae8003008e022a046c08d0032023a046ccc505760f4c38f8d8301f6276c727898508723cc46cc807110ea15d436385710bd23aa432185f51e423af446287670c9e23a44cc8f4b0c1a102c0d189930ee63c9445b808d1559023e46586c70ae2126437c408d8b1226b432c408b89622852038c2bb1b1a366450585750bd22a2a037c013002a13e459888a30012157c2b283e5099e2c8c13280b302fa088403784430216224c45c8b2b12e6182c52584cd0ef616fc39f8a8f152a03643da823b120a081401e81950b9e1acc0018199141901be0048013044205f400a850509f22cc44518edd07ca10e47988f531d4233141e984cf1a6a0aec38f861b1646099405987a51b8a258c4ac877b196a14642f2856b13b60cd444f846700c62cac726894714960a442ed84cb1e42352c53580710c822314327806f1cae277475489ff11d226647a5860d0816068c4c987731e4a22dc75a8ebc80df17945058333028e030c3b540638a320f941ce8ab309b212cc05d8275027a111c39987e31321005600480130abe15941f280b3002a01bc12c806309ee110c44983c70d7612cc193406380123ad47508dc5198a133c69a82bb07a61c7c0378d8301f6276c2728d8d00262e243a08a0b0c66) (ReplayFast.packedGroup 6 0x222c65a85e50ad6276c44f8e63130a15d46c1834112f601dc31f8edd1646258c2df817d05ca018403287631cae39b479088c516660f9405982ef04422acc4ac89491ea62e2401a8019155613e4274828310ae016c2a787870cc101c61e582511a6a360c1a08e6307a60aec38f85e50ad6276c4c28963111615bc75a8f53164615d4030897b00ee395c31f8e6d1e42231403e86c7004e23a42d78a7300ae12b4038870b0e1a285203ecf31166610e43278f211b060d042ba897b01720f4c15d871f0bca15ac4ed89630ade3ad4731805900fa29cc02b846b13aa236454181e280fb16bc47480271332281c7a585df0c1a275420581a313261dcc79288b71d7a3aa449584ad0bea236446f85e909762492032c009099e2c8c00980150ad22cc44b182e500c202cc44585bf044205e40ba83891c9e0e1c6e28cc507a634d415d871f0f4a32d42f2856b13b6227c76e8f53171215d473183d31a6a0aec38f8cb50bca15ac4ed89850ade3ad46c1834112f601dc72b863f1cda15d469a8cb51b060d044bd856f1d6a0194363804680cb34d46c18b2300b22ccc00c835880c31f1c3e88480808f3c844628b3306b200d200cc43907ca3cc42ba8cb5068225ec1778963111615bc75a8e631e4223143278035140e2b6c35085df13aa015c2d788e913323d2c306840b0346264c3b98f25116e3af449585f50a3217a400c8d98806b398c01388e90b5e015c3a08070802b005400480b304ca004c2678b23006a05ec37783cb0d92094402c8ae50f8e2cc44458a69032500d600a87c70026002426780b304ca2c8c5348047002a002401a84cf16462aea01acb3302f200d40ba8358808f0f2c11f82510d922b9402c80471661016639289c4806b00240be801514d2133c5918059002a0024267801303d22b942ba8eb50ade331469a82bb0a8237141e9871f0166360c07d89db113e398c1868a0f00ee18fc6cc86c9164629a47908f530f8e1e9459884551116258c02a87d303261a641418d4b006a22f42fa8cb51cb208a417b80571d5616bc75e832f0696018476e88b680b301644c184f5001202cc132823d048a005448584cf164628f453487c7002614bc28f8b3108aa279c05c87991116064c02a816d0d721cbc27382830cae05ac284860b06c6043406480cb118e1bd414d8353111a047446788f502ba24ec17f40598bb62caa023c88b0325005600a8047001202cc377850f00b22cca023cb33002a002405980470d8e0994210801315562cc42678b2307961c3c128857f017209dc4a98f2108723ad42b78cc51a6a0aec2a08dc507a61c7c6c180fb13b6227c7318d8d1416283c03b863f0aea36647a98f310f4a352c65a80710e6a015c75585af1d7a0cbc1a5864f13323d2c1a387731e4a3b7445b404782ea05e41ac8b33002a0024059817d0026223c267826516461b1c5038adb008e28f4045807d0f0e019203ec0090166133c0098265002a223c0be86c7140e2b6c5918047147a022c555823d0e1e0f9459880b9032e09dc0958003011a01f426c842914a902360098009099e02cc132801502fa28c459186c71556011c11e8a07147a0924122888f15b6022c59880b9032e04ac0bc87df0ce20a541f284e30a7610a4211842f007e1aec14582850772104c17480cf12920214055892480cb104c46c8a970af5011e00a8adb0026281c363857508720f94790800902fa15bc75a8f53111e3cc466284cf1a6a0aec2a08dc507a61c7c6c180fb13b6227c7318b230f4a0c340f484ff141e366403b863f011a00240bc82bd043a005427984ff03e62b6c00986c707ca02cc0be888f1556133c5918b31052a02e4414895901221d8c3b2805b0f0e28643e080a108a20d8c2a78311124a215c35c819300061f24201804700ca11d2048c6c700262aac4148179057a0a5410e84f303e60f940be80b301221e1c49487c1014204ac22883630a9e0462048c009099e2c8c4ac86c707ca004c55580b31462065c535812b0852114c22883630a9e2494394872306e2104a046cb2b0a46292c02b8a310b5e2994197864f01161d8c3b2805b196a3b7c2f488e90bea26641398f4b1d5625bc1a3408b9646172432688f70d41016e4b1817d0166132c5188a6b0aa6237c558860b0f92011c259893f126a11d200acb33198a00242678d35057615046e283d30e3e02cc1328d8301f6276c44f80150dde0c347318a0f00ee004c2b78eb50c7e05ec21081f3097a060c798843900b62cac291855b0ea616bc790832f0c9e3c8421c856f1d6a15d46cc8f311b0600243d28cc51b8a32d42f485f504e63aac75e834b13323d2c2de81a3081a15343b98f251dba22da02cc00904ca02cc0bd83cb04a21bbc0f986c907ea12f40c18013099e2c8c02d8b2b1496193402c814f072e15fc393810f0a02146c370865106ba22cc45a82ca80b3149c5984015802615bc75a8b3308723c847a98f31198a00242678d35057615046e283d30e3e02cc1328d8301f6276c44f8d8d1cc600542108a0b141e01dc31f82bb07a61c7c6c180fb13b6398c6c68a0b141e15bc75a87a51dba231432786a9065210343068f4b133223a42d78057196a01c202bc75300b2015a00ac0130ade3ad46628009099e34d415d85411b8a0f4c38f8d8301f6276c44f8d8d1cc600542da8a0b141e01dc31f80130012371466284cf1a6a)))) (q (q (ReplayFast.packedGroup 6 0x16626c878101060e4a01cc52507ca34d41638d8305860ef475086091ea625c4731839d11960c6c07d8d8d09ca276c44f846700720e941d686bb11ea264201ccf211d423ad476589050c7e228c4628741004e282c01c4057874a01ba016c8a513a1007600882211662157c2b28b3302ea05e41ac817d077a001c3048265016625f41ce852513361f7c465801d0a6a018a00ac3e51665004600a8009099e02cc1328013000e00b412c83cb047e094412486c916622ccc1f2805715ce016425c8359002200cc1de829f06fe0ddc47188fd020e03bc08684d90806099c21488f502561cac08f4059800e002426780b304ca005401683cb04a208fc3648b3100ae2b6c5738b3303fd015e34b8609164617f415f8056805b001c00a800904ca004c0bc8b3116660f9401640579646016444c888b0c1217f418a84271222243401a812d0ca21e443ac851b14921b6c055877510dd00d63d080f0805b222c1ac85250f2e0c5446185d4802b2ccc0048265005a08fc00384cf01660f2c12884210d922cc40098dc51a6a0b1c6c182c3077e276c7508747066a227c23381f307ca01947a9803504f60134019801509f6143c2d08edd1e4210e41248f311cc63ad418d830d0de2190c462864f0d520ca4206860d1e96266447485af1d920dd4026826512e2018423b4015853e14941f28609077a2c8c1ce80eb0f2e016c04285fd0e0e09a4328801514961e1c05082ff13b211da01acf21053e149421c83e50c121b2412883bd1d4234d45918e631d6a0d6415e899b073a03ac3cb805b010a015c2b8800306361624186863f0de23ad424c8589062a228c01a40578806136c3c3812b00ad019625e82d512d1018602683bd0166238c237810701ce03bc08684d904ce12cc3e480bb08f209d41d681d30209016e292860901d61e5c04285fd0e0e0afa016c02d1665015e1498117104e1e5c0428014806b3cc42d7832f0c9e1aa4194840d0c1a3d2c4cc8edd11d100b60038609001205ec5988265002605e41ac817d077a133c591897112fa0f94292839d01d61f7c3cb851d010a00b430188a30d8e0c5448c892f05ce2bfc16086311492249c055871c805b0f942928797077a0e744cd8609016613d40ff85d3043a14ec1dd801d853e14941f283bd1566100c26d84a10fe603641748677051a1f2413a89010506027c04e83a504f201ba00dcd5d1abe07640364015964605bc2e6857109321ae43dd8900802705d40f8823e800f00242678b23006a28fc00a802d003a004c029826501662b94598888b12c61f1c273872f0b7e05ac00d89110e0a043c48b837107ae001a01ac009006a2cc400e84cf164615a402b404794962982016c009099e2c8c0238a4b1c9e00246e28cc507a6133c69a82bb0a7a1c7c1df89db05e63c845998d99006a2cc400e80130d7e2b942ba888b1dba15a47a9856f1d6a0054029826501661e9405c89630f8e139c2df8cb50be205ac25685e5020e119c50584710c7e395c0dd88c5005a17dc6c185e8808f0024267803516620074591856900ad00d6009803516560e2201ac01300120054598801d099e2c8c02d8009099e2c8c0238a4b16661e1c00a817b00260074534803513d6249a02dcae51666103c1c480350f0e015e3cc8a691605011e0bd817d003a291a01ac00d1662222c02982650166258c3e3872f0b7e05ac30582ef12b60c8c18c8303060a032414a82bd0471007600e8b2b00260e2200ecb33001200d42b48f530abe159400980151662371466284cf1a6a0aec6c18d8d0992024c13280b30f4a0f9402380351b0600246e28cc5099e34d415d83d30e3e03ec4ed84e51b1a00540068175003a282c3198d9904423c841f285751dba15a47a9855f0aca004c598888b0ade3ad413280b30f4a02e44b183890b7e393c65a82ef1cae17a4559874f0c7a17dc31f8057118a16bc474802709f2065422187b51171011e12c86bb0aae3664505804705760f4c38f80fb13b613943198f210aea3b742b78eb501720e247278cb51cae17a43a7863d0bee18fc02b8036808f014c27c844309661f2455c401d87ca1324155813f003900d659980090166005418780131662371466284cf1a6a0aec6c18d8d0992024c59182650f4a0f9401a8af1047a28f47a98249048a1aec2ab8d99141634d415d83d30e3e360c07d89db09ca18cc76e83e50aea222c2b78eb50172258c1c485bf1c9e32d472b8f210bd21d3c31e85f70c7e015c46285af11d2009c36388d9102604ac2928428807323a437885ae806b0f94187800d0992024c029826501660af401a82ad113a04241a1803909f601ac259843f03b6113c0d786fd079500d61f2830f001a1324049826501660af4156889d09f613bc0ca84b3087e041c227844d11721bf403483cb035e09e435d88f507890066292835909e90056009801507122caa00ac009002a15a45988edd002633141e984cf1a6a0aec38f826501661e946e2888b12c60e2417285bf1c9e32d41c385e50ad6276c44f80710012133c5918013002a15a4598896305ca01842ba817902ea398c1c48e4f1b8a33141e98d3505761c7c3d28cb50bca15ac4ed8985070e227c2b78eb51dba3d4c5c48d83068225ec03b863f00321b1c023401982f205d41ac80130ade3ad400480150ad20e2472783871b8a33141e984cf1a6a0aec38f87a51662) (q (ReplayFast.packedGroup 6 0x80c0ef81dd0f5e25b40ea4037889a1bf2015cb31166607a429288cb000e2cdc00780130c121b244b384c904ca2afc01b81490c621c6c2d586b9000600aa01cc7a10b0500de3048717157d00ae1f285250f2e2da418a87c91356136417c401783e2003c0f98a62802700240038f31166205f40b1817b1ea63c845998439001e004c5958e4d12ce2c8c525801502f207cc3ef83ff002e222c29288a7052e209c0f48d831a6a0b1c16183bf0aea366430c8dc513b60cd4179888b1d42119c76e8b231d6a0c6c1868e570376190c462864f0d520ca4206860d1e96266447485af0c3a3b2c4488ebd1242246c754894b0bee272c6a585e0802f2cac0f883590a4a1e5c5b48b23109a176a00ac92f15fd004e0f981f114c5003e00389710012003c595801313721b3459880151646005c13081e9098202d402d841d09062054369896a802f18240208ae50a42031200ac007002d004e00484cf001e2cac1c48039000e2cc400e86091a6a0b1c0078b2b1646292c72689711d6a00246e28ea1002616e44a9816510d216a453281f51a9615f43df85e116ae25344a28061139e1c7c379856b0c36276c316889f128e119c3218015114a228c47588f9057e3b2c3f28edd009a16bc3c888e904a20d3405988db1ea6009a00ac007001e2cac5918b31002616e443481f50f7e018452585a90afa25144a68971029e054401c801d0c1200ac2b4805b0c560afc30b8651033e167400a84ab0c8a0f72015c0090166001c5918a4b0472094402d88890c461e42009cea10072001c3048b311a6a0b1c591800f1656156c7268e631d6a00246e28013114a228c45088a700c20afc01585691ea6185c76e831b0e3e186c198863b08ce0134428819f16663c84292899d0e82232c4ed871b128e1c943218589006d00ae01c84f50a4a2cca009cea1000e2cc400e86091a6a0b1c5918f31001e2cac2ad8e4d12e2398c75a80091b8a0c6c38f861b066218ec23380130ad23d4c76e88890b7e352c311894d128a17845998f210872018c36389a50bfa2b3c386889b077e273c4ed8a0b128e00aa031c00f16562c8c00480130ad2001c5988b330a4a10e47908d351a9617844b885bf128a253476e8f531d42398c2ad8e4d1b8a0b1c18d871f0c360cc431d8467007200747988eb500c614140328acf1136273c2b589db128e01fc75485231b06207a032c05b16660f943048a4b12e217f459b88ff0c2e18ac15f86b90f92067c26581730e35018e02d8b330c12232c2fe8b370c2e18ac35c8011033e1d0438d404d8c461fb2015c5230135004e0048b31016600e4003801d0c12003c5958b23149625c411c8b3307ca23ec2fe8b3700c21ae4015823f002605ec0be81790f5a256400c8359151a0a44337824b0099018636286c3134a016615f85bb151100e60078b2b07122ccc1f28f21001e2cac2ad8e631c9a00246e285751a6a0b1c0f48d990bce0cc431d8d8305860efc4ed8985144a2e2436480070c122cc45918a4b12e23ad47508525128e190c01c80030b72254c0b2886906fa16a439981f51a9607e42be87c90f7e17845ab83a7129a251453389cb0156148c2fa8ea904e63af432c876703de0cbc02c88a711f201cc38d84d900c501665328733166614941f286c9003a018428784fb004e10fc3158f53029228841ea40399d6a003c595855b1cc639340048dc50aea34d416381e91b32179c198863b1b060b0c1df89db130a289475089470c862ccc21c8f2117122cc4798805911463b74462864f06360c342918ea91d7a1d9c47489991e9600e42a687731e4a013c6a585e080c705242aa40618c121e5c41383150e3a1db436e40599d6a003c595855b1cc639340048dc50aea34d416381e91b32179c198863b1b060b0c1df89db130a289475089470c862ccc21c8f2117121b245988f31000e0c6c18685231d523af43b3832f0c9e3b7444488e913323d2c02c8adb007215343b98f25009e352c2f040598c6200fa026c60915ce0dac18a8b370eda0a2201fc609166e160201cc5bd00f100c64cc8ea91e963af42de88b706523c940184033911623ec4618314805729bc3f2401d94d622ba007c007001e26e400484cf16462cc400bc041017e2142008c92f0581003e00380091662133c5918265016625c400782e5111616fc00b8b331662001c0078971111616fc0bc817506b2001c30489710021005e1e58251111618244b888d71186236408c89070ca21efc3d04011918614944658904801f2ccc00484cf1a6a0b1c13280b3003a0f2c6c182c304a209641de8ea1000e00445988edd0ad23d4c2af8565171225c475a8dc507ca149401c80170b42141427b83671102013401986310c5e0c6c07d8d8d09ca276c44f84671e4200ac04283751d9218fc4628027001e23a420c85af0e6629cc4008a0a801f2cc44b885bf04f6016c59182bf0c5626944ac86510c96003c5678ae30232173411587230de61a1c14289fc801f003c14f860912e22da438b87c9096610fc22984510e66132c34688590f0e140a015c033001e0a7c1de88e3072623f4083810d007e100c25988f50f920eb423c401780120994059801d04b20ef40088b311dba157c2b28b890ad2133c00389711b8a0f94292829f0072168427b8359110209fc00b81430c5e1e843df841908f21ccc223802b00b1016e598861f0f1d) (ReplayFast.packedGroup 6 0x133c000400382062caa000c009000207a43698b23000e003c5988967000a02fc00b87a100062cac006801b114a167a001c583008e1a4442840019646001c0078b3112ce00143048ae5017e0054595800d000215a400b87a11666006c13e88a50d8a17ec59b8315064a037413b80030031006e5958b33053e14941de82bf1102291c4be839d13361e1c46680db0f122e5c5684019877a149414f80eb10c20e4c1b383af03fa09d200bc8a1154d0006004800f002a2cac00680051646001c5998001002e099411f40178a4a003c006800502f605d455d835902220fc422b4001817e2b943048b310d9207c40f982bd01ba0d640008016802b001459180bf000e2cc44b380150ad2011c3488851154e00e200ac009000a2c8c525801b16660054132823e802b1494525800f1662001405f8ae5000e18244b386c901ba006413d800d10a22a9c3bd8b37062a1e844678a111102197c1928277129a16a400a401983e607c42928a4b166202fc5728609119a0af41ac8001052e1e844138019057e00d452384990b0e0abc480401b82f605f4523401992ce22942c14017852e101c00b8019057d0056595860912ce20141cd8883030205b410c891f002a18da00cc02d072217bc27582ae802f0b3c1498001077a18241ce80eb07e20214157802d120200d424c4005800a2cca00ac76d0eea2d02009c6230b3d00160038b31000a003c00b8ae712ce01d4595888b0c120f942648013002a050c3024017800e2cc4002888b062a005644588c30ba9004e006888b0a4a0ef414f8a6306b20204465839f122a0c52002c009099e003c00282610026014c24240058166004c29283e5001200142af85651712001c5988967001e132412c801515ce232c33285a10036149400a88cb15c62b3c56d80130aea099400480050ad22cc40038967164616842df894d128a226c525800f1d4210e476e8b89048209440108b2307ca006441081430b6604ac00b40219d6a00246e28d35058e0c6c38f83bf13b614f46c18d8d141618cc2338e4d0376395c6cc8f531e62352c2f089cb0bea280c754807f1e41006e59583bd053e006404781430b6610fc22386a508221f2422781130d760c1423c831d074a0f8200bc49f0b3500560078021002a004c2ba82650012371469a82c7000a15a4598800706361c7c45388a3133a276c29e88a51646228415f8a4b1462157c1f285250a2a366475084391dba3d4c798800f1d6a360c6c68a0b0c66119c00b80191c9a395c0dd86431e4201fc4628ea9004e280c47485f50b5e224400d87e08043021c59540198fb2044200bc27f02862c7c5444015800e18241f280051662003c2648315166e2da43e487ab002a13e428286c7087e26ac0a481950c221c6a00ac009001e001400982591662001c18a8b690f92005459582651a6a0b1c00480051b060b0c1df85751b32179c6e289db066a2cc40038b690f920c54750860907ca259c00784c90b0616fc3d5831b1b1a282c3198467002e13dc21f81490c621eda00bcf21001200142b480131b06096469a85251d4215d421c83e51dba3d4c2af8f311d6a371428a89ab0a6a01b400b89ab001200145918a4b1712004c120825104b20f942b2800f12fa03ac1ce87d91042015c45880cd018e0e9439281eb0342195c2d88143150e077c0e140179c9a395c0dd807f1d52280c2fa89cb1a96178200ac3e50abe159426487d9077a04440a1843f088213dc35d83a50739004e2ba8d831e423a840048dc51a6a0b1c1f2817902ea0d6429280051712001c59889670ad22c8c007810b1656292c0be801508120c6c29e8e4d0e3e26744ed82f308ce366428a84391dba3d4c2af8f311d6a36345058e570376190c03f88c51d52009c50188e90bea16bc448801b1396352c2f04005801200140098265047d004e5998013000e2cc4002817502f20f9444c803300322354311873c80270024002801304ca08fa009c007000a2cc400780091666058c591817b02f22df40ba817d12ce019c00c8b2b125e292c57e8a2e800b2cc400b8005000e2cac4b38074800b00242678b3308720f947908ea1001207a42ba8d831b3218646e280171c9a0cc40f8800f03e62cc459580070c12259c2648f311d6a2c8c69a8a4b058e0b0c1df89db05e6119c00285870026168428784fb06ce0d643328edd016e061447386cb14f600f431f8021118a193c01787031a960c6c2f0830d1396395c0dd85f50b5e280c0184013801207cc00781f1000a161c00b8b2b00262c8c5258b330a4a0f9459880070c121b2426488cb009602dc15e827b00a2239c01581bf007a22944508851057e1944108859d04a21adc4e987e50d7208341008900806323a4018402f84121ecc3d8820d0402171a002cea1001207a42ba8d831b3218646e280171c9a0cc469a82c705860efc4ed82f308ce2ccc1f28f2103e2003c0098eb51ea6001428784fb06ce0d6405b802f06360c32017cedd0cca10e42648f310376190c462864f0d520ca4206860d1e96266447485af1d923b2c365836f06ea0e941d68045005e0c7c191844904ce00dc0684005801e014c5998b310056228c0ff853b114a2c8c004800f0026228415f83e50ba6001c0f486090992149446581bf002e2cac52586c912ce02cc132873904b22afc12881490e2e158438d86350d722a24002879f0ca2))) (q (ReplayFast.packedGroup 6 0x665958e4d0ab6278c4c28a251d4221e43218019133e268479087a1118a331400e864f0f4a25dc2918ea91d7a1d9c47489991e96184c0d182df0a9a1dcc79288b7155a3b2476588910cb20ea43b582731a960b3200cc001166a089c56d400d8006001400880150012371469a8001166a2cc44518cb506360b1c38f8d8301f6276c73185c5003a25dc50784e5113e01dc79087a5198a258c010841308723cc476e89e31d4229cc00684bd14422c6c02a8800801b34d418d82c70e3e03ec4ed8a0f1d6a2c8c7a9883d001a352c3564011800223840048dc500023ad459880211e6200140a38b35114602cc00182611b062c8c012899f057e258c2cf82c102ba004466287a51a6a32d400e89770056056c20983a708723a840038019008612f450e8a2109261cc458887c90f7620dc4dd854509b2044c140866304a22b8434e402b9a6a2cd459888a3196a0c6c163871f01f6276c7318a0f09ca227c03b8f2112c6104c21c8edd1646292c2ad89e310322c6c2658ea110ba155451088790f7611447a98d4b0e061ab441e402580022cc459a88a3044e2b6a00ac001166a2cc4451822715b5001669a82c700022cd459888a3196a0c6c38f89630b3e104c00480b3004210e47988edd1b8a366429e83bf11c22b6c4ed8ea1044e3c8444f8467133e26843d08cc50f4a17945058005002a000459a8adb1662258c451859f0012371476e80b30826366469a82c7196a0c6c38f83bf13b614f444f88e11d42119c11389a1133e1e843d28cc50bca282c002818d040a008479884391e423ad45398643118a193c1328a2b002615d40018b2300562cd4470800715b6258c4518d35058e0c6c38f83bf13b6398c2f28a0b141e3a84539853d113e119c0098aa515463c843638487044e366401084391e623ad401280551a9600b47a984bd145212541648423029204ac38d86e70c9500b675a8d35164620f40068a1a8057393c00b8e571ea603942288d4b0e0607947548d831d7a052c3b3865911d22ab44cc8f25005500565958e4d002e3d4c25e8a211452360c00a402b9e961dcc4ba400580423cc421c8b3515b63c8475a88e11d4229cc32188c50c9e34d445182271342267c3d08a2b198a15d459182c1057e056c0ae802b11c23a845398b351146004c5528aa315b63c843638487044e0e9c65a8963004210e47988eb5000e009472780171ea62874072849508a2114c211812b0b2e094428c80048057148c7548ebd0ece23a44cc8f4b0c26068c16f854d0ee63c946c1804e804b398c69a8b23128a2c6c5108a6b1ea6352c44d8a1b1079003675a8af50d5e134457c800c802f398c75a8016803b33143d28340802b000459a8963132a3cc421c8eb511c23a842ad8e631a6a0b1c6cc85750bce00246e28e4d066218ec23382c3077e276c4a386431e4200946c68a0b0a463aa475e8767065e193c0098003002a32d43e4802b0c0e2b6c4b186e515462c8c52586c7005a00741e18165007e1db437586ed169a0124017871a8057352c7268e6308723cc475a8001001237146628ac90f4a028c2fa82730cb207bc4cc8f4b0c26068c16f854d0ee600ac792402f94461cc2015c337058a2bdc36540259a6a0c6a00dc8a3044d003643c800c800f0a7c599400380022384599800116622cd44518007003600944cf89a10006000459a80071662228c00d80251342267c59585771d42393c004817b1ea634d46e2802680070004010814709920aac595829f166a228c1de8b7d02fa02cc315826300062cac25187e30942213402f85f115b5000e001802b04ea13642968445082e017c18b84dc8057000c2014027966a228c2ba8d991e423b7401084391e623ad417082c70c5632d4662831b0f4a1c7c2f283bf1416276c72b81bb05e61d3c31e883d1d5227542a585f51b0617a2012c001166a089c56d4021966a228c4ca858c8037001c0008b311d4200240bd8dc50872360c00ccd35058e2cd465a831b0e3e3b745918abb1e62398c75a82e11c9e3d4c07d89db113e119c00c899f13423c840078cc50f4a0d044bb801680332cd4451822715b5005e72b8a731cda190c41e88c51d52193c4ea860f14fa2a0c0d188631049005656d83e8801f1e843104007800e2cc45918a4b02fa05ec0008b351462213441f8a6b14ca228c0598963166613345be86c715b6004c5b484870be223fc551860b0c0e22e41608413020e169c4a284d9071a01ec14f8648801b18fc012400787120024007822102fa2c8c5258001166a2cc4148817b14622994535800d1a6a0b1c6a584cd000e200c38f861b114602cc4b18e631d6a291c59984391e621ccc79089a109223d4c5be8dc51d421dec76e862b198a32d428c87a50bca15ac4ed8335113e119c31f88c50c9e183c0d182df0c1a3d2c4cc88e90b5e251c3788ab314160ccc26c81471aba2bd44a986af093a06c425840138f162cd2007c389001205f45918a4b00022cd4598829102f628c45328a6b001a34d41638d4b099a001c401871f0ab6228c7318eb5148e2ccc21c8f311e4226842488f531b8a3a8476e862b198a32d43d285410ede18ec2b5846713b618fc4628655133223a42d786f112ee360c1a0400d964629dc415856d0d622ce2003cd350bc100165598274800300242678001000a001c5918b31017e259c44580171132004c13440018012) (q (ReplayFast.packedGroup 5 0x28ac26a89cf092e282c7a98016801b000459a88a312c61dec36380050802000c123803b094e0a7c0094007800223845998ea10006002c339855b1cc615d46cc8001166a18542f380091b8a005472683310c76119c21c8b311dba3cc4363824702c6073c20982e715b6003400288a3074e02d465a8487001e33143d2826512fe0cf428584d50e3e125c1df8f530d7a276c6c18006802b000c00586730002091c01d83bd002a1772007cb310b8a003a00acb31166a1b1c1738adb001a228c05a84b500ba121c00f400b8002002c0108b3080170004470800b080200040028b308017002c59940119a6e0c6a005c0151656156c72684391d4200442448f531e62398c0008b350aea36640048003048e058c0e78dc51a96002c198863b08ce2cc476e861516ae1c7c1df89db05ce001445180b5196a267c4d0862b0d7a09944bf850b1b06001a00ac001166a1b1c001824700760ef4253829f00272cc41738adb114602d425a80d3090e285a008c0090e2a000a007c99f13420164160400d966a100456d8b33044e0f8c45588a90c2d000e000800308020014598400380062cca003c5751b3239346c68a0b1cae06ec32089cb0bea280c75489ff11d20d34327860f03460b7c3068f4b13323c82002cb3515b6006c59a4003800600145b180011662008459a88a31dba3ad40048dc515b6089c4cf89a1001e00447278001166a238400380050aee2cc44518adb044e26844cf86c7090e3a840098d35001237143158093001a3d4c013400f996a003c66287a51b063cc421c8f2111c23a8469a82c706361c7c1df89db1b3215d42f38e4d06621794505863308ce06ec32188c50c9e395c59185e90bea280c7548ebd0ece23a44cc8f4b0c26068c16f854d0ee63c9445b8aad1d923b2c32c891b07521c0c6a582a08023000459a88e1000e2cc44518adb044e26844cf86c7090e004c0028003001e024c1328053001a2cc420982e7128a20844b18b2314962a945518adb0d8e228c55f844b0292004415f818d040a1c6c35c86e90dce1ad2008cb2314622564535838d097d003605983bd00022cd4578870101ca159c0418761006e1462002c0011662008421c8f31166a228c76e8eb51a6a0b1c0048dc51cc6258c65a859f06361c7c6c184e501f6276c44f8019000223840068e4f0006001400880150012371469a8001166a2cc44518cb506360b1c38f80b304c2360c07d89db1cc6171400e8977141e139444f80771e42258c2cf818d0042051c20983a708723cc476e8ea1000e005c7a984bd143a28845148043093a13641408083020e19ec3e6851901ae1eec02a8251007a1cc427681e10a19) (ReplayFast.packedGroup 3 0x2c9c5908b251666002400182471662000459a80b308260e9c002851912fe1004003816304c209040f38141001614bc09d8a5c8017001c001816304c22cc40008b35048e0b9c1698794800b00045988004800f2ccc0038003166213240008b350d8e091c0b18adb000a228c4b184010166121c132805312fe0224014802314b9001e003800100422cc2003c00111c22ccc001800b0ce6156c0048163048e001c51384391662000459a8ea11a6e0b1c7988e630d8e073c6e28adb000a228c4b18f210802267c4d080110166121c3bd871f0a7a0efc31d89db08ce00347268edd0c56))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400081000808400008040001000000000000080046000000810000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400081000808400008040001000000000000080046000000810000080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400081000808400008040001000000000000080046000000810000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 59, 85, 86, 90, 103, 156, 174, 183, 202, 207, 215, 228, 235, 250] 0x400081000808400008040001000000000000080046000000810000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j5.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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
    exact (j3.mp hpred)
