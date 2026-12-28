import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x15deb4566)) (leaf 0x15a2ac4682d)) (.fork (leaf 0xe615c29813) (leaf 0x12222408809))) (.fork (.fork (leaf 0xda0c416825) (leaf 0x1be35c4b857)) (.fork (leaf 0xee1cc31833) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1131c7)) (.fork (leaf 0x101163) (leaf 0x11f80e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1d239464869)) (.fork (leaf 0x340580a012223846010) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x185703604)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xf617c2d81b) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1021f43683d) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xde1b43584b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x14227c4e899) (leaf 0x141e7c284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x16ced229c)) (leaf 0x1ea2d452895)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1dc33837) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da3446688d)) (.fork (leaf 0xce18c23827) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1722844c889) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2023045f8b9)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ee3a473867)) (.fork (leaf 0x13a2444688b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1b42682d) (leaf 0x12a824))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14ce9228a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 49 5 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(prev h 60 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 53 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x164ec2298)) (leaf 0x1e22c456891)) (.fork (leaf 0xee17c2c857) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f63746d8d3)) (.fork (leaf 0xf21d432855) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b63346588b)) (.fork (leaf 0xda19422825) (leaf 0x121892))) (.fork (.fork (leaf 0x10210418821) (leaf 0x2023c4778d1)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2bf)) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1d239452865)) (.fork (leaf 0x18622c41803) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1a233c48851)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1822844e891) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x152874)) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0x1b21e42c857) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ba3546685d)) (.fork (leaf 0xfe1ec3986b) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a233c6588f)) (.fork (leaf 0xe21a433849) (leaf 0x12589a))) (.fork (.fork (leaf 0x105147) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x17e2844f897) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ca334648c5)) (.fork (leaf 0xe61ac32863) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19e27c4780f) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ba3544a855)) (.fork (leaf 0x1de1bc3582f) (leaf 0x12c828))) (.fork (.fork (leaf 0x102151) (leaf 0x5702e)) (.fork (leaf 0x1622a452889) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 51 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(start h 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 57 0 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(filled h 22 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1616bb296)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0xea15422815) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1f23646b899)) (.fork (leaf 0x1e61cc29833) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1d232462889)) (.fork (leaf 0xda1a432825) (leaf 0x120810))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1da3946686d)) (.fork (leaf 0x1aa2744a893) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x18c7112ae)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021fc2f83f) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c2344678cd)) (.fork (leaf 0xf61bc3582b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1161f7)) (.fork (leaf 0x1822844f891) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x172ede2a0)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xf21642b855) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1021e434839) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ba3344684d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x124818))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1a632c61883)) (.fork (leaf 0x1021842e851) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee39c638a7)) (.fork (leaf 0x19a2b44888d) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b2354698c5)) (.fork (leaf 0xe21bc3382f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x20238460881)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 50 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 62 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(inc h 55 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x168eca29a)) (leaf 0x1e62d459893)) (.fork (leaf 0xbe15c29847) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1f636c6585b)) (.fork (leaf 0xf21dc33837) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1da3346584d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f63d479873)) (.fork (leaf 0x117197) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x10f1bd)) (.fork (leaf 0xc217c2b84f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19226444809) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xda1ac3282d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1101a1) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x154878)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xf617c2e85b) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1f61ec3585b) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de33c6588f)) (.fork (leaf 0xe21a432849) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x17e27c4781f) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1ce33c648c7)) (.fork (leaf 0xd619c31823) (leaf 0x11e80c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1e23a4738a9)) (.fork (leaf 0x16224447889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xb615429813) (leaf 0x2402803004003004)) (.fork (leaf 0x1762b45588b) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 52 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(bitC h 29 1 1 (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x15eeb656a)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0xba1642a815) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61ec39833) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b232463889)) (.fork (leaf 0x1ca19431845) (leaf 0xc758723e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13a2644a893) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x188f0a2ac)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1b61ec2d853) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021fc3d85f) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf61b43582b) (leaf 0x12781e))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x14227c4e821) (leaf 0x142e7e284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40880d) (leaf 0x16fed829e)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xba15426845))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba3346284d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1e638c69873)) (.fork (leaf 0x1ba2844e895) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x10aa13) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1de39c71867)) (.fork (leaf 0x19a2744688b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e635c69893)) (.fork (leaf 0x10c16d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x2023fc60881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14685c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 49 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(inc h 61 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 70] (by decide)),(inc h 54 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(bitC h 53 0 5 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x165ec4298)) (leaf 0x1762d459893)) (.fork (leaf 0x1ae1642b847) (leaf 0x1422741081d))) (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1be36c6985b)) (.fork (leaf 0x10c175) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1ba334658c5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xced96242))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ae27c4c897) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x17a2d44e83d)) (.fork (leaf 0xfa1742a81d) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13224444809) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e234466851)) (.fork (leaf 0xe21b43584d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1c22844e821) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x153876)) (leaf 0x17e2f45d83b)) (.fork (leaf 0x1b21842c855) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf61cc3583b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be3446784f)) (.fork (leaf 0xf21a433829) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3cc72875)) (.fork (leaf 0x17e2844f81f) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ca33462845)) (.fork (leaf 0xe619431843) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1d239c728c9)) (.fork (leaf 0x11318f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x108a0f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xae15429813) (leaf 0x72064)) (.fork (leaf 0x1d22c454889) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 51 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1626bd296)) (leaf 0x1e22c4568a9)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23646a899)) (.fork (leaf 0xfa1d439865) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x19e334658c3)) (.fork (leaf 0xd219422825) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x2b7)) (leaf 0x17a2ec5689d)) (.fork (leaf 0xfa1742d855) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1e639c71863)) (.fork (leaf 0x2022043c871) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1c2344678c9)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1c22844f821) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x176ee62a2)) (leaf 0x1722d454839)) (.fork (leaf 0xc21642b819) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1c23746a89d)) (.fork (leaf 0xfa1ec3985b) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf21a433865) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1aa334628c3)) (.fork (leaf 0xd619c32863) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13e2444788b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1aa34c62895)) (.fork (leaf 0x1de1bc35867) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x87)) (.fork (leaf 0x15229c52889) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 50 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(start h 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 56 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x14e86c)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x1ae15c29817) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xee1cc33857) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1a23346284d)) (.fork (leaf 0x1ce1dc34867) (leaf 0xd259d338))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1b22644b889) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xbe16c2b81f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x15623c45883) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b635469893)) (.fork (leaf 0xda1ac2682d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1c629451883) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x15587a)) (leaf 0x1762cc5583b)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1021f43d85d) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1de37c6788f)) (.fork (leaf 0x1d21e434865) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3945a875)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe61ac31843) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f23a473869)) (.fork (leaf 0x1a224446889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee3646b897)) (.fork (leaf 0xea1cc31833) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x11620c05803)) (.fork (leaf 0x1161ab) (leaf 0x14a864)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x15e6b5568)) (leaf 0x15a2944682d)) (.fork (leaf 0xe616c29813) (leaf 0x15222414809))) (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61ec39863) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x19231c62889)) (.fork (leaf 0xea19431825) (leaf 0xc658523e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1a625449883) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1568fc)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1b617c2d81b) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xda1ac3184b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1822844f89d) (leaf 0x14267d284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x14f8ee)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c23746d89d)) (.fork (leaf 0xee19c2b837) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1a23344684d)) (.fork (leaf 0x1ce19c31827) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f63cc69873)) (.fork (leaf 0x1b22e44c889) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2023045f8a1)) (.fork (leaf 0xfe17c2b81f) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1d239c63867)) (.fork (leaf 0x19a2444688b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b635c69893)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x2023fc78881)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14d69328a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 49 6 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(pinD h 61 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 54 1 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1656c3298)) (leaf 0x1e22c456831)) (.fork (leaf 0x1ae17c2c857) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f63746d8cb)) (.fork (leaf 0x1ea1d432855) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b633c6588b)) (.fork (leaf 0x1ca1d432825) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023c4768e9)) (.fork (leaf 0x13e2644b893) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x17a2d45683d)) (.fork (leaf 0xfa1742a84d) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x18624c41803) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1a233464851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1fe3ec798db)) (.fork (leaf 0x14227448821) (leaf 0x147e88288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17a6ed2a4)) (leaf 0x17e2f45d8ab)) (.fork (leaf 0xc21642a849) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fa3746689d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1a233c6388f)) (.fork (leaf 0x1d21c434867) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14227c4781f) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ca354668c5)) (.fork (leaf 0xd619431823) (leaf 0x11d88a))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x10d18f) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1de1bc3382f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xae15429843) (leaf 0x5d03a)) (.fork (leaf 0x1d22a452889) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 51 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 57 6 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x161ebc296)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1c23646a899)) (.fork (leaf 0xf21d439865) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1d234464889)) (.fork (leaf 0xea1a432825) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16a2744c895) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x2b3)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xc21742d855) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e639c718c3)) (.fork (leaf 0x2022043f879) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1a233c66891)) (.fork (leaf 0xd618c2582b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x14227c48821) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x173ee02a0)) (leaf 0x1822e45a839)) (.fork (leaf 0x1b21642b855) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1021842c821) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ce31c53867)) (.fork (leaf 0x19a2744680d) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ba354698c5)) (.fork (leaf 0xde1ac3384f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x85)) (.fork (leaf 0x1ca2d452825) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 50 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(start h 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 55 7 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1696cb29a)) (leaf 0x1e62ec59893)) (.fork (leaf 0x1ae17c2b853) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfe1dc39857) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ba344668c5)) (.fork (leaf 0xd219c31847) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1422644b889) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xbe16c2b84f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x11e23445883) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b6354698c3)) (.fork (leaf 0xfa1b43584d) (leaf 0x1298a2))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x110a1f)) (.fork (leaf 0x14e29451883) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1816fb2a8)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x1b61742d853) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1be36c6789f)) (.fork (leaf 0x102a03) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1be33c6384f)) (.fork (leaf 0xf21a432849) (leaf 0x12689c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ce33c638c3)) (.fork (leaf 0xe619c31843) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14224446889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1b235c69897)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 52 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 59 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x14b8e6)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xea1642a815) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1c23646b899)) (.fork (leaf 0x1e61cc31853) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1a232462889)) (.fork (leaf 0xea1b434865) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1aa2644a893) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1578fe)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ce39471863)) (.fork (leaf 0x1021fc3785f) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xde1ac3184b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1c22844f899) (leaf 0x1438d6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x150870)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xc21642b855) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021e43a869) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1da3746688d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1e634c59873)) (.fork (leaf 0x1ba2744a88d) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1a631461883)) (.fork (leaf 0x1021842f851) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x15a2744888d) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e636c69893)) (.fork (leaf 0xe21bc3584f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x2023e478881)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14f69728c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 50 1 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 55 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x14d8ea)) (leaf 0x1762d459833)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xda19416825))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1f636c698cb)) (.fork (leaf 0xf21dc39837) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x19a32c6284d)) (.fork (leaf 0x390360680ca18822024) (leaf 0x122814))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ee3d479873)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x17a2b44e83d)) (.fork (leaf 0xc217c2d857) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19224444809) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1b435865) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x17def42a6)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x1b21642a849) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1c237c6789f)) (.fork (leaf 0x1f61ec3983b) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1a233c4784f)) (.fork (leaf 0x1d21a433849) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x10f1c5)) (.fork (leaf 0xe61ac33863) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x10813d) (leaf 0x1d239c72869)) (.fork (leaf 0x12223c46889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021c436831) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2102202402803004)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(inc h 58 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x14c868)) (leaf 0x1822c456891)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be3746d8d3)) (.fork (leaf 0xea1cc32855) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x19e3346588b)) (.fork (leaf 0xea1b432825) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1de39c6786f)) (.fork (leaf 0x16a2744a815) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2bb)) (leaf 0x1822f45a89d)) (.fork (leaf 0xba16c2681d) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ca38c52865)) (.fork (leaf 0x12622c41803) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1c234467891)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x128820))) (.fork (.fork (leaf 0x10314b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1c22844e899) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1776e72a2)) (leaf 0x1722d44c839)) (.fork (leaf 0xf21642b849) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfa1ec3585b) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xd219c32829) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x101147) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ca354628c3)) (.fork (leaf 0xce19431843) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19e27c4888f) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ba35462895)) (.fork (leaf 0xfe1bc3582f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x4f01e)) (.fork (leaf 0x1722a453889) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(start h 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 56 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x16bed029c)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x1ae15c23817) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xee1cc2b837) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ba3446688d)) (.fork (leaf 0x1ce1a433827) (leaf 0x123816))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1722644a889) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x118a2f)) (.fork (leaf 0xbe16c2781f) (leaf 0x11a804))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1962ac45883) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x2023fc778bf)) (.fork (leaf 0x1c62ac51883) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x184f022aa)) (leaf 0x1f62ec5583b)) (.fork (leaf 0x1b617c2d853) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021f43a83d) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be33c4784f)) (.fork (leaf 0x1d21a432829) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ce33c63847)) (.fork (leaf 0x1c61cc35863) (leaf 0xc4581300))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1d239c54869)) (.fork (leaf 0x1a228448889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1e61d439833) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x14620c11803)) (.fork (leaf 0x1da2b4558a5) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 53 5 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 60 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x15e6b5294)) (leaf 0x1da2b45582d)) (.fork (leaf 0xe616c29843) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1e61dc39863) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1151c7)) (.fork (leaf 0x103163) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1d239454869)) (.fork (leaf 0x12e25449883) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x15687c)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x116a2b)) (.fork (leaf 0x1021f42e83d) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf61b435863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14227c4e891) (leaf 0x141e7c4f6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x14f86e)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfe1dc2b837) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1da3446684d)) (.fork (leaf 0x1ce19c31847) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f63cc71873)) (.fork (leaf 0x1b22844c889) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2023045f8b1)) (.fork (leaf 0xbe15c2781f) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1d239c638a7)) (.fork (leaf 0x15a2444688b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1da1b42682d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2023fc7e881)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14ce92522)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 49 6 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(pinD h 61 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 54 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x164ec2582)) (leaf 0x1622b448831)) (.fork (leaf 0xbe1642b817) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ba36c6985b)) (.fork (leaf 0xfa1d432855) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ca1b432845) (leaf 0xcd593242))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023c4778b1)) (.fork (leaf 0x10e195) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x63e)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xc21742a81d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ea39462865)) (.fork (leaf 0x14624c41803) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1e2344668c9)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1c22844e891) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1528f4)) (leaf 0x1161b9)) (.fork (leaf 0x1b21642b819) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1be344678c7)) (.fork (leaf 0xe21a433829) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x109147) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17e2844f88f) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ca354648c5)) (.fork (leaf 0xd619431843) (leaf 0x11d80a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1aa3144a855)) (.fork (leaf 0xde19c2782f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x5a034)) (.fork (leaf 0x1722a452889) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 51 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(finish h)⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 57 1 (by decide))⟩,(bitC h 27 1 4 (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1616bb574)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1b234464889)) (.fork (leaf 0x1ca1b434865) (leaf 0x120890))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1da3945686d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x18ff1862e)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e639471863)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1e2344678cd)) (.fork (leaf 0xf61ac3184b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1181f7)) (.fork (leaf 0x1c22844f891) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1736df2a0)) (leaf 0x1822e45a899)) (.fork (leaf 0xb215c2a819) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1021e42c839) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1da3344684d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x124898))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c634c61883)) (.fork (leaf 0x1021842e821) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ee39c63867)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11f63746c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xfe1bc35867) (leaf 0x12b826))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x5)) (.fork (leaf 0x16a2b452825) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 50 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 63 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(inc h 55 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x168eca592)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xbe15c29817) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xf21dc2b837) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd159b244))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ea3cc71873)) (.fork (leaf 0x13225c4a889) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1822fc5d89f)) (.fork (leaf 0xc217c2b81f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d239c718c7)) (.fork (leaf 0x1922a444809) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ae35469893)) (.fork (leaf 0x1da1b435865) (leaf 0x129822))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x10ea1b)) (.fork (leaf 0x1141a1) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1548f8)) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1b617c2e85b) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1f61ec3583b) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1be33c6388f)) (.fork (leaf 0x1d21c434865) (leaf 0x12681c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1c61ac33863) (leaf 0x11e88c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1e23a473869)) (.fork (leaf 0x1a224447889) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be3646b8d3)) (.fork (leaf 0xee1d439863) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x640a813024043084)) (.fork (leaf 0x1762b45582b) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 52 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(conC h 6 (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14b866)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0xb215422815) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1b235c6a859)) (.fork (leaf 0xe618c29833) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d232463889)) (.fork (leaf 0x1ca19431825) (leaf 0xc758730c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16a2644a893) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x15787e)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b616c2981b) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021fc3d83f) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf61bc35863) (leaf 0x12789e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1822844f899) (leaf 0x142e7e4fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1706d929e)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x106a0b) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x19a3144684d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x103145) (leaf 0x1e638c59873)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x19631461883)) (.fork (leaf 0x1021842f85d) (leaf 0x11b806))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ce38c63867)) (.fork (leaf 0x19a2b44688b) (leaf 0x11e635468)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e636c698c3)) (.fork (leaf 0xe21bc35867) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x2023f460881)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1468dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 50 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 54 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x165ec4586)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xee1642b817) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f637c6d85b)) (.fork (leaf 0xf21dc39857) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x19a32c6288d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xcf597242))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x15224444809) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1a233448851)) (.fork (leaf 0xe21b43582d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x340380600a113826048020) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1538f6)) (leaf 0x17a2ec5583b)) (.fork (leaf 0xf21642a849) (leaf 0x2023e440879))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf61cc2d83b) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de3446788f)) (.fork (leaf 0x1d21e434867) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xe619431823) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x10213d) (leaf 0x1d239c728a9)) (.fork (leaf 0x11518f) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021c437869) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x73066)) (.fork (leaf 0x1d22e454889) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(prev h 51 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1626bd578)) (leaf 0x1622b454831)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1d439855) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b633c668cb)) (.fork (leaf 0x1ca1a432825) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x2b9)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xba16c2a81d) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1d2394718a5)) (.fork (leaf 0x2022043c841) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1a233c64851)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1822844e899) (leaf 0x145e84506)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x176ee65ca)) (leaf 0x1f22e45a899)) (.fork (leaf 0x1b21842c857) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1c23746689d)) (.fork (leaf 0xfa1ec3983b) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xd219c32849) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ca334628c3)) (.fork (leaf 0xe619c32863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19e2444788b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xe214426811) (leaf 0x4e01c)) (.fork (leaf 0x1622a453889) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 50 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(start h 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(prev h 56 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x14e8ec)) (leaf 0x1722d452895)) (.fork (leaf 0x1ae17c2b847) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xee1cc33837) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1da374688cd)) (.fork (leaf 0xd219c23827) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1422644a889) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1161bf)) (.fork (leaf 0xfe17c2d84f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1de3a473867)) (.fork (leaf 0x19623c45883) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b635469853)) (.fork (leaf 0xfa1b43284d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x15629c51883) (leaf 0x14be9051e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1558fa)) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1b61742d81b) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021f43a86d) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1de37c6784f)) (.fork (leaf 0x1d21a432849) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3545a875)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe61ac31823) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1d239c64869)) (.fork (leaf 0x16228448889) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ae34c63897)) (.fork (leaf 0x1e61d439863) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x12620c09803)) (.fork (leaf 0x1da2c4568ab) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x15eeb6294)) (leaf 0x1da2b45282d)) (.fork (leaf 0xba1642a845) (leaf 0x19222424809))) (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61ec39853) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1a232463889)) (.fork (leaf 0x1ca1d432863) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1887092ac)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1b616c2984b) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e639c728e3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf61b43584b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1c22844f89d) (leaf 0x14267d4f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x16f6d729e)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x20230440841))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1ee1dc33857) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ba3346288d)) (.fork (leaf 0x1ce1dc33827) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f63cc59873)) (.fork (leaf 0x17a2844e895) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2023045e8a1)) (.fork (leaf 0x1be17c2b81f) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1d239c53867)) (.fork (leaf 0x15a2744688b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e635c698c3)) (.fork (leaf 0x10216d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x2023fc70881)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14d693524)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 49 7 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(inc h 61 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 54 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1656c3584)) (leaf 0x1762d4598a3)) (.fork (leaf 0xb215c23817) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f63746d85b)) (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b633c6584b)) (.fork (leaf 0x1ca19422825) (leaf 0xce595242))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ae2644b893) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xba1542681d) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x18628c41803) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1c234466851)) (.fork (leaf 0xe21b435865) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1822844e821) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17aeee2a4)) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0xc21642a819) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ba3344e85d)) (.fork (leaf 0xf61cc3585b) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1be3446788f)) (.fork (leaf 0xf21a433849) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1aa33462845)) (.fork (leaf 0x1c61ac32863) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1f23a4738e5)) (.fork (leaf 0x11018f) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1bc2782f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x6a054)) (.fork (leaf 0x1722c454889) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(prev h 51 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 57 7 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x161ebc576)) (leaf 0x1822c4568a9)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b235464859)) (.fork (leaf 0xf21d439855) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ca1d434865) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1da3345686d)) (.fork (leaf 0x1aa2744c895) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x2b5)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xba16c2a84d) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e639c718a3)) (.fork (leaf 0x2022043e879) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1a233c66851)) (.fork (leaf 0xf61ac2582b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1822844f821) (leaf 0x145683504)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x151872)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xc21642b849) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe21a433865) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x19a324628c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xba56d236))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x19a2b44680d) (leaf 0x11fe3846e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ea354698c5)) (.fork (leaf 0xde1ac3382f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xc214426849) (leaf 0x7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 50 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(start h 2 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1696cb594)) (leaf 0x1ea2d459895)) (.fork (leaf 0x1ae1dc2b853) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfe1dc39837) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1a23346288d)) (.fork (leaf 0x1ce1bc34867) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1722644b889) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xfe17c2d857) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x15623445883) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1b43582d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x2023f4768dd)) (.fork (leaf 0x15629451883) (leaf 0x14585a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x181efc2a8)) (leaf 0x1f62ec598ab)) (.fork (leaf 0x1b61742d84b) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x104a07) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x19e31c4784f)) (.fork (leaf 0xf21a432829) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x19e31c61847)) (.fork (leaf 0xe619c31823) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16224446889) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b235c63857)) (.fork (leaf 0x1e61ec3a873) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x10f1ab) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(prev h 52 7 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 59 7 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x160eba296)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0x1aa1d42c855) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0xda0f416825) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61cc31833) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b232462889)) (.fork (leaf 0xda1a432845) (leaf 0xc8589310))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1da394668ad)) (.fork (leaf 0x16a2744a893) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x18bf102ae)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1b616c2581b) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021fc3783f) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1a233c668c9)) (.fork (leaf 0xf61bc3584b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x14227c4c821) (leaf 0x144681286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1508f0)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xb215c2a849) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021e43a859) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da3746684d)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13a2544681d) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1c631461883)) (.fork (leaf 0x1021842e859) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3bc73867)) (.fork (leaf 0x19a2744888d) (leaf 0x11ee3646a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e636c69853)) (.fork (leaf 0xe21bc3582f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023c460881)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 50 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(inc h 62 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(pinD h 55 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1686c929a)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1ae1642b817) (leaf 0x15a29416825))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1b634c6585b)) (.fork (leaf 0xf21dc33857) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1da3346588d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x122894))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1f63d4798b3)) (.fork (leaf 0x115197) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0xc217c2d81f) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15226444809) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ae354698c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x10e1a1) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x17e6f52a6)) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1b21e42c855) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xf61ac2d83b) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x19e32c6388f)) (.fork (leaf 0x1d21a433829) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ae33c648c7)) (.fork (leaf 0xd619c31843) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1e23a4738c9)) (.fork (leaf 0x14224447889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021c428831) (leaf 0x12d82a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x610a212422843084)) (.fork (leaf 0x1762b4558a3) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 52 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(inc h 58 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14c8e8)) (leaf 0x1822c456831)) (.fork (leaf 0xbe1642b847) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1be3746d85b)) (.fork (leaf 0x1ea1d439855) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b6334658c3)) (.fork (leaf 0x1ca1d436865) (leaf 0x121812))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x114a27)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x2bd)) (leaf 0x1822f45689d)) (.fork (leaf 0xfa1742d81d) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1d2394628a5)) (.fork (leaf 0x14622c41803) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1e234467891)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1288a0))) (.fork (.fork (leaf 0x10614b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1422744c821) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1776e75cc)) (leaf 0x1f22e45a839)) (.fork (leaf 0x1b21642b849) (leaf 0x20238440861))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ba3546689d)) (.fork (leaf 0xfa1ec3583b) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d21a433865) (leaf 0x12581a))) (.fork (.fork (leaf 0x104147) (leaf 0x1f23d4798b5)) (.fork (leaf 0x14227c4b88f) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1aa334648c5)) (.fork (leaf 0xce19431823) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19e27c4788b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea3746a855)) (.fork (leaf 0xde1ac2782f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0x5602c)) (.fork (leaf 0x1d22a453889) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(start h 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 56 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x16c6d129c)) (leaf 0x1ea2e45a895)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1dc33857) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ba3446684d)) (.fork (leaf 0x1ce1bc33863) (leaf 0x123896))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1b22644a889) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x2023045f8bd)) (.fork (leaf 0xfe17c2d81f) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e635469893)) (.fork (leaf 0xda1942682d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1857032aa)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1b617c2d84b) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1021f43685d) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1de33c4784f)) (.fork (leaf 0xf61bc3686b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e23a472869)) (.fork (leaf 0x1a22c448889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x18620c21803)) (.fork (leaf 0x15a2ac5282d) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 53 6 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 60 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x4440f380f300a9079e0fd8d46818337bc0f38def01822f943f98df083cf2f7c0f38df0841b3bfc5f583591df9082e5f18b670fa22112103cbe10bae07fc0ac82038362090411d41ff97c2091402d815683f734f40578d3e83f336746cf87a50f3e023a0f2ca4f0da6247c4ab41e197c61f445f18b67114a212a0efc84b17c507763e8884a83b72a0c48141d3a03a159480f41d1814a023207fc3f701fd00fe21f803f0889073e1ab8548817b02f43f98be4839b2de45f141cb8f06023a034c06917c1072627d84f9011101b65ee877700da1dd20e3c9e717cd07165538be8838706cc14e828882cf27340b341c197ca1fbc4198880837f05845f541ad939606b20ded0690c9241aa0d6c91f146906ae44c8880835330c411c41a7975e0ad444241a5827a25620d1ce2d1c85068653a8a3e829305245ee419f89da06762eb8598831f293c0c7419b97c205f46198156830b06145ef40b1a09a02c48274193949e064a0cccc410591065e7d084551f4506567b98f8881533f840548fe2831341b40c44193923628ec654817a83232f945d58884831f2eac48d8a36816702cc83b4189816641d20c3c8e917d101f603e8bde830b01ec03b880880fb01f403c880883072eac51c40b3a0e202cc8394181949e05ea0bfc66f0ce6293c48d817a82d7246c0b5417d847a2f820bdca75146d01ce0398077011d05e64c8899317ed05de5bf8b8517ed059644c816482eb2c3c5f4417397be20244ac807b027905c64728b65154d05be1658be482db0b1c5f2416b938629bc51e41679396022a0b2ca4f0ea5058e047813d11de26220b0cbe10376175c07c415f837615220aecb6b16a10566229844f0119055e11b8be0829b2e7c5b18b15177105165ab8ca916a504f64ca898f011d04ee0a78151011904e64d789b3011502065f389e7010227aa09bc3d107a6023209ad093214503ee07d8ee4826703ec771413181f63b82097c0fb1dbd02e605c8dec825b02e46f5412b817237a2094c0b91bcd049605c8de481d703ac6ef412381d63772090c0eb1bb5047e0758dd8823b03ac6eb40ef81de36fa08dc0ef1b7904660778dba822f03bc6dc411581de36da089c00b1b5d03b60768d5a822303b46ac410f81da355a086c0ed1aa9015602a8d3481cf039c692410b81ce348a074c0e91a2d02fe0748d148177341c05d80bf19f1042605d8cf4820f2f6447f4105946a327451c4103938629bc51941019756222a07fc3fb011103f60a28bdc81f73b640008eda81f308cc5f040f797ba050400c814681eb02544db89cf17ce025c04940f39a5a34bc078c71d17c503be6d9809b1b6903ae6e98dd501a706f45f040cb9b8230bc6e140c19bde37c405ec1f117c102e66f0809f1bc502de6cf8d9d1ae630a2005cd610016030c0768d99016e352c6ad8d6d001603b402a8d99016e366c6c08d831ae635a46ac80ef1a8d02de6c58d891a7a306c69f400b81e203cc0768d5d0186353c0758d3b01ce34ac06980b9017a030406580b70016428484f8cba8017002c66440b7816e335a065c0cb19c103060608cee817b02f467f40b98172343a069c0d31a3903ce6b08d7081e303b406180551b0a361c6b98d611ada356c6a680ef9a6a34b460a8d2e817702ec671809119c902ee05d8ce681db354404e8d52818701540758d3880ab03b407780c3017e02ec6848d0b1a0633dc67c8cf319ce015467240ef81d23462076c0e71a4d03ae07580e901a6346a075c0e71a5103a668880031a25039e68f80951a41034e05c80c31a1902e605e80b919f902f606080bd19d9030606580c119bd032e06580d3213e427465c40d38016331a065c0b719a9030e05c80bf19f502e605e80b919d502f606080bd19b9030606080c3213a426c65b40c380163312060c0b719a502fe05c80bb19d102e605e80b919b502f605e80bf2136426465a40bf8016330a05ec0b719a102ee05c8cd9017602f484b9095196102f60058cbe817702dc66640b9817202ec84c9097196502ee0058cc08173333c05bcbd71995002e5e98cbc80130024637800a816b0024636800a81670024635800a81630024634800a8153002462f800a800f0024623800a800b00146038006813f00146028006813b00146018006800700146008006800300045ff8002813700045fe8002812b00045fd8002812300045fc8002811f2f645ea8bf2811b2f5c5e98bf081172f545ec8bee81132f4c5eb8bec810f2e540054085922a001a041c911000d0206487800680ff1fac003407d8fd2001a03dc7e7000d01e63f2800680ef1f8c00340758e8a001a039c741000d01c639e800680df1cec003406d8e6a001a035c6fd000d018e37b800680bb1bd400340598de2001a02bc6ed000d015635a800280a7001c358800480a3001c3578004809f001c3558004809b000c35080008097000c34f80008093000c34e8000808f002434d800a808b0dcc002404386de0012020c36b000900fe1b4800480770d9400240398662000201bc1d1000900d60e7800480630734002402f83960012016c1c5000900ae0c480008053030c002402781820012012c0bf0009008e05c8004804302dc002401f816a001200ec0b30009006e03a8004803301cc0024017805e000200ac02d0001004e0028023000d00460028021000d003e002801f000d0036002801b000d) (ReplayFast.packedGroup 6 0xbec16c81d505a507360e68be8837323dc5f585d709e206e2187c39707320222183ca8f1522022a182ca8f11e60002180cfaf1f62065c7ca8f771f0105365f38a47038d02d652680b5114605320dccbeb0c8a06e415842ff9efa3e5a166cf7d1f21088e7aa8f6a842b3cac79f410b9e563d1207dc10b01f5084e73f8e94841f39fc74d420d9caa39a208ec11d1c8507ee7018e1e83cf380c70c4135824a085474b4125824a084c7404125824a083c7354125824a083472b4125823a07ec722411d8182049471740c18182047470d40c1822a030470240cf83de2f940ec81f504462f7a049c095019e025c131809282672724387809510621cac38340bb81760b32079c0bb1b1e03cc09a8da4822b02ec08a81331b2102c605881e6842f085c0f342f9a03240aa17bd01920510bc67fb900885df3fdc80342ed9f8a04ba175cf9f1f650ba67ce8fb285cf3dcc7c542e59e963d82171cf4d1ec10b867a68f6285bf04a479b40079d42001a16ecea3000d0b5e73b8e8c85a33934730400b801638ea167c00b1c710b366c7811481770b3405d8d66859b358c6bd40eda0f603b2096d07901d9048e83d907e823741e483f40e781ce388a084c0e71c41002e073800b1c4903a60848e0681cf0b3408d812d024603a40738dce859b0424706423182123822076d07d01d902ce83780b283cf41740f34229a0b208c2058d0370161085e81a80b0826340cc0984211a06204c2097cfd3025d04ae7e8812a81533f3c05482111fb502a60548fe682533be409441219dea048208fcef1023d03ee77680fa800f3acc00341179d62045a086ceaf0219042e755810a842b39f4109ce67041f394c106ce4103f738ac092ce17023b030470041159b4603ca060c1350182049408e8dc51b420452060c0c11be504d66c681339ac635da05fccf3017d044667880be81db04cc0768111211103b60769090826704d40998111210d04ce076908e816302c4825820f208102c60589054826304c4824820f207d04c60589052825f04bc1088fde825f02a47f5412b825608447ee412b81523fa2094c12902560834784412b842a3c5a094c2131e4904860908129041a3c1a094c2151e2904861098f22823f047c090820d1e09048610a8f12823f084c79040fb81f6047c1068f02823f085478840fb84263c7a003c0fb000e08a47604007800e3b5208bc133022e08a475f4117800e3b42086c131021a08a475e410d800e3b32085c12f021608a475d410b800e3b22084c109025603a46e48120821303046fb40f381e604a408f81171b8d03ce0608df4817f04340fd80f3021602fc084821685971f545f142c989e62faa163d043043e4112162ca81098e2f720d3c0fd034d062e04d81eb036a062a161c095012e0fa404942bd813607a40db818a85772fac5c4815e85730e0c1c48102856f111462784468567112460c8442818b027406242b18a922faa157c84917c5000600088d4855b2aa45f442ab910a2f92154c88117c90a9e4f48be6854b27ac5f342a38136062a14fc41917cd0a6e20d8be6853302540494033812200ca11cc23917c10a5e2a58bea852b15445f5428d8a9e2faa11ac23517c10a2e04d87be850b2ab45f4428390122f7a140c81117bd09fe4058bde84f32abc5f44277908a2f8a139caa517d1050e0a18bdc828305045ee426f859e2f92136c0950e0d097e3ba8bdc84bb1ddc5ee411990fe2f92004c0090d25043e2b0856717e903a608c810f1b4e02dc6ce8d9f1b521e246c58d8f1af23584074410f821e09740878d6101d235ec6b1810d03f603cc08580bf042e04246788c0b19e509766b98d791ac203a212dcbe51132070212cc44502b21144226825104aa2fd2077c38d0726022206fcbeb0c8a2fac0dd80ee81b7037c06d808884a7224c38d8756847b28cc64d8a38844316842cf8bb118aa08820b8c17117d108ee53a891b131108de00486650d25051e0a38bdc8467168462a859e842f085c68241e783ce419a118c1e720c9043e0878d9481e703cc69841fb83f63502117c0ad06160a1a0d6ca4f035a28d4490808a845b03dc046422b800a0232114ceb701fa3ad2113ce891cca39b2112cf4f132e3d42111c891110108864938a32843f17645f5421d83761542034c0690dc22f7210dc4f10433175c08941cf84762f820a5cb6316be2fda089c5a118a2166207ec0fd02260c4c5f04113916e2f7207ec30117c903be2f181ce8073024435f40178b42167400b803881d72f8c5b380cb8f92211201cc02b00720222061c9b9136a022a05ccbdd01fa30640a5405588a211345fa400b8196086405c80eb01ce3744077800b1ac201546b48113016e35f2005c113016e030c6c08d97001636c210cc0c11bf5032e7088e0f043237f40658dfe8433039c6e68123025a046e0608df881cf046c10c810f1b2e039c0618d82843336b40878d931b12362c6d58d9f18563672087c0e71afe3584074c0bb1ac9039e05d80551ad502ee08782190436039c07482170175086e0798d32843307ec6a14217842e2f7468086e11a05085e68080691a05001e76180071d89085678580051e19084e78c89271e3508461088bdd1fae131c7ea42119faa2a047eb420f97d240ec588903883cf2fa483181cd20c1044684180b5210903b684580092119030e02a8d6f01da07ec0618d4a80ab)) (q (ReplayFast.packedGroup 6 0x6665f2819902dd09561f589b717cd037627784f101b904c68108130849b093412a8158866719bc19942d785ae399473842ef97d22d9c0e242cb948e26dc51f422d97c62d9c038406f8eaa01bc3a941ed97ba03fc25c803f045904be09781ec823f04bc177410d821a047a084c1091c69039e0738e3683db07b4165412983da4012054c0a91f4e3efa090c12106a604a479c431182423cd2095c1211e6502a6054831081c73f0c09540dd81c603721b5cbe3115104ee1b58bea8023004409d407580ea2f8a1b6c89306d90c6e18d8be4860b271c182426d90521c4c13643dd90562f8a10ecbeb0c760872019c061006500064e5800083a7407480f81d307b906de27881b6854b0a945f3411982322f92145c8270f8a1fbc14543fb90521c94385826c83f704940fd43f997ba02840a343f796d62d521fac4ef09e202221f9c82b16a10fc6367895c87df13bc5f543ed97c61c6c118c8a10415075e7e0812a81bb039404440d981b20374044414997ba051c6078148819308c417740338192075c01943e195fe407a1efc5d717d5056e6cf8d9d02b60ebc5ee43a59e9e315c7a8435b8cda2ec45f242b197be1b4c1d2428d97d6175c1468c4f07a9080e071830e82ab080c5f0413b82760d6a0a9c2b100820a52087c15302aa043c09d4393936e0e4a01cc6c700710f762b58bf486b339e41ac8e7a818f031c064808887b707b480143d986ae0aca1ebcbeb0bae0ac21eacbeb0bae0a521e9c56d17d50f4600d808c8287050460f8142836f07ac0db43cd854e0aca1e3c04d00920f1c5f243cb815a11121e4c8930e361d4a001c379000602321e3c89106520aa21dfc3bf17c10f164158be28787016c0464001951e000211ccbe10472303c0e743c1949e28d2000c91f000100f65f4808b060e00f21ddc3bb17c50efe02d83bd861603e20b2c6d302c90eee415820a87030e0407b803f01190ee61128f5887032f740a780a3028d0d16056843e83971e040e542ed9236293c51b42c382a605545fa42a381560b0a088c7f10dbe0a8a074c1111c2a2f845ef8dff06c203a470e8e30858f0b1c1a2423187020bb2054c38101510496088823081f70d4c07d411f86a6047a05fc111017e049474d412186a6048216fc35305bd04260888108876f044407440e78222039a09ac111017e04d2178c0bf0222049474a411d822202fc08e40c1822202fc0604115822202fc08a40b7822202fc05b42d180160b4210bc2c7042d02c616380b082630b1c0984211858e0842165c2cb05e10bbe16582ee82570e04095412f87023f1c097431185963fca0f6c2cb1fe9002632085d3097e0c44331800883d307a40f68088876706ec14741c797ce022c1d988d9038d0ed61138e511cb10d6642e8859011d0a9e1ac8bea854b0a9c64782a4876726f44df808a875f367c3c48d9c81e72f9c7bc819701e50eb632281bb05110eae5f281ef05f609ba1d4cbdf0d8e0e96450827e874740741bc901e874302fc0888e1502390e7e2dc81e3073b166c632859c873729bc51f439592420e4e5238a34871b16e40ec859e87172f8417d83898376073a1bfc0b3045206241bf438792322474045437d8ade2faa167c89117c5002e08882cf070e384c1c2837d00150e1e084800a870b0d846fe42cb9fda0b247f741119b822fa41658dc2817f02fc36a811087033f2c7e48a6686ff4204076437d81d2039a1bccb031602023a1bbc4ad09250cb61968be886eb0d4422782b284f3126c249403d91b60712019c03d006502165f4808f04f22384042895e86e703c438d829a86771e0c367833b18f21d52027cbe917c6013c02887cf04f201fc0ef437196222fa21b7cbe100ca2f842f181bb03da03e21b6cbe5115222840b781d517bd01de13b8077055d0dae158829506a200d40464369827a023c470895e86cf18c45fa431f97ca0bec18f42579c4e095c71443659c2a079a079cf8101773e547d540b7817602dc07943639c4e206c71443619c4e0924714435f9f42118c7d1435d84c2098c04442f385e605ba1adc0a101890d4e77381871dd101e603c81de869b02f45ef434b9f323eba199c38f06650d265f28303063f07bc0b6428180ca0c7a031c27f00c60a021a3d01520490d1610b8211016608a408d818902590d0e3e882828683208c141433f8bae0cd219ec70f04d90cee36787830eb10ce65f388e516ee071a19bca5f0da61c6c4508752866b07bc2cc433383de177c2cc422f8c8a06ec117407184ee01c40ef40d597d216e45ef87d116260a12068c0d101aa0222198c8910652222a197c26b04d20c3a196c7cf160609ca155c1d90339046608c8c87055502be05780ad04bd0cae25c80cd09250ca63f887ef01150a8e3658038836f06dc151432797d606ec32280df131226141ac85e5056105365f3871316ee0532189c8930f021c54527875681b7036c189414d97ce23940a6427997d209e414288e10f9e023a041c28501060712000c8db000101d65f38719055e01d415242d381ae0b4a128c63d0c922d3a125c24b04a205620d5c1ef03b22f7c05e81aa864b0b242768be916ce2d42191c0fd05f60aaa148c28f183a0a420d4cbe10352055a190c2f5061a2fd218fc03d01aa075c019431d84d609a4044431b916622341554319848209140ac431784820914046431581c20c4e25c849285a7) (q (ReplayFast.packedGroup 6 0x2f8c3e8889104590eee07883ba850b1f445b3828489472ec45f243ff924e0ffa250c2c5097228da1e8cbe3066e2f9a19dca4f067500de5f08beb0bae06ec0b0821d02a6073c01b83d0893f05840e7801b02751276237841289330b1453784448917291c082448581e20b3c13b448197c207642eb837503fe11f65f08317011a06c411c447b88f62f845f58609045e2f7223dc66703250bbe3e882ee88f309040d781ce88eb20ac448820a88e70dc42cf446797c207642ef8466871b175c1c6447192360b2a038c07100f2023a204cbe316ee1024183401185420042013c027003a1112237c115024a3874214810c81a313c427780d086ab2fac1aa84ef067111b61b8817081630844058446b975626dc5a843fd8da62c3c40a42a597c2073c0a98316812f03c404b82a487e307642e785ab0b390dfe1558bea85d726541f8428f9cca0a3a0a0cbdd014e050216ecf2701d902c6058837f03122ec408d414d97ce26e40a6425787fa0bac16e40439c4e38a45f08257008500b601b802d051111a6133841688cf091402f81a8881f103c176446586520fe2231cb6508c511860f7846088c70c1c5a840d381fa034a11fc317047d1186337859c87ab2fac0dd83d480cb10ec044806502c1010e127808c8077010c01d829687ef20ac1fb426d8616058209cc13904d910ee0f9843a88bf00b401a823881a7034c07c4441861610fa1f0c3e1203910960ec8424887f18ec0dd8286876718ec1d942a99122109c154436583f60d941eb443d817a166221dc1eb01110fe641588910551053e5ee814f07f10bc644982a8842b04ac17840ed9e76089410a40b3816603b221ccbab034110de52583fe837b047c7ca82f703790f2e5bb871908810b665f281e305b10c461888f46825b18f41e5411b823604b21e4ca5f0d920f22065cbe3104e224c06542ff816e079a178cf4705bf3d741fe42dd9f360bfc17841bd837a3eac21e90248217042c112845482430b740904007800e0482091c00705bd02ce0598122823702cc08d42e7886e0b9a1fec4371f090426084843a81cf039c21d41179d3e045a1ebce3308710ce61eb8bea8023003c008411186722f9a07dc91d02210116014804481d303a407d4347948e0e6a178cfaf1f560d1a147c2f101f5071e143801f051d043673283fc817f02fc08640e99ca20bc205dc0bb01c50206074843880ef0cb409e407597c602040e3807700e9041e1538106826f0d5c09b43a1895a2fd21c0c43f07020a9c04f813d130d0a7614e83a088bb12e41e54141861605020a1c0ad0616050a115ce791cf60d64150829d045510f680a80e307b5017602e8752834737fc5ef8be11c2a0d840d143b9877210f222dcf4308a911661f18055056d11261f180550891115e74e811686fb40741be901e885338c421c40ff81fe10a222acf590879114652381048347079c0d1444f8346396a226c1a3041907460ac81d0869f00140fc41d1889211141a781d088273a640864137882604da09ac13501f50d1e08f80e305ee0f6c1a381bc888f1b3c4ac4435a03a10d480f426d8116088e395826c842b0854111444194120a921f9cb6b07e510c673c82a11cf501d603a808e87ff29d451d405d80ba1d5a065c71b16ee032a098c0e301520bdc1ed813086731c6c19c43a1854202321afc35f011a3e8422f8fa2826340547ff9025202204c41bf42f3813a023a0e3c82f1062071a16ac6c90ea508a65f282d505e506261148188858f10c46b083a0837b06f4163422387fe088a05fcd61086202fa173c3ff05cd06561ff8194826b3584218813485e3358421882f0823b3584218811c816f358405b41a38862068a168c43105a1002e218800b1c9a398a059c1bd016506260de8188887b0ffc7b7443b8862392221cc4311c8d10de1ff8f708673297c19c4073810201ca1bfc1bd01620dfa169c35d05a510d61be809d06f10f5e32283d6841f083c086443396ce0fca1f5c3eb136e0a6a022c045006e02321d2c9b707ed0abe1d28f3a844f39cc113424d80e601fa125c24b049a015203fc75718e61d6a03cc07f00f101ce13b8073055d10c671e82671c7d0ed67328e71076910be1ed9014885b248c492808a8427084c07d409381560fa4049442b888e3074224440b86e21672060cd6117ba36241d780c0822b358408a43fd9cb639b4205426784ce0ff45f24407815a101a214c089015610fa213c8271052022a08ac115016e0ebc6c544258b7216721a2c6450689108e22980a3056d0f961f28088806300c4046442187ce10060ac8375088a028c046410d8802043207dc40101f5045e200811685bb100416e40078802001a20ecbdd09720f8c05682b701ee056220dc483091210fa20cca4f147d105e5f282fb02d90eae5f2866907550fae1f589bb17cd1056156808300fe023a209c449004210fa208c6390c8e2d5a207cca91475064e53a819287a70f8c1f5810482bb26dc0ae437d87a60df404643ab97ca0eac610831e881b389c4118e2888173a14728820c80070df4001440997c61c4c418827680070f4c001440785fa0a1a1ebcbeb03760f5a202c82f1062022a201cbe105f607bc0b044019d4e0dac75240e781ce385470e43ff9ece3d941f589bb17cd057e5f5863b02bd0ab65f482ad19220a121fec82d17c50d4e123824317e90b665f280d705b2) (ReplayFast.packedGroup 6 0x6ae0f781ab17c901b6648895880d701b412e806b011d07064e589cd17ca0ca415441b383660a520dfc32517d506e64e689cb065106d67328e6c835311945f241a397c22fac0dd85d706aa029421d849e82fb2f840f9806100b900965f081cf182205f200ec01d004a0a220d0c36305e6010a018c031036202320bbc307086505b61f38b5082cb0c1c5b3802e8173016c05c4033873200ca065cb0f0195052e2628236829326dc23140cb85de2fa2061c0cb018505065ef832904fd04b6415889306450476278859880e72f9c52588930e3601cc129410b94ea11c2084c383084903d65f085d7071103be134826b01dd03b60848e2701ce0edc6ff8dfd187e38a205fcbeb0c8e2e3a032c06517c1027e04f80be815f05b45f2409f823a11ba04dc11d0939025e16783ba80eb0a145f4405d84da2f8201fc3f917c900f61788be4806f0f2c5f3402f96ae329c5a8402b87220a02013c9b30445008e1d084488033273419e400197c212342478397073200645f0800103762faa00ccbe506ba0c7a000c01917c6099c5d58be100020c8c449400180322f840008bab04ce2f8c06784a90bae2faa000c01917c60cbc1338be108fe123c0008bdf004600bc0118001175611fc243892714ea0b2c5f38159004e068c05b8d89015a10644e182b717d5009e013864517d5009e5d5892707060e3c53a82cb1ef2089479d8f2707320e5c00c835d1d1e2f840008bdf06c238546ff83b71c3a10a408684131e5e3d0c22a8f81090e123423f832f17c6394401182670636009c5f3815903b22fa45b3802b04ea39941068399072e00645f18927090e123423f838f07063c9c1978e5106ba3a3c00080231756099c18d802714ea0b2c7bc835f1e7608941688e1517c22f7c1b081091cba0b5c09182e51bfe0edc70e8429076a115c0958f471eba0b9c82b8e790512084c05280ed06fa40b47fc8257201900be5ee80ad061605240178be103b22eac4db807507e60b245f585d7054a0094144402f805e2d9c5f4402f97c22f740568149061607645d5802f17ce2f7418589c3083a2faa017cb5116aa2fac16486490bae0a9401283ac805729d45d5844b088a0a9c4e181a116aa290c52681bf02ee01a44c98988804f2eac53a82cb17ce05647bc835f1e7608941688e1517c22f7c1b081091cba0b5c09182e51bfe0edc70e8429076a115c0958f471eba0b9c72c905704ce09ec185827d04e20c8c6c484451cf2399444a80b7138639b40d181a11d060834521841317d23fe41098f2f16ce03b40858b55201a3e0c0bb902d07c2095a011c38f07320e5c00c8be100022f7c0ec847f124e027c120802314ea009c07e830b04fa00ac03481a90bae2faa015c25f00da04f4193898900560a9c50180fe804f2f840ec84790bae2faa011cbe117ba08e42eb8bea80030e641cb801917c622441ae8267175600041878095078e2fa45b38b0f0fa2070401e40018032099c1cc839706ba2eac5f183c701362f845f4800108ea022c387401997d2249c5d58019138629bc51f8a4e8033006404d8be10706249c243847f00462f9c0f581b517562f8c4158b67007e129444887d1161e121419181df004e2f8400c8be310562eac01f889106462d9c3e88927090e11fc0118be7090a2c3c0f581b508ee025c02e858d09f612a423c8433038a05640574027804e288c0b386cb02e5009e01b82c903162fac19c828d0c8a175c1a8802f095202340ac80a5004e0a840624037912220ac5b387d103be2f845d58323094a07ac0da8037161e1f444488b6717c207ac04d8bab0b1a13ec0e78433082a208c0b386c5050500de219825105220a8401b40af830e0faa01fc48708fe00645ef803f00ba13c45f5405d97c206d40f5805c812f0b2402ecbe117d619142eb82a5014a12b4222403f924e11fc5f0801900462f7c0f5848d01fa0c3418582f517ba29d401f84f117d500fe0c58be717c22fac2eb85a1040216ac2db81a9015e1162011cbab136e291c0d08bdd015a0c2c5f181b5175620ac03a8286800306e4000401997560e641c78be108fe11dc243848f124e0c3c055829901e209340a48141004601a400c82a301ea2f9c5f1882b16d6025c03a8be117ba0c2c1658347019e12640f6803f143606bc1c08293043e00c200cc0ab053203c41268a4f00ba2f84055829901e205945ef81d9149e05240a0801900d22f74185809517560f745f1889305aa0a7c5378a73145204b40a580eb17d1052e045814b130e087c23c841d17d50a7e52782d5147e059c0758be880bb2f9c4db805d17c501d6324863d074901765f380f111262dac1e4805d00e9093604a8bab14ea0b2c5f382a307ba2f8c52784191126272c16a808b01d62fa20e6c1590855052e15388f3068a2faa096c9951326263c4c880ad17c620ac0a580f10e2a1c6c09e8be7013e0564222812d053e19240e68b5482972f8c03f824d0f4e052a039c05d00e50b662cc8c390b4506765a88beb05920672057c069015d00c60e784a9006102165f18be9010a1f24116402997ca19bc16c402180520084144405f80be055a17ecbe1060607fa0b6c2fd06ba05b2256c02900420a4a255c187053512a60e7801b01f108d661a8234894f2fa43e88b6701050aa65f28bab10560f1c1544231853603c41188be288d72d94235434981b20d22252cbe31056)))) (q (q (ReplayFast.packedGroup 6 0x43a011c0230056064a023c64507aa06ec2eb805f04460c9c04e893b126a01da015cbdf00462fac0158be7008e09543228bdd015a0c2c0ec82070932063a023c02312360f02015c9b708a1008e6ff83b700162f7c0ec8361201a2fac2eb802d1d1e3e340008ff900b6020407382d7205a00ac79d8225008e2fac5ef805b0cc61974241848902162f9c09681d90c8a175c0aa80f5048e09640528022808f042c0848599073a0fc40cf8be71ef23c9c06885b720ae065c1f1849b046a048c13c83771b120b9425b80e3032a385402382e905fe074c227822708ae02c47cc81bd041e0694797402b86aa19141ab80df09e200aa02dc00117d22f7c0ec8beb105600b45ee80e9005a2f74066830b0972053c0568beb0286016c5ef81d90c8a175c20d835108f903a611a825f033e11ac5f340e383b20c841a980f481633c9c79d8225042901ce797820e80bf01a40b0402587c612d4233802503a100b602f8bab1056096c1e3807310562fac5d5805f03820c94449819101fa01642eb8645037602b41df802d0282293c082407382f22f7202fcbab1ff22fa46b981251bfe04540738bdf03b20d848068beb1d1e3e3470a80ed03ce113c113845700be3cec112891b05ca02c448d8bdf03b22fac2eb882b1126064407e815517d2293c0ff84a100e6038c4158893032203f45ef81d917d6175c0ff81550281038e1e0814904aa08dc20040b197ba36241d7833b06260604085809b1cca0e8c5f38f79039a00040748197032a3e647988239205a0ba47d780f3023e038c17b83db202a4094058905708f6067a0a0c645054607b2039c91b00e5017e5ef81d917d6175c4158893032203f40aa835700be246c0a08bdd0302042c25a815e82832f7c0a08bea80e72f7c0ec8beb0bae055452781ff0942095c5f383c916ee01ca0c5cbdd015a126207fc29d0759014e04481c9031a062a028c05100a500ae25a802b01fd06f67c68f81060206f20cdc05b0335073679d83110509008e5f586450376073c254815504860c5c1a88297039a159c25b8022827f04fc200406180c20d720b6c25502d90a8e1f184b9080105c65f3849b053102565878170810707645ef8b6710560d5421d8095060e020a150c82b1756033a14fcbeb16aa0c943248152829b2eac000814c8533025c25580ca852b27240b24285844a0b7a0a6cb67105606720a4cbe7029a26dc1ca8148847b2eac0e0823c84d32eac01f408391222c3c3e882ad010601c210fc069043e09a211fc1c7047d050e0a18bdc80ff224c142405380a601fa142c3290509045e2278116836b2eac0da41179cca39b414a81168087113c02181e883571b7c09c4059975606aa02bc05900ae0a0a14ace5108990a4e5d580cf01fa01a40b08bea813f027c5ef42918706125c18a421989da086204fc7d1013d0a163e883fc84ef2c3c13b40c5814a0a8400e80c485030dcc075427597c2075418c819a82f3293c0b3817883f724640a841b5938609d20d2ce8f17c22f7c1b08081089e06d40fd406f80de069213aca4f04e909fe1a48bdc84fb0fa41f2427b85920f7c089414b8c86052a0a8c8db060903de5ee80ad01ed006e5f081ef0716006c201409f97be2c3c04f40b997ba054405c4115822a0f5c70a81e684d309a45f041fb9ca207ec732844c84970c7422041578496073c0ab81b100b6056213bc6d3149e256212ec82b08f62ec40b240b7816e0f5c70a82fe802707a422780131bf904ae095825c822f3a1408b41fb9d0a104a073c0e71cbd002e073800a83d30b1c72d4115822a07ea092c115024902de05b81fa834702ac0d141b383d22f92018c049006100b65f5802d036508d61f1823482970c240a540cb81962fa2006c00d17c109d648d839a849b0b2419f8bea81db38540768081049a3a3c003827508ad050e25c814284eb397c1da424d8016397c16b42399e763d0c1dc4235893608e208cc0fd05f6046200fcbe105f609940f7801e82832f842f181bb001e0c2c033823482172eac085406f8da601ba009c36117c1003e5f080670bc60932006c1d90026003c00685d708f901365ef804d00922c3c3658140803f2f845f585d7003d046e08d86730165084e1c1821284e32f7425c814684db0dc42dc8be917be22841a141dd97c622840ee426b93620fda134c23501f1097e164837e83d307a420b421d87060ffa012c02517c1057e0e68be68083072c5ee401f97c22fac10e815f0082007a12ec2e105c60abc7a342578c7210820f3c11503cd094e53782ec84a304f42238368849b2f840dd83bc80db0bac4ca86cf00d9090670e84288473000419542378c8a2faa111c4a90276073a0e5c1cb0ea9084e337839e82f3246c21c40b5816a05e2107cf3b044a116a0d0c40d034107361f181cc835f0fd400a816080ff072c03f40c38c7a101a039cbe717c6030c0394025835e0904012403191322f8c21387d10e1e09da00fc1bb09520ecc21f801f006101fe449807e813f027c5ef420d97be1b4c141420197c620ac0ef41f38492206c5ef41bf9756270c0df41ed97c62f9c4db8b6b00e501fe38a807e82f72f7c194815b961e1f44158404382b60d8c1a7804280bf2f84122805e821b246c0bd409f8da609fa002c2c71ca2083408a8365021a2f8c107809f08620d640028042821f043c2b185690585071616c834d0b31) (ReplayFast.packedGroup 6 0x82019cfab015100ae09490168017002c16b4027a0ae085a010d057031100761f18290802302dc02140099e4e01ca002c03b0022000c333882b0ce22d9c01782c901be00ec00880030cce20ac3388b67005e2fac0dd85d7151e2a44164866f18aa002413589b10c920aec14f83d5054e00740d58a7b004e04e4067822103520dc45ef88e5071a0cb40158387013a0014019401d800600ec0088667105619c45b3802f05920024135864907aa2fac32e866300b5002601d8011092200ec00880030cce20ac3388b67005e2fac16480090bae033c11985ab0cba198c01a812d17d606ec0e78021048600740b48366806b2f9c004803b0022199c415867100062d9c0178beb0592175c0678233093606ec01a8099004204b201ac82b008e224c0d3402197d619141524009807600440018667105619c45b3802f17d6175c62a82c90012033c2398be7093606ec3378bdf006e22443e88097023227241fd81cf09522d5414f80250c920f5401a8379011a09cc010818707c60a6a004c03b0022000c333882b0ce22d9c0178beb0592002401c4047839e08241028126807300ec00880030cce20ac3388b67005e2fac164865d0cc62f7c44887d1009a0a545aa864900b60f5201bcbdf10560f1c12e40118022000c41581be8023004401d8beb00020aaa019cbdd14f62fac019898f00d604f407e809d0c8a0a92008cbeb0bae2f7c44887d1009a00445878037124e000c0a88bdd17be00e4194813280732f7c448809e806f10f42cc8063010500ce53d89888023011c0088051000620ac0df805317d60764019806900b900ce001803b00a600cc5f58a7b001100ce19c82a700760e3c029804700062fac4938989132a175c0ec8039037626c44728b77046a00dc0b1832d0519004600884ed17d50046008805305562faa008c03b072e014c0198beb0bae06ec31d81530021014e0238bdf0fa2224402684090fa20252028c003136220ac5bb82a117560672023c03b046a2f9a022c6d1082900ae48e8163027a00aa01dc0031756246c0814031949e0942016c99500ae2622012cbdf0da20d02008c30b0c7606ec0ec85d704960c7405080a7047e014c1e14005877e117c0464003800600b45f58011000a00c45f484ed0592032c4728be711b623845b387d1055a20ac27784f1028a009404380fd116a22cc05f8b910126100c0ed806500d2041c05a823a806300b45f58be9000a1f44448801116ce175c164800303de032c58780510da60ab4470838b0076000c01682c917d600142eb81ef17d2032c1c588db16ce0924018807e8077083403e8823011d0096448882b175604040dc8324800b00440c9800317be00b45f584ed10562eac192801111260954164815d17ce2fa45b38411000a13bc2eb81ef0cde126c17d81bb05a60e2c048831902f20a043e480eb0076077c07880c5062d0016008819300062f7c5f58213005a2fac276882b1756000c5f4801100a22f7c19d83a31bfe0edc6b9811501ce0ebc0228d8903d2089c00582d701820d8470a811702420b240ae8be7032e3de45b3841120ae3fe42eb81ef1f1a3c9c095819505d2399417d80250036001472880b104563cbc09a8f99041e0b747d780f3059a047c8068130808b000c5ef8011005a2fac2eb81ef060613b44158be916ce0b245d5815d08220c945f3825505fa12040068207014604fc221854101f10046022802d17d6000c2778bdd1056175c16481ef17560c944e689cb00220cc414580d300c208ba022c02d17d613b4415804517560c9412a82c902ba2f9c5ef8bdd031e011c1628422808b2f7425c8bdf17d601145f383e30846011e001802d17d62f74181882b17d22d9c1648bab08221202022c02d17d613b44158be9059211aa016c00317d200b444887d116ce2fac2eb82fb037619140a982010346006c07f403986e21682016c03903262fac5ef802d00020aaa01fcbe7136e044201ccbdd175600b448d8be900062fac0f78a4f007200fc12a814d146900fe5ee80ad175608dc1ea8beb0376246c0018a4f09420c0c15b822f05120afc07b8044807306ec13280c2805b2fa40018b670cde0b0415a867303de2fac48d802d14ea011c086402d845e2f72015c6c512b5008e2ee814a802327345d5842d105627344e5816706620a4c3f88038800720ac5f580231756000c0e08324800720ac011889117560c8c1aa8beb037619142eb802d07aa054c0158bdd015a2fa45b387d10022000c4db8bab091500465f38097007e07ac06380b90402070c008403f97ba054c448845f077e00460ac808d00220802015c003004629d411e4003805a00ac5f3803f17d6017c06880770592008c1f181bb0c8a175c040841f052e2fa4252800281032f9c5f4849b053101de1f1800104f1017e011805f03ea09a202fcbeb007e175c000859880072fa43e88b6717ce0f8c0b882ad08a6000a01fcbeb00462ec401f882b03820c9201fcbb100562fac2eb802317d2025c01f80bd17d21f445b38be7112206ec322882b0232088c22980c50401016e5ee830b015a033402d402b80462fa43e8802b11220134204809480b712e408781468057008c01582c917d21f4404a402b83b2008c4488beb0bae00b45f487d10466002423680fb0811008e5d58022801319145ee830b015a0334138800903b2175c1ea82330b6e)) (q (ReplayFast.packedGroup 6 0x112004c00b17ba064a003cbdf161e05cc36883688007000c0048beb09da001c5f0801f04322f941e28058800f11ec001cbe317c22fa4008804b000e20ac0018beb00122d9c01785d705922a3c15c80cf071a167c5ef83710fa2003c41587f10019003e1d4800e8023001c415800317d600245d581bf057200440038bab0006002415c882b037e2fac19f8be0802300f45f085d70389001e008800700962fac0048be517c207bc2eb821b022613bc06c817d015d00465ee819300222f7c5f28beb04260022008cbe117ba2fac003804b03262f8c0048be517d22d9c3e881ef0bae044c13d82fb11420e0c23080630816035413384a700e21b34136882301e9001e00180070025003e202800d91420594387820a800f2f8c001800917c20e0c5f2866f17d60cfc4e1806504ce0c92001cbe1000e000c5f1400797c62fa4003804b17ca2f845f580090bae07bc10d811309de0034007800d17d6001c5f2800b0012012c5ee801104ce0fb2008cbdf04260e7c4938ca9086d003e13f804b17ca2fac19b8bdf195200241cf8a4b043900365f58be10bae0024003804b17ca07bc08984ef043600341a4800d000e012c5f08beb001e064c5ee400f8bae00245f281ef00c6044a006cbe5001e2fac0048be1000e012c5f281ef04f6175c006819317b900361338be70012012c5b38213070600745ef840b17ba22843e884a700ea289c03880790d9a072a005cbe117d6003c117400797ca2f845f585d703de001c133822f0c8a06ec17d801b06aa03d45ee8287038e04ec05581af02fe06ca003cbe517d600240038bdf0426246c0068beb17ca001c5ef8be10016246c1818a4f03de081c056804c801b0e4c5f3400b800e2f7c5f5800917ca084c0c98bdc800f0f445f58be117ca005400481ef002e0c0c2eb80070592044c32f866500422fac48d8a4f015a0132003ce911ae604945f08e150072039c005800d1bfa079c5f58be5002a00240f780170326362c008822708ae001c0ae891b06063edc45086d30bae40b48068be91ff2032c5b38b0f0fa22384030816d082208340fc83750086068404d8019006a008c00d8be4804705642008435079a0b14016402182ae2f8200cc5d706ae0dec03384c3026e0f3a006cbeb17c22f9400a815d002e2f84023830303de081c006800912362fa40658b67030e24e40b684110802016c11882b3079a0b141d3898b13120e342a0821e802f064c5ee401591421b4c2eb800904260e0c337824d067e01442308175094e032c03a832509de0ec44a4807d04aa036c0204009802a06d4004401597c600240018be0801300545f282650011004e527816a80132f9400a800902fe003c5ee400997c60024009833717bd004e5f08be503aa00541318c4117d60584007835501ea175c00b8bdd06ba08140c980e50331002600a8be50012064c5ee800f97c22fac130826302fa0d54044400997d600245f2801517c20984131817d061e01aa004c00f17d22f9400a8be316ce00240fd826104c60c3c6208bdd0266099c527891b00da2fac5f081e3073a0dc412f82ab007e0fd41b68091009e0214045400f97d22f8c5ef88a10da600541338b6704162c3c0ee8715030a04f4018400980322f7c0048be501c2078c1148be707c600545f0830302de0b6c130826300460c3c02983f117ea015402440099f1a3de40078d7317ba0ebc00c8dff1b122f7c5f083611d22385404d80091f023e545f3819717ca394414782dd059a00cc092811501ce0304009822708ae02c41a582251e763c9c005812305ca0654174805f025e40b47fc8fff005600dc013811b00420844813900d20210126319845c80332fa400a8be30032228413387d1161e2d9c106822d03ba01ec09e8031923609da00ccbe917c200545f2826104c60c3c12f801504ce2f8c5b388a10fa208b4587891b0062013a007c00f00322f945f48bdf0da62f8c4498a4f00d201740bd400f8092003c02b866706b6094a02bc00f002a03bc0078be10bbe005430782d8809300645f18be500062f8200cc00f04ca0052007cbeb17c22f8c0248be900322f9402b800f0092064c5ee40198032000a024cbe3009201bc5f0404997d62f9400a8be106660fbc620836f06b900665b3882b1756293c4e1804902ee060c5aa89fd003100565f0801517c606d4001406f836a000a035c3f5067d005600a8be280d32c3c46d81e480cb2f94337831f00c6123c19f403f8cde0374155401597d600545f28be102fe08bc5ee401597ca2f8417d8be900ae00fc527826f06d6246c034891b17ca2f8417d826f082e1914527840301ea005418c81fd036e09f403281930316103a034cbdf0da61f44587806f050607cc07a406597ca0bec137841700c6175c10281fd0b4a0af4101405783e2075402b406397ca037418f406197be2fa41568b0f00f9011e0ea804680bf3e340cb80ba80bb1c3c3a9405b97c2019c181827507b1015e0ad8bde80a712bc029404b8ce6128a024c04b009206b2029c495092501460fb811c809b0f4c25082b6806f0be480640359ef22f9c01b81cd032a00d2023c2450606066a01acf8d032e0ba401a403b800a00ea021c1b1049e073a01cc039022900ee5f28265075500d60648034800b00145f44039870a090201ac34b006900de79d822505c900d617b81d7004e10bc05990250422) (q (ReplayFast.packedGroup 2 0x2fa403a84a716ce1f440cc836b00e200941c5400197be00ec002800901ae07bc337846917d6175c5f48b670fa22c3c48d800117be2fa4004891b161e1f445b3800501ae07bc337846917d6175c513800a80030664000836b03c20cd40ce822d0592288c027800680170664000836b03c20cd411681730592) (ReplayFast.packedGroup 1 0xbe3000600045f2800517c100065f08009000200140144001800a002406b81ef0cde11a45f585d717be00041c1824d0816)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804400800a000004040002400000000000810008000000090000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804400800a000004040002400000000000810008000000090000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804400800a000004040002400000000000810008000000090000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 55, 87, 100, 107, 154, 157, 174, 182, 205, 207, 219, 230, 234, 243] 0x804400800a000004040002400000000000810008000000090000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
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
    exact (j5.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j14.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
