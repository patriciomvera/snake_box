import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1b21e42c857) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x2023c4768e9)) (.fork (leaf 0x15a2744888d) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1da1b435865) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xee1cc2b853)) (.fork (leaf 0x1c22844e899) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d232463889)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x12c828))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x7)) (.fork (leaf 0x1762744d88b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e639c718c3)) (.fork (leaf 0xee1cc33857) (leaf 0x125e44274))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xbd5732e4)) (leaf 0x1de2bc4782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xd619c31843) (leaf 0x1288a0))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1aa2744c895) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xea1cc31853) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee39c6b8c7)) (leaf 0x1d22a452889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e635469893)) (.fork (leaf 0x1d21a433829) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x13a2540e815)) (.fork (leaf 0x1be2844f88f) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x2022043e879) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x2a43483905a0a814c21012) (leaf 0x121812)) (leaf 0x10f1b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 3 6 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 41 [42, 45, 33, 57, 9, 105] (by decide)),(pinD h 8 0 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17a2ec4e83d)) (.fork (leaf 0x1021842f85d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16228448889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1be3746d8d3)) (.fork (leaf 0xde1ac2782f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ba3346284d)) (.fork (leaf 0x398370680ce18823026) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17a2744d81d) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1ec3983b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc214427849) (leaf 0xc4d82302)) (leaf 0x1822c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ca19431845) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023f4768bd)) (.fork (leaf 0x114197) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xf21d439865) (leaf 0x11e635270))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xb4561234)) (leaf 0x15a2ac4682d)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf61ac3184b) (leaf 0x106605262))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xde19c17827)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d239454869)) (.fork (leaf 0x19226444809) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x123896)) (leaf 0x1ea2f45a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 1 2 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xfe17c2b84f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ea3cc59873)) (.fork (leaf 0x11718d) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1c23646a859)) (.fork (leaf 0xfa1b42682d) (leaf 0x134838))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x2023e440879)) (.fork (leaf 0x15629451883) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x10d1cb)) (.fork (leaf 0x1ce1dc33863) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x72064)) (.fork (leaf 0x1b627c4d88b) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1ea3a472865)) (.fork (leaf 0x1021e434859) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xc157b2f4)) (leaf 0x1822c4578ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19631c61883)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x114195) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1e61ec39853) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee3cc738e3)) (leaf 0x1762b45582b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xf61bc3686b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1be2fc4f897) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e23a473869)) (.fork (leaf 0x18622c41803) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x122894)) (leaf 0x16a2cc52835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x10e1bd)) (.fork (leaf 0xce19431823) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1021c434851) (leaf 0x11462126a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1622bc568ab)) (leaf 0x1131a5)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d21a433865) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x19222424809)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ce38c63867)) (.fork (leaf 0x1021f43d85d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xc8589310)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ca1d432845) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x2023fc70881)) (.fork (leaf 0x1b22844c889) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfa1d432835) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb8569236)) (leaf 0x15a2944682d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1b235c63857)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822844f899) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1962ac45883) (leaf 0x141852))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x124898)) (leaf 0x17a2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(bitC h 29 1 0 (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(bitC h 17 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 2 3 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ba1742681d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1ee3d479873)) (.fork (leaf 0x15a2744680d) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b235c6a859)) (.fork (leaf 0x1da1b43584d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xda1ac32863)) (.fork (leaf 0x14227448821) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xd219c23827) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x5702e)) (.fork (leaf 0x1b62744d81b) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea39471865)) (.fork (leaf 0xee19c2b837) (leaf 0x13b846))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xbf57723a)) (leaf 0x3b8580af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2023045e8b1)) (.fork (leaf 0xe619c31823) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c23746689d)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11862926c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1be36c6b8d3)) (leaf 0x1762bc568ab)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d21e434865) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xee15c1b817)) (.fork (leaf 0x13e26c4b88f) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1d239c728c9)) (.fork (leaf 0x20220438841) (leaf 0x13666527e))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xce595242)) (leaf 0x1722d459895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 4 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 8 5 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1021842c821) (leaf 0x12781e))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1a625449883) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1021c437869) (leaf 0x1358ba))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a233464851)) (.fork (leaf 0xe21a433865) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x18620c21803)) (.fork (leaf 0x1ba2744a81d) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x102a03) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe214427811) (leaf 0xc6d8623e)) (leaf 0x1822c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ca35462845)) (.fork (leaf 0xea1a432845) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1b22644b889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x2023846f8d9)) (.fork (leaf 0xea1cc32835) (leaf 0x139842))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb6565234)) (leaf 0x1da2f4588ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1328b4))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xda1ac1682b)) (.fork (leaf 0x14227c4e891) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x15623445883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd5da4246)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 1 6 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1be17c2b81f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e638c69873)) (.fork (leaf 0x15e27c4780f) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1b23544c859)) (.fork (leaf 0xe21bc3384f) (leaf 0x110619430))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1c62cc51883) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x19a32c6284d)) (.fork (leaf 0x1ce19c23827) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x610a212422843084)) (.fork (leaf 0x1b62ec4d893) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc357f23c)) (leaf 0x1822c4578a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ca1a432863) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xda14426845) (leaf 0xb255d2b8)) (leaf 0x15a2ac5288d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf61bc35863) (leaf 0x131832))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x7a0d416825)) (.fork (leaf 0x1be27c4781f) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1d239c54869)) (.fork (leaf 0x13224444809) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xd1d9c336)) (leaf 0x17a2e45a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 0 5 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 9 5 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1c61ac32863) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1aa2744a893) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c23746d8cd)) (.fork (leaf 0xee1d439863) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea3cc5a8b3)) (leaf 0x1ce2bc538a3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf21a433849) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xda1341680d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xca58d240)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1131c7)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023c460881)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ce39471863)) (.fork (leaf 0xf21dc39837) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xde14427847) (leaf 0xba56d236)) (leaf 0x1da2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be35c63857)) (.fork (leaf 0xe21b43582d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x9611421803) (leaf 0xde19c27847)) (.fork (leaf 0x14227c48821) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fe3bc738af)) (.fork (leaf 0x15a2744688b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xd95ab248)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 2 7 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 11 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xc21742681d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19a2b44888d) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1b43582d) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x20238440861)) (.fork (leaf 0x1822844e891) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1d232462889)) (.fork (leaf 0xde1a433827) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x4e01c)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d2394718c5)) (.fork (leaf 0xee1cc2b837) (leaf 0x126e46274))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x11d80a)) (leaf 0x3b85f0b015e2984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x118a2f)) (.fork (leaf 0x1c61ac33863) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1e61d439853) (leaf 0x11762744c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ba36c6a8d3)) (leaf 0x3a05c0b015229852028)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21a432849) (leaf 0x1308b0))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xbe15c0f817)) (.fork (leaf 0x17e2844f81f) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x2022043c871) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x108153) (leaf 0xcd593242)) (leaf 0x1141b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(inc h 8 3 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1822f45689d)) (.fork (leaf 0x1021842e859) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x12e25449883) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ba36c6589b)) (.fork (leaf 0xde19c2782f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ca29451825) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1da3344684d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x12620c09803)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf61cc3583b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11f88e)) (leaf 0x1622bc48831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ca354648c5)) (.fork (leaf 0xea1b434865) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1422644b889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1101df)) (.fork (leaf 0xfa1d439865) (leaf 0x11f637270))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xb5563234)) (leaf 0x17a2c4568a5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf61ac2582b) (leaf 0x107607262))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x620bc1682b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x11e23445883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xd4da2246)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 1 4 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1be17c2b84f) (leaf 0x12689c))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15e27c4888f) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1f23646a899)) (.fork (leaf 0xe21bc35867) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x103145) (leaf 0x2023fc4087f)) (.fork (leaf 0x16629c51883) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da344668cb)) (.fork (leaf 0x1ce19c31827) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x79072)) (.fork (leaf 0x17627c4d81b) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1da39462865)) (.fork (leaf 0x1021e42c839) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11e88c)) (leaf 0x1e22c4578ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a632c61883)) (.fork (leaf 0xea1a432863) (leaf 0x129822))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x112a23)) (.fork (leaf 0x13e2644b893) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xba13425845) (leaf 0xb155b2b4)) (leaf 0x1762bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ea3646a895)) (.fork (leaf 0xda1ac3184b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1422741081d)) (.fork (leaf 0x1be27c4b81f) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1f23a473869)) (.fork (leaf 0x18624c41803) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xd159b244)) (leaf 0x1ea2d459835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xd619431843) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1aa2644a893) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x17e2ec578ab)) (leaf 0x1ce2a4538a3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ae35469893)) (.fork (leaf 0xe21a433829) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xba1340e80d)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1021f42e83d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x120890)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ae31c61847)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x2023e460881)) (.fork (leaf 0x13e2744d88b) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ce394718c3)) (.fork (leaf 0xf21dc39867) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb956b236)) (leaf 0x17a2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b235c4b857)) (.fork (leaf 0xe21b435865) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xda19426845)) (.fork (leaf 0x1822844f891) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1131ed)) (.fork (leaf 0x15a2444688b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xd85a9248)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 2 5 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1822f45d8ad)) (.fork (leaf 0xc217c2b81f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c23646a8c9)) (.fork (leaf 0xfa1b43282d) (leaf 0x10e615266))) (.fork (.fork (leaf 0xca13424845) (leaf 0xf61cc35863)) (.fork (leaf 0x1101a1) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b63346588b)) (.fork (leaf 0x1ce1a433827) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x6a054)) (.fork (leaf 0x1b627c4d893) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1021e43a859) (leaf 0x128649276))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc05792f0)) (leaf 0x2f8580af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe61ac31823) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba3546689d)) (.fork (leaf 0xf61cc31853) (leaf 0x13783e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1d239c728e3)) (leaf 0x1762b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d21a432829) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x13e26c4b81f) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1d239c72869)) (.fork (leaf 0x12622c41803) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xcf597242)) (leaf 0x17a2d459835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 4 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17a2b44e83d)) (.fork (leaf 0xd619c32863) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1a625c49883) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1021c437831) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1da394568a5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1a233448851)) (.fork (leaf 0xd219c32849) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1322240c809)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1de39c71867)) (.fork (leaf 0x10a17b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc214426849) (leaf 0xc758730c)) (leaf 0x1e22c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x10f1c5)) (.fork (leaf 0x1ca1d436865) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2023fc7e881)) (.fork (leaf 0x1b22644a889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2023846c8d1)) (.fork (leaf 0x1ea1d439835) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11b806)) (leaf 0x1da2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1be3646b857)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1c22844f89d) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da3946686d)) (.fork (leaf 0x19623c45883) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd65a5348)) (leaf 0x17a2ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1be17c2781f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e634c59873)) (.fork (leaf 0x16224447889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x10e1d9)) (.fork (leaf 0xde1ac3382f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xce12423843) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1da3346584d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x640a813024043084)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc3d802fe)) (leaf 0x1622bc54831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ca1d432863) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x110a1f)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1388c0))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xb355f2bc)) (leaf 0x17a2b45582d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf61bc3584b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xea1941a825)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1e23a472869)) (.fork (leaf 0x19224444809) (leaf 0x1408d0))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xd2d9e33a)) (leaf 0x17a2d452835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 0 7 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 9 7 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17e2ec5783f)) (.fork (leaf 0xe619431823) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa25449815) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf61d439853) (leaf 0x13683c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1da394668c5)) (leaf 0x1622a453889)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1b635469853)) (.fork (leaf 0x1d21e434867) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xde13c1780f)) (.fork (leaf 0x14227c4d897) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x2022043f879) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xcb58f240)) (leaf 0x3643c85b0b416628849032))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1a232463889)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x5)) (.fork (leaf 0x1762744d893) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21dc2b837) (leaf 0x125643274))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xbc5712e0)) (leaf 0x1622bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be35c4b857)) (.fork (leaf 0xda1ac3284d) (leaf 0x1338b6))) (.fork (.fork (leaf 0xc611421803) (leaf 0xda1ac2684b)) (.fork (leaf 0x1c22844f821) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x114a27)) (.fork (leaf 0x13a2344580d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x12581a)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 7 6 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 3 4 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1b21642b819) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x2023c4748b1)) (.fork (leaf 0x19a2744888d) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1b43584d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1b235c2c857)) (.fork (leaf 0x1422744c821) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b232462889)) (.fork (leaf 0x1ce1a433863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x87)) (.fork (leaf 0x1b62744d88b) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e639c718a3)) (.fork (leaf 0xee1cc33837) (leaf 0x126645274))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xbdd742e6)) (leaf 0x3b85f0af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xd619c31823) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1e61d439863) (leaf 0x11762726c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ba36c668cb)) (leaf 0x1d22c454889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d21c434865) (leaf 0x130830))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x2022043e841) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x101153) (leaf 0x121892)) (leaf 0x1111b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 3 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(pinD h 8 1 (by decide))⟩,(bitC h 24 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822f45a89d)) (.fork (leaf 0x1021842f859) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x340580a012223846010) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1de1bc3584f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1da3746684d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x11620c05803)) (.fork (leaf 0x17a2844e88d) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe214427849) (leaf 0x11f80e)) (leaf 0x1e22c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ca19431825) (leaf 0x12a824))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13225c4a889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x10d1df)) (.fork (leaf 0xf21d439835) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xb4d62234)) (leaf 0x1da2b45582d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xd618c2582b) (leaf 0x106e06262))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xee19c1b827)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1922a444809) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xd45a1246)) (leaf 0x16a2944a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 1 3 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 10 3 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xbe15c2781f) (leaf 0x12681c))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x15e2444788b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b235464859)) (.fork (leaf 0x1da1b42682d) (leaf 0x1348b8))) (.fork (.fork (leaf 0x102145) (leaf 0x2023f44087d)) (.fork (leaf 0x16629451883) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1181cb)) (.fork (leaf 0x1ce19c31847) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x73066)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1ea3b472865)) (.fork (leaf 0x1021e434839) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11e80c)) (leaf 0x1622bc56891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1a631c61883)) (.fork (leaf 0x103163) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ee39c6b877)) (.fork (leaf 0x115195) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61cc31853) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xb0d5a2b2)) (leaf 0x1762bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b235462895)) (.fork (leaf 0xf61b435863) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1f23a4738a9)) (.fork (leaf 0x14624c41803) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xd0d9a244)) (leaf 0x16a2cc4a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(bitC h 36 1 5 (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe61ac32863) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16a2644a893) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021c434831) (leaf 0x114621440))) (.fork (.fork (leaf 0xb212423809) (leaf 0x17a2ec568ab)) (leaf 0x1161a5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21a433849) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ce38c53867)) (.fork (leaf 0x1021f43d83d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xc214426811) (leaf 0x120810)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ca19422825) (leaf 0x12b826))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x2023fc60881)) (.fork (leaf 0x13e2744d893) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ea1d432835) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb8d6a236)) (leaf 0x1da2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ee3646b857)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x20230440841)) (.fork (leaf 0x14227c4c821) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd7da8248)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(bitC h 17 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 2 4 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1822f45d8b5)) (.fork (leaf 0xc217c2b84f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x19a2744680d) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1c23646b8c9)) (.fork (leaf 0xe21b43284d) (leaf 0x10de14426))) (.fork (.fork (leaf 0xca13422843) (leaf 0xde1ac33863)) (.fork (leaf 0x340380600a113c2704c020) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b6334658c3)) (.fork (leaf 0x1ce1a433847) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x5d03a)) (.fork (leaf 0x17627c4d893) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ca38c62865)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xbfd782ee)) (leaf 0x3b85f0b015e2a85302e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2023045e8a1)) (.fork (leaf 0xe61ac31843) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e61dc39863) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee3cc6b8d3)) (leaf 0x15e2b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1e635c69893)) (.fork (leaf 0x1d21a432849) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x4207c0e81b)) (.fork (leaf 0x1be27c4d897) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d239c728a9)) (.fork (leaf 0x20220430841) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xced96242)) (leaf 0x1722d459835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 80 [79, 78, 76, 96, 112, 16] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 4 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1fa2f45689d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x12789e))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16625c49883) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1021c437851) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e234466891)) (.fork (leaf 0xf21a433865) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x12222408809)) (.fork (leaf 0x17a2744681d) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ee3a473867)) (.fork (leaf 0x104a07) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc758723e)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xd219422825) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1422644a889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2023846f8a1)) (.fork (leaf 0x1ea1d439865) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb6d66234)) (leaf 0x17a2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1be3646b897)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xde1ac1782b)) (.fork (leaf 0x1822844f89d) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1da394668ad)) (.fork (leaf 0x19623445883) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd5da4346)) (leaf 0x17e2f45d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 1 7 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xfe17c2781f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e638c59873)) (.fork (leaf 0x14224447889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xde1ac3384f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xae12423843) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1da3346588d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x2402803004003004)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1ec3983b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc357f2fc)) (leaf 0x1e22c4578a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1aa334628c3)) (.fork (leaf 0xea19431845) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x10ea1b)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x138840))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xb2d5e2ba)) (leaf 0x15a2ac5282d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xde1ac3182b) (leaf 0x105603262))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x15a29416825)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x15224444809) (leaf 0x140850))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xd259d338)) (leaf 0x17a2d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 0 6 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 9 6 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe619431843) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1e61dc3a873) (leaf 0x115623444))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ba354668c5)) (leaf 0x1ce2bc53827)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b635469893)) (.fork (leaf 0xf21a433829) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xcad8e240)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x19231c62889)) (.fork (leaf 0x390360680ca18822024) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x20238460881)) (.fork (leaf 0x13e2744d81b) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21dc33857) (leaf 0x124e42274))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xbbd702de)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfa1b435865) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xa611421803) (leaf 0xa213c2684b)) (.fork (leaf 0x1822844f821) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1de39c5786f)) (.fork (leaf 0x19a2744688b) (leaf 0x13e675282))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xd9dac248)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 3 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 11 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xfa1742681d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1b235c6a899)) (.fork (leaf 0xda1ac2682d) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd219c32863)) (.fork (leaf 0x1c22844e891) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d236464889)) (.fork (leaf 0x1ce1bc34867) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x4f01e)) (.fork (leaf 0x1762744d81b) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1da394718c5)) (.fork (leaf 0xfe1dc2b837) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x11d88a)) (leaf 0x3b85f0b015e2a84702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x2023045f8bd)) (.fork (leaf 0xe619c31843) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1aa2744a815) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c23746a89d)) (.fork (leaf 0xf61dc39853) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3cc6a8d3)) (leaf 0x15e2b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x1b635c69893)) (.fork (leaf 0xf21a432829) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1be2844f81f) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x2022043c861) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xcdd94242)) (leaf 0x1161b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 8 4 (by decide))⟩,(bitC h 24 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x17a2d45689d)) (.fork (leaf 0x1021842c851) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16625449883) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be36c698cb)) (.fork (leaf 0x108a0f) (leaf 0x13583a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c2344668c9)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x14620c11803)) (.fork (leaf 0x17a2744a81d) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc658523e)) (leaf 0x1e22c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ca354668c5)) (.fork (leaf 0xda1a432825) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023fc778bf)) (.fork (leaf 0x1722644b889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x116a2b)) (.fork (leaf 0xfa1d439835) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xb5d64234)) (leaf 0x1622b45282d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1be3646b8c7)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x10760740c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x14227c4e899) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13623445883) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd55a3246)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 1 5 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xfe17c2b81f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee3cc59873)) (.fork (leaf 0x15e27c4788b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1f23646a859)) (.fork (leaf 0xe21bc3584f) (leaf 0x110619268))) (.fork (.fork (leaf 0x109145) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1662ac51883) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1a23346584d)) (.fork (leaf 0x1ce1bc33827) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x2102202402803004)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea39452865)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13c848))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc2d7e23c)) (leaf 0x1622bc56831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1c632c61883)) (.fork (leaf 0xd219431845) (leaf 0x1298a2))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb1d5c2b6)) (leaf 0x1762bc5582b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ea35462895)) (.fork (leaf 0xf61b43582b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x14227c1081f)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1d239c64869)) (.fork (leaf 0x18628c41803) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xd1d9c244)) (leaf 0x17a2e45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 9 5 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1822fc5789f)) (.fork (leaf 0xd619431823) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16a2744a893) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf61dc3a873) (leaf 0x114e22442))) (.fork (.fork (leaf 0xa212422809) (leaf 0x17a2ec5a8b3)) (leaf 0x1ce2bc548a7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b6354698c3)) (.fork (leaf 0x1d21c434867) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x13a2340e80d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee39c53867)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe214426811) (leaf 0xc9d8c240)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x2023c470881)) (.fork (leaf 0x17627c4e89b) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ce394718a3)) (.fork (leaf 0xf21dc39857) (leaf 0x13a844))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xb9d6c236)) (leaf 0x1da2f45682d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1be35c63897)) (.fork (leaf 0xe21b43584d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xbe15c27847)) (.fork (leaf 0x1c22844f891) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e23bc738af)) (.fork (leaf 0x19a2444688b) (leaf 0x13de74282))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd8daa248)) (leaf 0x17e2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 2 6 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1822f45d89d)) (.fork (leaf 0xc217c2781f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x11218d) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1c23646a899)) (.fork (leaf 0xda1942682d) (leaf 0x10e615428))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x2023c440871)) (.fork (leaf 0x14e29451883) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0x1ce1bc33863) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x6d05a)) (.fork (leaf 0x17627c4d88b) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1021e43a839) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc0d7a2f2)) (leaf 0x1622bc568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x19631461883)) (.fork (leaf 0x1c61cc35863) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x10f195) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1e61ec39863) (leaf 0x1378be))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3cc728e3)) (leaf 0x1762b45588b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1e636c69893)) (.fork (leaf 0xde1b435863) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1be27c4b88f) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e23a4738a9)) (.fork (leaf 0x14622c41803) (leaf 0x13766727e))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x122814)) (leaf 0x16a2cc52895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0xe619c32863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16626c49883) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1021c436851) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1de39c578a7)) (leaf 0x3482d0560a814a28842024)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xd219c32829) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x15222414809)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ee39c71867)) (.fork (leaf 0x1021f43d875) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe214426849) (leaf 0xc7d8830e)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ca1b432825) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x2023fc78881)) (.fork (leaf 0x1722844c889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x2023846c8a1)) (.fork (leaf 0xf21d432835) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb7d68236)) (leaf 0x17a2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1b235c63897)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1622b41882d)) (.fork (leaf 0x14227c4e821) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1da3945686d)) (.fork (leaf 0x15626c45883) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x124818)) (leaf 0x17a2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 82 [81, 84, 86, 90, 66, 18] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 2 2 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x10aa13) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14224446889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1101d9)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11161b268))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ba3544e895)) (.fork (leaf 0x16a2b4528a3) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19a32c4684d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1422744d895) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc4581300)) (leaf 0x1822c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1ca354628c3)) (.fork (leaf 0xca18c22825) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023f4768dd)) (.fork (leaf 0x110197) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11de34270))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x11a804)) (leaf 0x1da2b45588d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf61bc3582b) (leaf 0x105e04406))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x7e0dc17827)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1d239464869)) (.fork (leaf 0x15226444809) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x123816)) (leaf 0x17a2d44a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xe61ac33863) (leaf 0x128820))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16a2744c895) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ea3946a8c5)) (leaf 0x1622a452889)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d21a433849) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1be2844f897) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x2022043f841) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xcbd9031e)) (leaf 0x3642e85b0b416628849032))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1b232463889)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x85)) (.fork (leaf 0x1b62744d893) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e639471863)) (.fork (leaf 0xfe1dc39837) (leaf 0x125643484))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xbcd722e2)) (leaf 0x15e2ac5388f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xda1ac3282d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xde1ac2784b)) (.fork (leaf 0x1822844e899) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x2023c4778e9)) (.fork (leaf 0x19a2b44688b) (leaf 0x13f677282))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12589a)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 7 7 (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 3 5 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d444df43c588662a421dcc7af0e350ed65448521066d0eae3c8879515410e9675284b11d4d077e77d81df1df90e1628d8a9286ff1eec3dc81b086cf232c46481b086c31e0c598878486bf20e4400435d919a06c21a4c39115f20e321a0c1df0b2d0cfe2ac8a94867b0d241a281ae86772a543da8339947a288219bc21515110cd64c0898303610cce4a9895915410cbe481832e866324f449b8aa0865f241c0dc43238b06025412e43178e72260c38d431595121e345978786862319245428101061f04b409781b4860b16142aa430390ca0c064e4899c85ff22c445a81b085fb155417dc3bf077a06ba17cc26715c6098a17bc41d151e22bc49742f3872e0e740da42f19e3a3cb2100c2011ae90bbe1008d7285db08046b842e3840235ba086c10d19190b860868c8a857f043464442bd821a321a15cc10d1909063e0c78c7e8567063c63e42a7831e31ea14dc18f18f10a660c78c7683cf079c630429783ce317a148c1e718b90a3e0f38c5a851b079c62c4289841e2fe2140c20f17ed09e61078bf484ef083c5f9425982862f5a104c209178d095e1048bc48417082c5dc421984162eda0ffcba9043207fc5cd424784322e5a121ca7f0e5d090653f864c847b29f4188423b92822a3a11cc30f10d22a4211bc09b0826047a11ac8b9151d089e3498808843f2a2428d85231526086e39b878a841b146c1958388840f071c31d88bb0c6108166c4832d1b1508066b480011ad507f61088a88804b047c012812483eb22e454641e986d600bc1b941e798aa072462b418f98e631d40c6c18d0e76063c549418d831a2a220a2cc6315b63192086cc8103ae320a084c1091855002e0058c3b185605140058203041e30ec0868be917f2302c0058c3d184230520a2cbfd15a62ffa086cc2b17be2b1c5f0400b843604341078bfb04062fb41068bdd04122f340a281e903ea07f410081e700163cac7948b5c8017002c5b541e783ce2de2100c205170507f61008b9083eb07f45d041e983d22ec20a2c207177d04361078203028608241058c0f18222ff45ff8bf917d22fac5ef8bd9178e2ee408681ff03ea2e645cd8b95171205145c3410d97522e8c086421b984a305210cc219170a070c5c3421983ea2e22107cbef03aa2fc2101c143041a2f6a0a1c20f0432080c0ff81f517562eb45d28b9917362e545c48143170d08661058bba841f08245e4420d841a082c1038bbc841b08245e5420b9766000c5da42099782071c5e1420783d2080c5d741e983fa07a45cf41fd840207f45c74201840a08045c04205840a081c7948f2716b5081e0058b68840b079c5bb420383d207fc5ce41e983fa07a45c641fd840207f45bf42018402080c7938f2516b1080e0058b668403079c5ba41ff83d207d45c541e983fa07a45be41fd83fa07fc7928f2316ad07fe0058b6483fb079c5b941f583d22dec0fa81fd1e423c7c5a941fd80162d820fac1e716dd07a60f481f51e463c845aa41f580162d8a0f4cb7103cf2a045b6400b94fa2d7a004c009162a002a0f2c0091626002a0efc0091622002a0edc009161e002a0ecc009160a002a003c00915e6002a002c0051562001a0ebc005155e001a0eac005155a001a001c0051556001a000c0011552000a0e4c001154e000a0e3c001154a000a0e1c0011546000a0dcca8314fe2a720daca8114fa2a6a0d8ca7f15062a620d7ca7d15022a5a0d6c00b14f600220d5c00b14ee00220d4c00b14e600220d3c00b14e200220d2c00b14de00220d1c00b14da00220d0ca690015067e530800a833b280c005419b9402002a0ccc9690015065e4438006832b221400341939102001a0c8c87f000d05f643d800682eb215c001416f90a2000a0b0c84f0005057e423800a82bb1d04003415b8e2e000a0acc7150005055e389800282ab19b400341538c56000a0a8c6270005053e3128002829717c400141498bda000a0a2c5e70005050e2f280028283001c2f180048277001c2f080048273001c2ef80048233001c2ee8004822b001c2ed8004821f000c2eb80008217000c2ea8000820f000c2e8800081eb000c2e7800081e7000c2e6800081e300242e5800a81df00242e4800a81db00242e1800a81d700242df800a81d316cc00440e78b620022072c595001103862c9800881bf164400440dd8a66002206cc5310011035e297800881a714ac00440d18a520022067c4270011032e21280088193108c00440c786820012062c33f000902c619e8004815f0cec00240ad86720012055c337000902a619a8004814f0ccc00240a586620012051c32f0009028617f8000813f0bec000408d85f20002042c2f700010206179800880ff06a4002407d8346001203dc1a1000901e60cf800480ef0674002407383360012038c199000901be0cb800480db057c000406b82b20002034c0b10009019e057800480cb02b4002406381560012030c0a90009017e053800480bb0294002405b8146001202cc09f0009014e039800480a301c4002404580de0012017c06d000900ae03580048053019c002402780ca0012012c0630009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x19862de8a8a8a5b071c04c8082883b14b454a40098012107232ec00914d50abe54582b7055d195e54a8a3912f6288218bc1c9062d195634c87b1040d193e1f88ac507d51936547892b165624ca1f2c3e5024d192e4008a8a8167075405946498f0e2a222aec55d152915562aa8a948937126c54946478f122a22322c78b1511190600088588c7f076c5024639933a2a4231bc9bb152518ce4e18a928c5f26f4549462d800a2222315c9b9152516de4e08a9283cb07942db40fd81fa2a12314c8031515189e3ff8a8a8c4b2384546462391ba2a32183c001060d188646f8a8c8c3f24cc547461d92562a3a23bc4771521186e0e481628857076421541d783ae1d1230cc1c7010503de07b8a848203040454240f981f22a1207dc0fb150903fe07f8a848c23070c016460f92622a3a1a1c005068511fe23f8a9088f711ec548447988f22a4223ec47d1521127624e8a92894b129454944a389462a4a250c4a1152514d60ed85348427084c5444075800601d2306c1c90e350bd600382f48c1724a4547460993422a42303c9a31521180e0f28a628c03289454a45fd801229aa2fdca1f152917e64028a8a8beb266454845f3944e2a522f8ca23152917be5108a948aaf155c54a42ab85562a2a156c2ad151516ee0e386308973200454544b38ffa2a2a148c0090b7509e625984b9153d082e148820b1892310461f8a850269082e13c8a85182a30641058bfd01762ffa2f6c2db056117ae54587ff166a200a2f4c34f06a206ba2f3ca930b122a4c0c5810c8bcb2a3c4948b430919178e66187971989178621b81ae84372a243c7821a8bbf243c48a8aa08b6316c45d3444988923bc22eec4491ddd09e613c8c348b37166c5e94215842a2f8a2edc03b00a60db2295c26d04d606d4186852b06e5176604d82e504b9175e1278add04a517566ed839f1bb9174e71689091c5d106612c84190ba31b6c09045cf951e24ac0b084908b9b0dac055836c8b970d4c49545c98f4a08c40dc85c7800a06d22e2cd4f04b235322e1cd2119fa34122e0ca8501f22b2c07b45bf90721ff22dec6930ff916e61a989288b6b0cac25245b386e62ad41b7453781260972277c4ef15fa139a24fca8f06621232175c90512022a8216fca8502022ad407e42a98136162412e42818a4206cc279425984b20bac41e8a8884b30b7c545420f8aaa2a52101c1bb0551079e0bd82c503d9063e4848a8c828b2a4421984fd08ed050e24f8a92821b149429b4109838617ca082c8bb116e06c2066ca8f125a2d14494400b828a16cc086818f041231c40f3828104b2002c0a18203041e314461f8c5317fa30540828bfd187e2f3c0668a84820b2f5c5f5810917fa30fc5ef810482132fe45f38bf7181a30840848c3684b309646038c1518390a0660a8281184230e40058c528b67070464d4145995a32ac2d98145193916ce1048c6d05660b8414bc1c11931082614b85b304f230e41048281184516ce6278279186630ac6268c4115ae30fa13cc209183a3052105c1ff180508260ff8259181107fe13c85b30b6a082410585b103fd16d62cd8bd48b6708545f245b19746015c5d245af9ab6001c6ae45ad9b2e00146cc45ab9b4a0d4c6d345a79cbe1054730454d9d82144c761444988923bb42a68eea8893112454a45a19e1a079478742899e2a002478b428184b23034144821504062fa212cc2810b42166c12c45a1842a2f9a2cdcbcf150a022c5e841c1991e0704648459784da093c2cac0891509164e5448221008e0cda10acbdf013a2f82108ca89042201c410a4591864a0d3c183458f952a22e4296458d90ca238a2bac8d915190eee1198a9e87630eec1d881b48adb1624245856b8912156e04981b48917060c2454559952a287c5a38a248a9b15ac297c52f1521152e2ad8a948a770bcc0da8049069114e61f380a707d914de195849a8a67013c1c441bd837a1d445454531917a2a3a297ca3b0ada2a52295c26904d609bc0da83ad099e2a7a062c37303d22a4423f8477018a14aa296ca3712e6289a295c07d036914a627b8503153d149e40b8a85007a03ea286ca9f05ae09a4131450b8a0e06dc27444e384d605cc12944d5807a040a269c18904b9133e27b83af06e5132e25684af0369131e05e80bf035d1316226844b035d12f620a8392896f2a34433893b117228dc2484495951a237c59f88e089270bcc1b6449191b62a32247c99b152112364978a8e891709ac132448984ba098c039848784da06d2241c2b7059a1ffa240cea5139a3a9a23ac32f07d211b648989190371034e001822f01a601d2234c2f30721119e4998a8e88cb244c488891903721e7c5504463849a2afc12844618f062a2222ec4ef15fe13a222cc4a515c2127a22bc5850abd115603881b486bb233c1ae4453911606c2227ca8f119a113a228cef30b163bd2227c88b125511267758eed147e2a32223c78b16361e22218ca930a3613b210bcadf042d10764ae841c885f332466e44299a2209c4689442790b62382212c43f0a36139a211c8e31519108619689bc85530aa4545441f8e9a1c8438d441d908229aa10fc521043d102676a81db1dad0f96561812287c737fc70a43dd9cd6076473643d39dee0f4a1edc5210719077e0ef8f0087a7077c77f43d1938e271455043cf949a292c55043cb937e2a4a1e3ca931376)) (q (ReplayFast.packedGroup 6 0x94a3a8c179007a143c0fb45c58baa37a2260c5d51bc911964e684c1152506760ce846489e72a4451b885f091d002e10a85c50016088c657400b848e002a178ce77087239e210acc6302f63192020c2f10082085205fc1bb0a3613ca018ca85017e0aec01880f88e9b178c64e474b95260cac3a3c51b09351d1601884ff0e8705e40f6410d821a2a4a3a0c9e113be06e209acc41026a30fa0c9c1930b6d1a46346869103611cfe02780310c2114064f68501152100d601a861086c30d845444193832618aa39ec5610abd13d627a8a9e8e771e3c0dc47358bc632c42d047319c4238d20ffcc1503fd00fe178803f04291cbe6f2872d9b76373a111ccc304463312394ce2d080638ba393c58906560f9c58183f289472a4c0a18af909451c967448e9a8e3f330c3d28cc48e3b0cb41f8471b82f2092a38cc5690abd11b6716846d1c5d1c5e0bc847c82ab108c0aa84908e2b023c059471399861e7466247118c1a06c2387ce251c711c366bb86ff1af11c2e28d84f08e13034454f45f799e234120aec48f02ba181a084c5f702111c1e27f845c8e0b2a344338a4909211c0e32c85ba8ae7037454f452f8ae614ba380c5890316176237fc23915191bf6283803d06d51bee1308adf04c51be6408874910111bde2e6821d03dd1bd63ab81bb096518a62598b330c511bce28381790de606fc0f646f38a0e05e418586ed03d91bc6135818104cd1bbe3aa875303611b1e3638a890eae13a2376c1b7035d1bae3a7874d03611ba654483150f2a1e441e745ff8bfe04220c3c1870c351b9e1b68af506e11b96136809304c11b8e546863b14921b8654688670d611b7e4ba897703611b7642e86408daf0b2c54f46d18b0a162c2fd46cb9392272c0dc46c9887210b421f8a91147217ba19bc25905b218a2133c2651592099a10bca89042e0cda363c4e915d613c22f0c4350bc11b1641a880d0c95155654a85850aa91b0e54282c5010e03e2360c25905b212ca168c2bb05a218a235fc50f02f207ac57281ec843b087411081b48d7b2284451848e88b3116454946bb858a05ac0f641cb8066072c308468b8d1616ea35cc97b12fa06c235bc94115191ad64a0893b150a141c01e836c8d6738ec7108e031c191ac6546893b09211abe5458749102217e22bdca8b0eaa1a6c25944ab952612ac2bd84a48d5b13f41a384ec8d572a4c2c4818909351aa67048e228d4f382470e46a59bc237da351cdb71b950a6e6db8dd084af095c14d46a19a2e34b234fcd171a65166e2cd8d008d1f33b468042b9857233720e0c1c11975197e6508cba8ca7070465a45a1994232d22cdc59b0b4233ba2cdc2b90b36337a2e4c5670ac6143215cc2990572332a14cc1c1053232da0e0c28d0382328a016c00f001a070c027833d005916a63ce82290b911536545875510721a3c3fe43b98ea625dc0e487390e460ee220fc1c912fa1ee420f444992ce194a222c9fd13e90c4e52e865e843316a418941ff83fe30bc10c854d188d0a360ff828d088a30c2204c4090891169e2d384488b5f10242d746978b4e16ba34acea11d651a267518eb08d0f3a8475846859d023a4a341ce811d211a0672782e28cff38a471f467d9c5638f233dce291c7919e66ff8e168cef375c6f646759bb237ba339c2051b85080669c82008ce334ec100466f9a1a348a336cd0f1a4917766728cf88017002c66b45c5801633520ffc5c503fe30122e2cc0118350a26782828885c33c0c14442b39e0a3c2214bcf031e1108261048cbe848f082465e400b8412002c660420b848e3292104c5c5052e0b84159820b041231ba2e2c247195116c61238ca685133c1c14441df9df2077a224cee9089116be77384488b5b3b942ee45ab9dc61772204cebf0811169e75e840885df3ae417742ed9d6e0bb2171ce5d05c50afe72d82be87bb39641ee85a71cc90f761ee8e70840b361410242bd9b060af2153cd81054d0a6e6be829a8403352c100428f9a920a3a13bcd4704ed095e6a182568b43336c2cdccc7057332cc14cc1c1193d0a366228218838315340e082b90532319c621828c83830704649454d985a11166008c16842b2e5410a42f197260852144c2f105121684789428985123c6a178c2f1088a1684788444585123c62204c4091da61534764440988123b72177c2ef1da2153476342ef88123b6a176c2ed1d9e153476242ed88123b62171c2e30b4e39a2171c3dd1ce90afe15f85a71ccd0afe1ee8e72840b0afc17182051b290b8e2d68da2857f16ac6d842bd857a0afc1028d92857f16b46d042bd8b5636ba153c2a7057a08146c842bd8b5a367a153c5ab1b590a6e14d82a7040a363a153c5ad1b390a6e2d58daa8403080414d85c51ab10a6e2d78d66851f0bbc14785c51aad0a3e2d78d6484ef0bb413b85c51aa909de2d78d6284af0b8c12b85c51aa5095e2d78d60848f091c15f820b18d60a9a123c1c1192d086610c82bd05360a3c63442198382325210ac277042a166c12b8219048e16c221cc445152610e44bc8a908cd73b2c2918ecc8cd325f439187b50c19199e72a8e5304762a32232c91708c911a61a9846885fb2a542c282fc82c707240e2818502c518f615a817904a118c60e3863d0c611636546890d0b19020e0e38087010516f654588390b79199654985810b69164600085908cc7071c05a80950105) (q (ReplayFast.packedGroup 6 0x2a2440284d7151a16642cf853f0d6e24ec5428463104a03940b78269036a00e41b680cf076e2a7a3cfca8f151a22e403d85a5091a10542a7861b038a2a2440284df02de0bcc1e6838d014e06d402441d98986076454f4709951628a43148a37145a20ec419847d13a22a8234ec8110dd6189a1e6c4bd09190f2e3d98a3d1451034601c836e818b2a3c03d854f018a2a341e581b701a105be29f88291509059e31c8b2d0c0d0346445816f06a62a3442f83cd15261a744458353151a28dc42f810702161ae445c817b02e218e4283816701a11a7630d818d02fe06145448493078e27ec28384ec89272a3451b88b90a0e0346546848508462a1435b882501a1121648c86cb08d7000c213c3fd03690f3628d850709d90f2e54788b90c3a1adc49d8a85036e05ac283861b068e20940bf80d082eb00f40f640c580f62a3c54688b90a7e153c5488493018a26040ba8a930c3a1adc49d8a8509fa05c423e84cb095e00e406540c595222a3c54688b90a7e153c062888b02de13f40b8814508fa02b41e68077031a01b40da86ad0006148c24283cb152618ac4eb89d9141206e448c8423084e2a12062ca9100f62a3c54688b90a7e153c30e86b712762a1427e80c5152213f4035814508fa02b403b81b50072032a062c347104a031434e846b036e186a34ec47d02d20342249ca9102e220aa213c6b70072032a1e6c54f036e186a068c7ff01970d1c249407b951e1694545854f0a92154403d83cd019601b434d8699066a07240d88a850d261a745468709121221cc2138a8d1172217c06844278d5a2a42065c53f151e2a3445c85a515161a6c0e4869903620f3419a85510a92153c34e8693150a1e7c2cc859f0196217c414809b084e242443980d081972a14548817108c6186c26b847d018e01fc0da830f009201fc06381b501ca2a1401c82f30eba01d40658572905708e40a2482982ce209e13584628ae702042b9479f83922a2c3d98a3d06ce026c38481b70c3605942134709813605fc213c6f90826029c0da830f07ab012409343cd8a9e152454981890e95034641389250c8101ee54785a515162a142cc859f0a7e153c2a4855109be1374268807b0116034434d81c90d3206c454688b90d72217c51b84910c4624944848641065a1be2068ca9101a22a3c542808b0d36072434c81b1151a22e419a8427151e2a34349890908022a1434e86f907aa0f3428b8387105d109e21388310d6e249406282390c8221cc41a40d1952605c4415407b80f62a3c54688b915161a6c0e486990362222c49d84671052146c549407b951e03440bf809b0c3601ec13040d195162a14412869d036a0c3c01c82df01fe032c35b80d10802145c1608a9e81a32a2c542869b03921a640d88a8d1172209c3848a3d08461bfc23f80df01a21e7c54f4835865a1be2418ca910c4a1bfc0b88476884f2a3449d8426905f19cc093482d82e2092a415c61b090a11f2414c85b111622e419a864111f20cb437c470985821c22413ca8d10be28dc2114709952205c4126847d01ca1c22412c0ad016216ca411c8730c811e7e5458a850d3a0b043cf4821947228a240fc81102e2200a404c873101109961328ac304c110660248418903305ac409c2c50495203e0b884768dbb222c36e480990ea126a403c1bd09d9201654587b3102217aa401c2cd04951fde12c87f681af033c06b8a9e90031d2415c47ed80921fb23ffc03903691ff654587b3102217ac3f88a888fef026c12e47d98d3a1f6408047f180d6058a3f6c0a7036907f617281fc8fcf0e3c1c98aba8fa3293c3e847e592e61f765278a288fb304bc54247d18f2a2a4a3e7c17b03e11f36408881703dd1f2e3578a8886bb1a6c1ae47038f96009429c81b486cf293c1b38a288d1b1a3438147cb825a024409247c581f2017c07d4305860a2a523e1ccc3198a08a411881b48df3104c04d83e680f307b403c81ee8d03092c03d824e8ce704c40998a9e8cd720e437c46538b4a17ba146c28d02690dc61b48afd06e10d7e35b84150c3d0aa62fc825905510ae6349835e842b1ae436e403f842a32bc542803f182a194c544842f0e9a0ae22d3c66b0b4d199e333868085db19ac17643dd8cce0f722d8c2150b61095e3868256854f1c3415342bd8e1a0af2123c70d0ce5082e10a8246838308541054041808208540e04209842a08222cdc2150082166a3dfc041042a194a34bc21500820ae214cc21500820a62146c21500820a320ffc215008207fa2eec00b0bb91a163358696881319ac20445af8cd616ba177c66b05dd0bc617886848d070bc434142bf8cce0afa171c6671ca20b8a3d6c2f11cf91ea61788e7e8f3f2a14097803702011e560c4861a855f2a2c16d82ae86530ca41f3402b83da00ac0f945bf8b7e2a2a3c8ca8d03621dd442d84908f1b073c0e881ae8f1713b457684f08f1310a468f47878fd21f9c0dc4785882a256c19583e68f07104c0928123012e013c0d747818ece10ac54f477f857606ec0f6477d81fe2acc07e47798c462cec3104775917e23040d84773815a06d235fc03d058a1afa3b8c3f707fe2a7a279c6b909e606c2155ca8b05b602e4155476d8ece0db23b4c2c501f11d9e1cc839b153d1d96179832107251d8e04584908ec322343afc93b0c391d7654280fb157e03fa3adc507036613b23acc08904da) (ReplayFast.packedGroup 6 0x139627b85290ce61014207842a899f28dc54644bf8a421ab2199c33307d908e630e841504711156549851d09350f6e25f89cd1525035e06b8a84878f1a6c34c81b0838b06dc3ca4187836e1a6c34c83350f2a2a4a0a7ca1b1432283403d8a8f0b4a2a2c29f854f0a9215440e28a8f1516053c34c880502c62a220a7ca8f02de0cd45498187029e2a220e2c1c5078e2a3c54586990bca17ac20a881f108e2a343bc85bb013a23ac1f643c7878e0ed417b8818878f07245478a8b0bd6207c4238a8d12761d843c842f7908e1ac20e2c1631511047e08f8acb0241061e0e28186855324ec546416f95161a6c0b7414f951e2a2c40885eb0e921a6c19a8a9303120aa206bc16b0a9e11542d28a8b151e053c34d80d71436286403d85510a7e153c2a48347099e0634036818902fe2a4c17989731522051418684fd0d5a06d45468523007201243b083c701960f6c19686b705ed133e54787f70af511560b18a8885ef0bdc1c8414f836e035c03d8a8f0b4a14fc2a785490aa2133c272861b031a286c50c8a0d15161a643ca8347152625cc548814509fa1bfc2768a8d0a460f1c2908a890bd611540a788ef0c45139619a87951525133e30d818d0f2a2a4c4b98a91099e148c35644cf878e0f6a22ac6990caa18c44014421815e01fc07082f3061e06d429d80490072103c2b9807481a3020454f40a983121e5413284a30936135c03f80a905e603440da441987b62024439838487b70cb432743b5951e1a6c0e4869903622a3442f8a9102e220aa1b8c3ed15ee0faa11cc353076907a60f9802b08a906760db82c502e906163d9882882cf21cc38e40d78a9e035c504850702d606dc30d818d03120d1c2db852309d9035e03d85490aa2153c0b3854f142e0d1c0db816b0a0e186c3ca818d01ad05be08380f30d3a2a2a0b3ca8f036e05ac30d818d02ce231450a81890c5e0cb4327416794521f4404d841307d9035e27685230b6d032602a83da818b059c54840a7952618cc597862e8117026c1f6407b8b4a2a2c2cf853f0a9e01ec062808b014e286c3d98a1714220dfc5428829151e2a3445c8761068e0bcc06b846301ca09a40b784d709a214a430d8795019206345498421072505be546834710520bcc54788b9104a06d401c836f019608e435b87631031035e0b8817b0c7208e428385b2814f2a140b580c500f62a3c54688b903921694545853f0a9e152405385e50ec224ec0d8861d06a6133c314825901ae10640e2806d037a2a24313880504ba18d440140d7951a24ec45c8163151217ac06b8a3d0dc618ec24888431521035e4148803036a211c05680c7096e11e2053c16b00f62a3c54688b90b4a14fc2a78185014e035c35b848d082a05bc545862902c62a242f588051072200c06a80e3092505be0da817f0c360714544880502dd035e053854f02d6022c54680d7047206742d28a8b00f615240c2862900da1fda0ceca8d030a186c0bf81b500721e5454981d909fa032a06bc0a70b4a01ec2a7853f02d606142cc859f033a135c30d87fd02fe118c0da80e50072035c1b8419d833a07142728a8903d2201441481b4833b186c0bf81b500721fc41b8846304d2033c1db819c8c6b0274318441984b2105430d83b5100a118c12d812f08310ed6544804b0a420e3402983b4899f2a3445c81b70c36133c231807310320b143b98847146e1b82267ca8d127622e451e8844892701241f241d9952228dc4b98166833b039454f40d784d2035a053c5a500f6153c29f816b030a167c05384d70c361ff423180e504d20fd42944185836e00f428386ba814f0d1c412408b818a01ec2d2853f0a9e15240458a0d1436029c0358171152225cc3a540a79516029c314818500da1fda0c2c0a7151e2a3445c8a8b0c361e545498b4d152213f4546847708fa02b411c807713b2275c0da8003037224643118643108e18d4542824b0dd6120a053c1b7014e0b242f581631511029e0ba8a84811721041a3807b151e2a342d28a8b0b32167c29f854f0f3e01ac03687951526022c35b893b127a24dc5428185152601ac54785a5151616642cf853f0f66118c072807304d20bcc0ce8039036a02b405384cf104a2a7c2688834833b2a343738371152208e424941858c5205fc3f88463030a039405880cf036a0edc1348a9e830b20dc544883b10660f4441e8a908117153c2d28a8f151601ec3cf806b00da1e54549818d018a2a3445c853f0a92154430e848d082a07643dd87b3142e28441bf86eb0ec205240bf818515120bcc3ff882f09720c54230881d10361e3c4fc824b150a0674045862083b31e7c035854f10922a3c2d28a8b00f62a3445c848d082a153c3cf806b00da1e5454985990b3e14fc40285eb103a092c128817f01ca09a40ec84d101ae1fb41e641d9950a022c546884b151617ac40d8a09146e1c2454881d908f9212e3b186210472121423b484982c62a22423c08b15091dce54884ff00561dcc23b48458dc618ec5488491108713fc11c847682eb141c0ba4841836e2a1401e85070d7520fe3a08003036920f627e852b8dce00e4295483780d6058a3f8c8050fe22a2241ac0c9072520be5088a8b0fd620cc02481b5015a029c0a286f9138a271c249898f0c060cca3ffc38d0722148c196862a8fdb1fb41c6479f82d61e7c2d28a8f00f6153c0b5861b038a)))) (q (q (ReplayFast.packedGroup 6 0x210635b893b0df919ae3d9866a907f0f6c41f483d8112040a41bc2db04c601cc12e474795261d1c28d8077094920d628d84a68c63022431848318a0e06ec22e47478e8e2a4a417c26f04d22a7a415c08f024920a600b801105f5207e135818304c920761c98abb071d1ede40588330bf11ed63da87b70361205e542812d0e110d76203835c8e1b34fc1648d3c84131c341048809197108261048cd09013330c6628cb115e232ba3ffcdf31be214c454647958bea2d34247470b8a46139a221c4430f290c7618e83068d5b10fc3854609837e1cfa24eca910c722cf430440598cba1ab402c80b2821b2a4c086852506562c1c24e47fd993a197c6668ccf044632bc2d04621951a08ec31047f190b6041432047ed9c6a38dc2e98e190d4d1ea6546876d91722a3a341ca8f118a256c305466d952a15a42ab46678cda33f468445298a521db2178c66705e10b8e17182f0854f0b8c341427784ee0a9a105c20b19a11c361048cd285e31ea417842bd8f523a3a102c2bd0e1a08146e247eb857a37023b9c2bd1b7d0afe72682be86930d243ff4115822a1dca272c02109c90856085821489e713cc548468d915e18ec34643cb91720f2a07fc6b701fd1d4616287508e7f02dc39f47618ec22a3a345c7b10c761a2a362c6c515151f7654a8a3712e628820e5c34d03950c0e1818a908ef31de454646298c522a2a120c847048108f637f823c8cbf16c432f47d1949e17ca3d6ca3d0be111062208443035d1e7e3d985ee8f2328dc54a478f887e2a4a3c3c4fd09d11df672582be8ee71dcc54845118a22079207fca85006603fa3b9c6cb0e5618e2306c7230c191d7e16d82f88e77291c301471d887610f40d747158182030c0d740bb81762a12319c6670d051846308853d15b21ab432e863301122a1234bc481152504a614c8697085e088c6574125824a2aec094405980b2016c1274709950a022416f46eb9c6a0f763d68e4707b91ab60318069049d1a761ae87808cbb017c032824e8c6b1e4c39d4633804200642438093016518c6010801f0032121c272462f9486180a308c53d0c22018412582c5150918462318a848bb722f4546455d8a0e15722dcc4b904b2098a229c88d08a51576276875b0eae2a222abca950aae2c042ae45b78efa2a122a7c0b1036914ae125806104a113ee6828d1a851b2a1460a828c89eb00dc11081f689cb0c3c38a448784d6121a267ca85007a0b1407b43679186231c0d8400d83a200341a6803306cd09e6098813304f20c3a261ca8f0d26130a266c4fb09e913261a3820c889f2a3c49d88b90ec2113c0d844c3951e23144ad85e489630e3c57b838c8947293c20e442185b609bc2be809b04c5106654788b90ebd0d9e0d784c70c210b360b581f685730b3415b823985722a2a0cecd110f0e344a0c2c3350fb9059e27e80ca829b13f4295402f805e014407b41458472123206bc22b045e2a7a068c0970c3102a605a80b7035d01ee0548a9102e215442a4854f0a7e167c2cc85a515162a3c03d80d7150a02a40ce814d02ce1a6434d8185152213f40a2847d061a12c426684c309922a340da830f152600e419a836705e601240658a3d00ea10140688462830b2a4427e87b3030a05c41a382f308fa118c29584c3099209a41aec405153d0536547819d152213f4545835d0f6606142db8171028a11f4231830d0986132413481b5153e00e420283b3029a10ac1b684150b710d76547819d152213f4545835d02e22a421aec14508fa0c3425884cd151a06d4549800313ae27444ec89d50372058c54485eb0552200c4238abf038a18a440d880d1076177c1988830815305ac05443338b9a176c0da414f8f523a32054c14f0aa214fc03d8a85099e035c0e48a8f0b4a2a2c2cc859f0a92153c0b18a8906660d7434d86990d7206c41a383670f66285c0c2846305e609bc13484e50152273420c81b70c36063412d837110e618ac29184ec81530d1c549851b031210840544333950a035c03d85a50aa214fc2a785490946285c50e862f036e0cca317c2c50389128e5478a8b0bd60aa440182c9108e2a3445c81c50c52203440d883b094601b43fb44a38f2a2a4c4e289c707a2127c19881990929106628d81890656129a1b3c347039228a41b38a930a3610643e8806d01520994210c42109451066195864e86cf0d9c1dac09b06e10cce54587490f66118c2678a8f0c361e5412d8a93138a271c1da84b9106620ec20c833313d2180c49e8a8c8833127c54643b5951e1fac406881b151a0ccc24f89f90cb90cce20a83328553204440b81c5836e05d20a7ca8f02d6053c45c8a8c833b22e45464187902a279c301414f830e059c54781c9038a059c2d28a8b029e15442a4854f0a7e01ec2db819d146e2a320cec5e5082a28a40ce8a93036e1f4419583f0838b06c444682a90c390676079841503920d9c1f6809a829f15242a783b5038a15242a78a85076a2a440a7819c876b01ac1da89730e950ed60b88a90838b25cc0e28a92830f059c54782a9089d059e54782a9151e1694545869903921a6c0d8888b0aa215242a7853f00f60ed41ae846702ce25ec54881710b4a2a2c547854f030d059e20a86410832059c035806d0f2a2a4a2dbca8f1436287415485730d360ed41bf888b08ce190420a841902ce06245494573951e113c30e888d06fd) (ReplayFast.packedGroup 6 0x2a1401e852701f60aec2fc405d80ba0fc2163c32b058d0f4e20482ed03be16b415983d30511242e209890a9253035c0da49219242095a493c2bd1d39248647c86a08d4b36cc6e385d50d49247e2bb833e923b38b471783f908022a7a0f6c03d03d9224669a828e8a9f05e444843298b0206bc17d832880bb0174029854e923733343e349198ac6157a485c3bf1215244e048840307d124461728236921f0eb4417405b80b601a41b842af951602e4157490d9c5a38bc454840107f2035a485c09707cd09361268ad9049d10be2178cf2827b04f454f48f9885e1a3a47bc07704c123be2d683d291af161446b48e99b7a373a2e1c5c304c1239e34787b491cb373c71088e39bca21bc70644c1898221ba2adc31f072e0e420eaccc3198a1f0c0ea879c87db0fc41f6831f0ab509de698827691c310bc6798d0491bf0c941f348dd80760e741b74837813620da46dc325060d23662bb85630a950b1e02e82f283cb0b1c0f2472f8e5e21ba46bc71d0e312356548850f0e81097e04d882f05ae097a469c867146e055236bc2c10dad1fb60cb84228397383c7108e030fd9013602680b70395221644281ae8067205c179402d806600b2468c09b023d233e165840703c9203e05c82b70bd91a2e5488569101d19660d886590d15232e41c85bf166e12e23a0c74115211a9635186a48e7b1cf4548479f952a28f43cf48c987560c52463c25908c122de2b7876684ff344413f8d128bfb20ec2fe48b1949617ca30dc1710c3505660ac8a90914b32bc4528a88915b14e4244472f9b8e36cc2ea872e914b177445248a98e5206d4453ce2d07fa38ba356c8b30d592296217874d025113066e38dbd1b9e1302235ce2d1c5e1ca4235846c82cb05fc0b248a39522219412148a18b16161420e47a58c2a06e23cec79d0f4a06e2221c16b0885225e0b5861a8e7b05e43ff45798af21cf2444ce2d07f238ba442c2fb0b2116ae2d583d28acb15842b28a9e90fb14bc52484768fff14bc51b84768f7f0b5c131412999b22214094403f910a336401f46a58ffe1a9233cc7ff0cf10f8e3ff83e280832214020459b910a33642cd45dd910a1efa14cc885053107fe44281fe885f3364217445199b21772005ccd90016339467d41df88a2077a1e9c45107a521be3ff8dfa904f336467147c799b233823d6c7ff1bf91e2629785690bdd1dfe0b6861a8e8305e42b484768e6705fc30d43db87b607543a046ed8dfe16ca34fc69f04ed170e0c6846088f700f423d4597952a28e43cf447b82da07b628781ec8893031c03f81b48603019c028854e839f1044148419390ce21fa0b2c1650c35064654a88b90f5905f668585c282b733f46848788800b0014547415988fe2b7423d4157890e175a08cc51f105d03fe01d80ca800b06440be800502a215d2002c17d0322001408c85750fa603fa09dc14f1d3903fe09d882708921f1c3de400582fa046454a8191152607240ab815b02b20c040c98523068e21f454587af152a15a421980050bb6161419f40058aea211c54a85690866001443f8423150a1adc0e781d104da165c0498585059216e419f80bb05f60c3c07f46078662108a121ca911392181a08cc19102fa228443f8118828306fc3764119823206440be8a93027605043bf8301112a05ec0ab82430e661124413c57502a209023dac6a104ad1dfe08c88a1032205f454985f30ad200142118a850d6e073c44681d1836a00e40b341cf9112209a08cc8a1032205f4549813b02321ecc545877f0f6a00044378641014e0d4c3658a9109fa17cc2d2843309d207440e78a850aea211c451477f82fa22842f98a93068e1ecc54581910a0e1dfc2ba8a85108e22942d281c31146004c44b48a588660ef41858590914706bc26382fb0a591dfe180889502f61dfc54248a191722a3244fc3470ece2a7c28b8392913701dc03f8266912f17843c684e8912b2a444e480c486030c04548427b9a2209ec689489399d210a467884fa912315a4128488f85b606ec15d80b90b4a0ac2446c179111906460c88197014d22361628758911304ec08c817b02ee18e43658a9082c705c40b148878eea2a32146c28d110b2ff45ff80ba832b33cc682884c82fb05f40ca80a691071dcc6e94717952213fc38b47b18f5e1ec40d84881886619b2142c2f3050a1d9a2baca8d0aea2d14311487b8b4a21ea43fca8d1276108a43ec4fd08661e2a43dc1bb10f3141c2754877908e188a43ac17b02f2123a101ca8b056a080c5454871806e009c0f5486d8656162437c486b95161ecc2f543b19bb60ec46ee486984ee346c698406580ca06d2080ca850eba040435b87628e1b05b423b42778e1a09da12bc70d04ad0a3e386828e8ce31c3433842018e1a0802431ca8d147a124218dc31b060d04fe206813f0255126e549832b0cca01dc24d486185f60cfa42cc43f09d9215e216885589fe13b202ec3f100ba0f9a2e2cdd50b890ce654a88b9067117ee54a88c50bf51dfe01e877e90a70efc04b808290a32a440bb84af08f9213e2e98e1887b70f6c23281b49093141c0dd84e88beb17d45a688488f57330c3d58cc4909b10a468d484b8a0e1b1a41fc465107d07962b381e48beb235446985f490932354469848e8c6f2a4c3158b4d0c6d1ab651b87e4884b1ab45748424908b2a3c2b987b9078d210e406881b1541)) (q (ReplayFast.packedGroup 6 0xf8c33d46c589ee0e6c2d9457d8b32218222fca910e4225dc247445b882a0332141c397073a0a0a20dc39b05090e9e24383a7105d0d6630481ae850f22bc32c4283850e0a0a19cc31f07250cc64578a41120a064a09bc57f08360a42055c9750f3501461a3805080bf2a543d9833880a32a14290896b00a210e402f830d08be116c54a8a8f11721e7c2908957090e118a02fca95151e22e45488a370be6162c4ab809b05ca0f4c244405192d62a5429085e7151e22e42b5805101562a12028c0550826026c17289630242032402884870c062a4437886fb036a161c2be8359026e017c27883310ecd180e45086fa8ad72a543d98483947a24a2198c0e90bad02ae02a852112d62a5424189570f66179c37f80ab0962121c1ac839b0732201c19882e705b20b52173c4870de206d42b580890b0e15f436b85d685ab2a3c349825905ce0b5432582c912f615c445b4331952a2a3c34988b91522076451b89c7138a163c4508a4d0df6024c17986f105b21b14198860289072a3c349896b152a22e42f3852112521f742978a3d15222bd41868807090625ee290894b12ae016624380590369128e54a88b3094525e654f882f0582093a02dc05b036909ce139876690ab06cc42a4659951e256c34985e485ff0bfc32c49718c86188a1b2c81110050a2e1b183650eb90a1e14582870369259e172896692df088c48d449b9526160424d43b380aa0b9415f437786ee0ecc179442b826610aa177ceb505dd135604484d4871f1a6c34c86dc8157028c055838e80b3022402c496b92d62c341a38521078525b654985810e9525ae1a385210eb525a61a385210eb521e62c2833e8ef7210c3bd43c3836621e210cc2190785259e2c1818b04b9259640887b10c4d183e49d84530c1d233e05180ab097913ee67884fb04ed0a06283828090c3140c46747358cbe246c39a87c68423161443041238422048a4b1c0a301560e52415c12d1055252e135894a87a7028c055881c857f104c46841cb9c32072c35983dd057e0f4a301c9c5138e2a3c349848d12aa25741e888430c0525864ab856a92bf255424f44099d5a0bbc204829711de0bb47548e9b1d120f7471a8e030d51255e0258953873a12c2301c9e90c05252e0bb8462929310cc278493f815e121a48fc7b31022247a49ac8b9151d24a62f88b510bdd247e3138b290bf1239668d828e8fc7158c48f476d8ee624fa144ce211b7a0a223a1cde90cf11d062d2876d15291cfe219870682eb0b140ba473d865e1e8c1754637946e1cf22abc2c50e8514066dd88e48513373c47141df83be0a2226dc091024d11760198a91086613fc3a04443851e0812019c033151d0d0e1fe892881172a2441c8636806713740198a850a36022c5498aff1276219c43787050fc60d0c225844d09b6252a1a1c343036e25221a1c45d0e0e14242fa408b8aae2a1428d8a93006613742218867146e0bdc28f8517127619ac0c983430a8a104c045444389ba2a1457f84430896113426d894a8887110c283845c893b1fac6e94343858a138c4b98a370b0a219c40c824b049a05ec0bc887504da127428089cd090a1b2c0018487063e0d0c1be83ed0aa60bec0df845c8aaf146c5498a850066148c26e820315fe08542ab84db0885155e2cd873f098a24d42ab8897032606340f94951880a20ba10ac93b0429253e17d86630651253622684c505f60342442c4c511091c46377871092971cfc2cd81ae9293166c44281bf126924be2b3892e928f06dc44b46dd8dbe1b740d8408b8b0a026c04583f90b91110e0df81b705f90ab60db8442811716140454203951606ec1018ad1055901761bc837d00b9155e2978a370aad24c605a89308f37217c4114033868e2a1428385b3058a00f426e879b0896113426d80a900f200ca3cdc50709d2142c0df879a85c302ec40b4297852e0b824a2c3790df11e6e4428a850b351e663cc879b154125060ff85a0927f374c49ccde9104d24be2b186729253100c1fc8928870b1ab41c24215951e1ab4422888b10e6085226eca8509b2137c26e892e926b1cfc2cd888491ef24d424388f7036924d6063831f07d124361618079121a07ba499c38707cd24c604b8126925f166c162873f110a05ac0ba492d809201d2122c2c5048a05d246cce271c7108b6661822d198921fe0e483c690df24ec43f8b210c490ece047811e85eb0b5c112c22505e90a1641783b310dd0a0e14282830ecd1fc6010808f09111eb604d87268ce3330c3ce8cc4821f222c08787f0801b0044007800c840b19c4102420184020812123c671048d0ace100824683bf077c159429783be0a5a33cc7ad0cf1234e3d68e12904f1eb4708420b8416209a104c209104d0a3e69b828e8f8f333c3e344d585921352465c8d91529214e4658a8a8cd7234c54645f58bea2a4209cc6930cd5045609c811489cb007c2724215820e0852016c0b70059166e05a88528397072c546444980d2112212bc59b04ad124e09784928c27021c12541098c260422495c0870cc50c6618c830682470c3c091490f85920aec31345fd94a217f234fcd1b0d3d21be48784868e370dfc35642ad95160ad415646a18ad21c6a2cdc59b08521a8231bc61708c10f4e0a78e891d3a3a6c7568ea905de0f4a0f9c8f111e618da0f8c1f3156607c23fec7fd0f8d16b66f3886e8a4f) (q (ReplayFast.packedGroup 6 0x2a3c1a3884081072a3c04188b91519020e041848d151e172c2d28a8b0f662c3454280a50db618a43308a8d08ba1572052c0a5151e020c2e58609019212340038b0d016a05042838123082a169454587b3000e2a3c0cc80651526146c42c4123951214843ad40a5951e020c2e586090192123420a85a515161ecc0038551161a0294283819900ca2a4c28d814509660964415807b125606ba052ca890366148402a80a505ca048a0ccc5a5100a2a2c3d985510a922c3406c83710a722a3422e8145096606060728259023e098c024815f80d206d20a2c75709d903265868a8f0106172c5488a850a7e13fc0a280070aa20324003860901b1032630480a9035e021c30c40838b4a2a2c5478a850d260d1c3048007010606bc03d814101761ecc546850702be032412c882a81932a2c06487ca82bf2c3422e84ec81072a1405d8551012e020a0a2c70d15210366048809701b1050e09684da81cb12cc12c87f7013601cc13140d980f606ba069c1b30dea2a22032ca3900c90236272827504fa2a7a032c8c50fc900ee01d8a8a800f001c546404b8e72114a01dc6ef0b7900be54481b30a42012a003c0010aa214fc2a485a5151e16642cf8b0d11720e1437f8085011a0c241858a91146e001c01784910846211c12680e501a600ec06c8847049a2a3c45c8a85058a01940cc40d9908e09345488507151e22e4545836d108a060406c848d0c3a17ac0348415113a0b24106824b02f617d2072c24d151e22e45458a8901ca00f454240e581ca1ee41e3841b028503965448a8f11722a2c0728357150a0b14032814305c2057a072ca890366141c54788b9150a133c162865d00ca03e410e81b5017607bc072814483332a14202830f05be02ec1e68517105d00ee01d8486830302ec3b48a8482bf1f640da41438a420f32072c2590c51034e141824c805f141c547823b12761ad4542835b058a00bc04480cb00cb05cc1358250805f2a141628681049a133c0178064819f20cc41d82ea808f0bac3034007870a1bfc54788b9150a00f42d28a8b06162a4451b8309011a021400085510a9216642cf8b0d02be08ec49d893d126e1ad40cc8007150a00f454587b30a0e011c34d80bb078e1a6435c872307721d4c3068143031a11943fb83ea808f2a2c3d98a37040e17ac26f87570dea0b2440584bd10760f442e084a5108e20fc4ee81fa800f2a240d9800703662a143d985070d3602ec1e386990d7228a422a841f058a1b42003c1a115122a2c3d98a3711721ab44b989c514520f3c003880b066e193c0c0809b019e0c0437d806901ca06d454f804701a6164a0d0c51d15250666542803d15161ecc5488a37000221540fc855d121e12cc12c85c1013608fc131415f8b4a2a2c3d9838506162a4451b808d010a1bfc54788b9000215442a48b0d0922108c31d815f151e22e41c2830b152228dc37f815508461244042897d0e4618e451b85a515161ecc54788b912fa28a4479872301ea18ec00085510a922c343278403107e050c1dc848503022a220afc3c70362123430e814b082a0664476862709660fc40af88150fb6068448b8aa108b218e44b98a930e8e146c1634455831a26a422a43eb861e149a0fdc5df0ae907e65458a91146e21542838a85007a137c1038a890a3a2a4c4b981d90c721f3c10e81f903f614da103ca8b0f6617ac38887cd066612f437782070c7602742ba840311ea0faa42aca910d360f1c34c86b90e4618e2388ca8b0f6617ac40282c900f112f654284b3121e096404985c100c2098a163c2c7097911664e289dd1526146c252414388b2050c544818d0e21083654987470a3608340da80290fcd212629088548a3b14743ad43858aa2164210ac2c5090e01640b9846281b32a3c49d88b9091a10541f88215070a129440e80d9074d0b9e4f482e68f8b22e445b8a948e8b161437c46f78b4a21222c8c44b0b211bc62d88a89196232e44b746e3831a0972368ca85007a1f1437b46c191722a3a2f7ca95117217ba317c8470ef113e627c84ea8c07021c40945fb985604d42ee438b87162bfc1c845d9951a22ec371418183021762110ca95149e17ea10bc2c50e89012e110804b042d0aae54582b7055512fe6748cfd0852239a173c93d0c5d02fe28380be85b31e344074051868e0142064c34700a3032402882d90872017c54742d981922a5402885e70ad622e4547405180a2015417282bf15090b56209820c837b2a5451b896280a306f40648603151e1a4c54a805105aa1eec44a8a850a42255c58485b30d8a0e641cb82e705c90b56547869301920b540de8439152a22e459983370da2148420986f0837b0b5430181bd097d0b5654282d505b210e40648a8f0d262a5445c8521127617942b984150d821b4437842d585b2180c58480510b661b1416a42d98a421d6a16ac39d07320e5c16a82d905cd0b5616a82e68de31bc419c896092d3252c02c481382f2204a4b1c6b90bdd22de29888b910f122563dc844e90c305c423148079276114c32646d78d4a1a9a064c603086606cc25f40a5819202941c4460395221b5c54a8a370a42180c21c8a8f117217cc209858b12ae0ce424386fb01351e6e54888651129180e54886d7152a148454788b90826255c19c85e7090e180c04d472186fe17ba36bc6d7161a25a219cc39706711b5e29083c28cf7) (ReplayFast.packedGroup 6 0x2c340524641856a17b231fca3703da2a42314c8a50d1d12b61a38956807f30ac5428135007d03964b980e486432a4c19084ad03c5188633a8dc71ba518660d782fb11bd0876209809b064a08722d0c28d0b41185628384ec83fb2a240c581fc8c1f0414019460d909a09da300c32d12150d2e65c891a860f0d2c18345c790022a2a07cca8d084608ec07c429d9472162454989730539170e37d85c28aff211c25b42d385a60b7454f45038f2a2a4227bc75710ad13ae0df8856894b2a3445784228917342468f4391868e0e42208ccc3198a1e843d38aa088132a1405c43e1927a24dc1d54367951e2a3435b88b909190be61a3887a854b14841a383c28543104454f429d8b16161430040c181820a94418427b9d2a2a4454984810d0e3a0c7078e271c721df40a78e9d0811030e28f80c2839f06c42298366818715fc14840c181822a4c15282a1053a0cac2c48b0b068e073c27584f70a06122c25282f307260f84205882f05f103063068a910186030426284a3151907b60bc81ec833b09ec2e3819c8c1b183421a84370e2918361a382a1054a1e1a25dc569105905a60b48732896b148c19b427984f212d425d86728c1333146618d111a2609fc3f485a88c0f1b2c4b986388bff088454945fd9516212c2de451591721f72218c43912e610c2254ca930a2a12a40f145ef82e215a429545df9526146c21f86648b9b20e412c82368b971c740d782fb0b770c2c46d420395161694101434d8042008c1a382f30642146c40e4035837e0d3401a45b789fa25222c9ca9512e6165a2c8c52f0ad22a3445c82d08a2703cc22985128a9b2a2430a879306290c6e45587a30635152642388870b7514fe0d981748a6f0b6c468452d8d72165a1b3c36703f106f654a88bf037914a60d785e10efd149e283803d0b9903e6311884701f114763b281b48a271d3c2ff436186c2148c27642ab95160aac57682ae89d30cac20983f289cf2a5421985a50cd90a4e16482930c95136e54a87750f3d12f6549832b0d550d6e196832b06b6043a252c021003215b2250c8b91519126e54280a9102d0dae31086ff06d51216226844b015210cc5488a37151e22e42a9849b090a14b224dc44d08960322242c8470dc111ee0548a848417082c6618209038232745778cc487832a3454788bd07810dee28989f2808f011c546437786f60dda232c807151d11663078a8e8423084454a41f992ea07e222ac91f1515107e1a386c4850f0a1c547441b90f22a52200c7e315290a061a3828087d727e42fe419383262a32142c28515150f465138a94830b1d4c0c243b7877a1642198c3311519058e21b816286a30d44304410f820e043a0c7c18f1c59081e10386f0875f1cd43fe43a18fa22a521c5c01d00321f0a1c2c023003e1f0a1b8c03d0d750d6e4c08a9286b321bc54643438f6e2a2a014c39300520e2219bc4e715d213c218ec4fd0f150c6e4fb863e862f1bfc3b1430192ca2a2a170c72115290b464948a94858f0c2418d41e39526129457184a0831f063c71741e183c6078407c428589722cdc259421395ca084a106c141041909463d984e2847f28dc2f7421d802e004417d858507cd083628484e8840f246c2f187fc83f706ec3ab8a8a83f32174411407b903e01ea0f7c3d3072e16ca0ccc487036a118c0378264830b1ee418b418186120c7207dca85007204bc07d412383061c0a08fce3707b903fe04d86fa81cb1ecc410407b868e146c29d801d00f5036640f853a81a309ac1368285075e0edc0da407b903e01760da82f306422072003c007150a034402e853f00f6022440c40d181a2166c0a040d1950a001c0688a85005903462cd81ae812f141c00c801b01fd02461d0882e80a7014c1c540838b36032202eca8d151e0174462812315122a1404185a515161ecc00385510a922c3451e8091149e01945148a91130626041e385eb100a0b2404b81c7028211ec064409795162a3c3d988c5147a293c514898101a2026c2098983078e0d1c0328a9109fe0614377857b01ca0964186811f01b20c3c1f98125070e02d40a084ec8123020c5868a930a361994057849b065628f4547805d118a169454286ff15161ecc2a885490b32167c2098279012e02441f9890900c62a2c21186b7068e00f42ae85b7017612f204bc4130656001c2a885490b4a2a2c547807b036a0324024809712621e1434984690c150346346803a80bb017458685a50b3e16642a4855101062a140918a89151a28f437f86f90136028c1b88181017606641a38a8f127622e437f86b506b60dec20980070aa216642cf811f024e050c16b813300f60324068884701c6188c200852883332a3c54688b9147a152404186ff150a154404d8371000e108c4318403108e01ec33180c8830328f454788b915161ecc1a385eb100a036401e850705921d5c2ae87cd00f207e206cc413030212ca02ecb0d0b4a167c2cc85490aa2020c542812315122a342098a3d151e22e437f8a8b0f66001c3498139107216f42a683470bd61bd4168860900ba036436a837107ce066432a832d00760cd43208507007a248c3e6807903dd07e61bc86b503df108c0d0c40106850666549851b0ab90176547860b0bca12341a986b70a0e00f42ae836d0f9a01e402e4123961a0292064c5e906b1029629083470eb5020e0418a8d150a))))) (q (q (q (ReplayFast.packedGroup 6 0x231c12e447f8b060e6c1cc85c888f323fc20987ac88d30bec4364455855e056a221c5e90a6606ba13ac2d704ea023c131441795161d544294291882e0a421e7c27103ad06a623e8af508f1069667e84291a0a2392086c10d1525068e0d381a5034606a41e780e4887b22e454a85690f8907fe0ff891b0f8e20244a043af84fe32e43e3834b193a25020cac45103290a8e15182af0cce056c1d744278e2a2a52020c27f00810f9e6f58826879737ac33c43458fd6188219fc7eb1ba90cf63b9862085b31dcc6ea420b841633d215dc20b19ed002e105800a8413082467a42af841233da151c209001504a60948cf2851b0a3432f4293851a16c20ffc1ff0cbd03ce079854884f70cf42e5425f84f62a2a11fc09b0ebd081e0db8710840321cc30041bd847e2a520c3c3450b75042e522818681ff220454a40f5821606f2078c0f50a2503be28a8a9481db162c07f40eb81de03c407680eb04bd07e654a8585077e0cfa0fac33f152905f605d8292807f05f401f82a5152905f614685b1041232bc65c820703ea349c0be41f5807e223c54a41c19116230c0fc417d884e05f201fc2ab151e070421c81f5007e2a2454783470f66141c0d982a50e2a2a320faca910866017c54641c1807e0294544419d9972067448d403f807e2a2c0e08749051a16c41048d27182a11541f3843d040e05f20e0c1c10ffa0a320e0cc9d0382082401f8d27084e08041518890832b199c16c417d84020a8c448403f807e0abc21c80a4807f0aac657820b151e07d409c8c2b03fe16c41a58427007e05f42218a8f027230ac0ff85b1069633f40ca42af8376203c54782bb055e22e454642af8b4a2bb42cb82ae875f224410042d98cda080215dc2ab151e0aec2d2805f15190aee1558a8f15222a343d986c10f3e0f2c3c484330b16157c1de859b05b107d60fa82aa854733dc0ad41f5857602e40fa81bb0bd907d654782a3075e1ecc44781f4875f2a4c1d787b3147225cc3d48652875f2a4415d81ec856733f4214866e84ff07fc2d8417d99ee33cc0be424799fa10a4245418b856607041048cfd087a10a41238d1f1a1233dc1d7828c821b062c086419d84fe0e2c3d5819c83eb141c0dd8347152a146c27681f50d91115e18685b28567327414685b10412002c22b8c9d056601445464457869633dc333815b048d10f667e800b085219ba213c00b19ee199a1f3cc2b026a0102159c28d0b6208240058d29056610a467e866e878b0c3c0814321952610b4190435b8a5e15a41e8428f91722a3a13dc7530b7d09de12b86a484c315dc48c42358eae1c1a0e5c04f07c9058621e868a828701fc231410f828214a2055c0ab0d262a3a055ca8d150a02ec2138a8f0d361a6419a8caf041630ac0ff85b11972081c67b815b0016199c67e803f032a0a3c102810f118a001c20984930136161430c83cb0ba619943f586210286043c05d8a85151e1a6c2cd8347118a001c209802300420c7c0e58a370e3600040558161124a11a43b1804f129a142c0d7414389120b6c69384bf1b7a171433c82350826124c2c284330ad21c640a18198846b2a44356871b0f7202ac229872f1c82234c33e86190d361a6419a83cb0ba623142c28a370e3602ac0b089250d4a3ad47078e271c721df417182350c62100c2524235800e066403d856904f5072e54884330b36104c27e830d0d16172c027855a821f0d1c05d8619000e2a3c34d8699066a2a147208427195e082c61581ff0b6232e41038cf702b6002c3338cfd007e065414782050826124c70c809b0b0a08d43d987fb142228741bf8d2704ee12fc3f58dbd0c42171433c810f0826124c547809b0b0a154c2a28a8d02860664011831f015a0d6c23f83e910be0ff41fa83fb0afa107c19c88770a49043e1f3853910da0cb42438e95151a380c0878261104e36cc0c68e2505361304315867f0d66148c3be8eb50b6e0b8c5488e830902072a11ac41309260cd411a85530f5215145148a8d146e28f4548894b111a11fa11ac007151a08d4514852f146e0f1422b41cb8d0e072a0a1c4130b0a09b4372814308c6013c03582fa88ff2a44209809b0b0a06d447b80ad09fa11fa30cc6191509109e02a891086b7026c546893b10b60d6c21183e91226109a056c31f015a0fa230cca4f0b36026c2c5800706a218641a384c50a151cd60578476808706d4187804307c918661a886188e6705ec42387db10051c8e003856a8e430144546471d8042006415b84870112175a292c51f12f1084e05c849283fb2a24292818b03fa0b9402a82128d471fec2b945ad8b4a0b62260c5ad1b8e1a8a0e5c4c10d4a072a167c407059e144230cc4130c3107f654480550a4a07f2346c63b0d191c56218823e8e23113444b44e3858a138a386c5e10e0d1c0e3c7896c8df72a5402f8b5103211bd619a8a94892f126424b818305e62072378c0bb081212ca0a5c14b02920c5236dc34708491b566e385d50ced1b4639488a70a751b1611987708d7715a420d44f98a2e13e2269c58309a51ae649584c48d1b2a34346845c85230ba414846ab82e6118a347c12f009204aa1d1c3a301211a3637f8490825b04b441e403b95160dfc01d4675864a0d3c1c4434b951232bc2f1834a8cdb056c44846658b6232bc65c8207112609dc4478d268c9f22bc546433f8a962c3419f42a5854a) (ReplayFast.packedGroup 6 0x12661d181de892f38842ea88e28083088c020447f9d1211fa15ec2bd0d11053e0a7868888ff053c74f44799c4e38ea234ce250cfd11867128e3a88a31144337400b8016199a22bcedf0d09110e76f85aa885f3b8434243cd9dc216ba1d1cee10b550a7e20a82590ba101fe03f8a8c830324040c04291879a2a3212ec433053d02461d180908353161c148416182c22a42083c1a9152103d608380f481e31a6c078412984ba04a2020c041123510961f1867c88431a4c05d882a86030f1c18040f786ce03da159c00b0565102660a85fa87df103421543dd951e0fbc21084251526102454884a107b910961f78a9508432a4c21f85e68813018c1f7c2a5152a1ecc37d8a8c84e709cc17942719a2609c468843e7804600841d843e58032006c1d843dd952a1ecc2c986c90bcd042e4a1810a867f0d1c19f43cd8c7622d43bc43c389823832052ccb901490ebe3d98a94856f33f415b43a99522292442f80c480cb1ecc03241a5885e0692190c49d064103ce6dd80f2856f10bc15b433f8a420f0a079c33f01e50e9e2ea876c85db23bc75a82ec873300643f843958d762a52022c027008a0f9210bc1af0282085a146ca9109960a321bfc3dd1c321cc21b0ccfd08522482107c20f15150c8e2b489688643175449c431d885213ea16cc5e3085e0b6216fc9f70c890b666938cfd056f34142148868853f10e421685fe8537174c70c8e20852b2a2c3498852801f004c00781b70e19098e12c826284cf02ac1684043816e010a11bc52d1529089e6618cc5045a1b143e141fd8a3607f2109c3530d6e18720fdc521066d07de6dd82d880f7015c03d41cd87d22c041f741c3908e0b7a0c7cdbd053506160e681fb151100ae27f802a827f09741a58c9c827b046c1c4412b813613a2086ccaf075d03ce1f38dc71b9d03a654786930d0501a607484090b46167414f834700d20e74209809b0092108409f84b10256145c09e402581360092034ca8500c62a3c07485a5152a2a343a0856b00d20d1c27e80f3053e0a545768409029a1c740f6810d090e06d40ab80510a5e1644423808715121fd43fc8267031a05fc0e1823b126e24f40c78057046e003430b8185035d063e27e834706c21ba421c818e838718742e7837f038605242f08360830b00041bf40f38ff616440868a8480d32a1403180e90b4a2a5454687410ad62a3c49d86a30b220a5457684ff02f2204c034802f005613d401b821310721d240fb86930c9a089c11885e50ede0c540c286cf01e6114a034c0e90b4a2a343a080630ad62a54547893b0d46164431e8a850c060b4414f859d0b461024243831f074601a426c84e10bc20f3434982b680d305e427f80690ffd0ade02782368427104c109414d872e115a086c71d056e252c02c82f308ad03f620280d681d310240dd864081cf1d9c1b740698a5e28dc31e893f0e2d018e549832b085a023403184cb0a36104c0248347073a0e52031ca930b120434544851b06420064547806300d22a2c41c8693068e13dc32588530592055c2ca40699526019e216851b068e0c72031c3471526146c03182e900320c842b6406395261624086841301262a2428d832b085a12ac25483230732018c03383f700d21dc426684f10f1603a40738a8b09ee053407e811104c505361f28121017609640a643998c622a12191ca930b1209d20bec6ff06b10536545817d050a175a068c0d102990c4e12c82db09710a36548842d02b10976146891b0f8e20242d0407f93961b2c197864300fd083e055886a831f13f438e835b12960bcc22b81d082bf1ed43e188f8819b0f740c78e34814b088c48d409d934e26a4322408d9526146c0f1407f951a2924311407b80aa1182030c973152a1b6c03d808d0dbe25cc54a807f013a26b44bb89b3019a25d454785a515160f1c0528259074e2a142c1859f0b32146c12e806104c5029654a85a515162a3c04e896715121d542bd828508c21ef40a487c10626029432788fd0c15029604e8a830cb501ee4b98a950b06023436f897512ee2a3c2d28a8b078e167c2cc851b00fe26cc4d68439002600545428a8d068e0294544875500f6160c04e825902be0c8a03dc4b908c20b240a4849b08b601ea0afc06104c5054e2c0832b121502364b98a9500fe027406681c70b4a054c4ba8977151e2a2c1e3820f09660e9c21c815e80c3126440e849707360e6403080690119060648287990e79057e04e84b304b2160c12e818304c6134c54282bf009e01240d782fb09d206040af43a784b2134c2f4420f868e25cc54a85a51516146c21c855c819b146c03f8973136625dc4d6897508721b4c366820f15160d1c1d380cd0dbe054c2ae84b2874f0d1c28d8439066d022e54487550115033654a8a8f0d222a2c1d48347084a135c54680cd02920e9a212c3470c290ea63678347074e135c30a420f92e62a5421c85a50a3616041078a950b4a0efc1de878d09dd01fe03f8a8e8563102415841fd8656104c221407f92e62a541a3807f0849024604883a9090d01fe4b98a8d068e146c21c8615152a26c44d989af135a10e40df81b705f62a540df81b708d222bc0d9858303ea11e420a81fd03f6167c2c1834d08fe023c04c84970a760504132832700fd0e9e42c81b3151220e40a28460812302441d3407f80fe20d223fc58308fe20741c6849900ae)) (q (ReplayFast.packedGroup 6 0x135c09d877d01be0b642ee8c1481cb24ac0a0824481c704ec26b83a303bd037e6e3849680cb019c54583dd18560434019886d1d2a104c04d8135018e2a442408a8d14923a0c70c85d51c0600fc6d98caf1512349c3d988b9041e1c8c0d1829d01ca3054408881519fa122c29c8a4b0bf613dc64e8e411122037c306833d04ae03cc0fb818f078611a4710863308c21a1c3be813b09ae133414b82ed1d521c9408f86a50d4d00ce03284fd00ce2a2c1ee8a89007a067401982950eae155a019c0671516031c54688af0ad601940ce82c300ce2a2c0ce8a8d00ca031c45780e30ad613f41a385990b3e10cc391803d0b0a061c0fa856108e2107c01980e70ce6185426082d7036e02d43c140e380ca1044032800f151a22bc1a380c700ce2a2c1ee8a890f6628f410782670906097416485b709da145c28f83790282034c23d80950cc609640928579026604c407186730aca14420cec06715160f745448a8d018e20441078a9500ca10cc1ca4065818e2a340338a8b15220e1c0ce806507ba2a240ee82950eae161412281f483bb031c546806715162a441c3819d03ba161472085990b3e327403284811d06174c7018c1500ce2a2c01f85d51b8e19dc6d98d2707ba30ac0868caf091622444418939084a18cc67e813509f6183439688e311b21df40a7842f03be0e8c26b813b08fe3a54375834d02561aa4113827683bb031c5468a91070e0d440ee892b09890776063806715162a440328554833b031c546806715162a441c38e41026a0f74544874900ca12045248e83115e174c2ea8e03007e36cc6578d27052a30ac13f810d0576067407b8891067a109431981dd018e2a345488387089611342cd80c883bb371c0ee8e950d0e10bc0ef83a309ae04ec3be88d911c61cb416c85dd182907761a88507007a104c04d83470a360cac3938615103a0da40db81dd108e198c2e0835711090b0e01e8433058a0b0c46a4411952a10cc2aa42c392561bca063ca93018e21b206fc41103aa24dc2c640c780c62a4c0638a950b0610fc54688af0a360d1c5488a49007a141c1a883370c2a06dc2cf85990136104c23c812b0e4e037c1b488470cc6221437f842304761ad42e082c30ecd03de69382bb02b6224449c8dc71105031e0318a91151a22bc549806715161ecc3648a3d0b12146c1a3809b08260cac23c874b02561c9c3a380c7031a0c3c01e8507066e15741b480070cd2211c32b85f1078e23ec48780f6819b1c3c3be80cd1c4217544714529951620443a488390d2612e224bce19092d048e04d825902461fda1afc259013602dc1af4231868e17f2107ca8b0f66083c24140b780ce2a2c1ee8a89009e02dc2e64075846201d221dc18d08751466291807a80cf0aac03385190f662a3c5468483111d019e0dd85071526146415587b3151e2a3403380bf068e109c54843cb9c321c3c2308729114e38843e183ca8a4b23cc70c450f8b661bfc0aa437989fa0d1c185850f06f216ca19dc97d0675143e1de830b060d0036027800c86bf134c0d740fb86be03ea109c03d0a1e053418682128a332a54447445595121e74324821f0f4902e605c82db08a914561fa82268a2704bc289405b8a72016a289c039073a24b2280c34d0a75125e70180f30e5a380c24b846089f730ac0868caf151217ec27bc1290e9a238227ac629026913c630b831488f32a4c28d85b4828f146c195881c8167051c059429b91b20a6c23c4483952a22e424144ef864e0322158c2b503760ac2276c4330f0d05a62f0814102d1057e701815e8727026c2098392853303cc1f186330d0e115c0ef844309ae0a6409d44e9924e1a5422b84e903bd0026526800889d3110c177c4d705de0e9439242bd9c4211e43be82bc8727138419c8488857b0b8c37582bd124e0e4a270c04912a50a2609d84d682cb05940da415f8e1e11840af8288874b0e94742400b8416002a15dc0a505750fae4ac83ea8943161404d85b8888f371c70c8db3085233f443485011c321bac08f815f0dad0a663be870f08c2057c14c443b888e2a220c3c43b077a061a1e5c4a111c50dae1b5884f0795136619681cc8933104448a8670819b04ec34a842f03be0e8c17780cd0e490f361a386148727135c1e68498855f12f417d4299831e0f0c71041a58a320e6c1c9404185260104157815b19fa0a6409481a50c122392052c10d04fe0292177ceaf05dd0f3675683cc89af3ab4177442f9d6a10ba22bceb508ad133675a85a688d31d0c23443cb879611a21f1c3e308d1132e3a1867c86d70f2c33e43698ef20daa0e8c36903a102fe2d280be84e309c454a44c1828218520e9c1d30a6902fe21f80be82a72a4c21f8153043a146c25e81fc8777330c662822d077512fe13185c2895716841b0436b86d6188a020c041027d02fe1a380be8953146c27b41a98a3e06a21c3ca95149e25cc51b88b307a100a6195802887070e0c1c384ec825304a468244a1856e1cb21d2c3a51d0512760288c9c81830ad406085ec851b0cac2c084a683f32a4427e828c82c72a542b48b0d02c607e42f4884886e7001c39f436989fa0d1c186839706e509c651688b08427084c1b4415f99d21ca4453827102bd0e961d28696827f0a4c09f449b952a233432b448b8576056a237c47308dd1156209809b0d1d067667e8455033a122a237c46f0b65) (q (ReplayFast.packedGroup 6 0xff40b2405f807e054a02dc06715160f745448285052a02ec249403f8066019c54583dd15122a3449d88af007e2a4421984ff00b61d4c3a4805f06a6222c22986c7028a0f1c32a84dd091a23ac0be405f80ce2a2c1ee8a8900b61d5c01f8a91151a22bc019893b06e61874039846680b7019c54583dd0066003c01f8a9100b62a241f58433151a22bc49d828500fe1a6434d80771116114c3d881c90e7217e41a1881500d60d4401f8a9108662a34457805f006501de546803300ce2a2c1ee800f050a2a2402d893b115e00fc548843300fe119c039c351007e2a442198a8d115e00cc0338a8b11da0d6437f885b10fe033a035c2eb03020b7a02fc3590dfe033a02dc03f00c62a4201fc05b00662a34457886706b223b447885d900ce2a2c1ee8a8907720e3c01f405b8b0a2a3401988af10ce0d644848a93087e0d44095851b055d012e3e987df0bf1011e17480c2807f22bc22c400f826a019c54583dd1512096441c803f00f2003c0238a9109fe019c54583dd151220e40198a8d04b20afc02b8433115e24ec01f807f01a623b4025861f102a227439d400f8b0a026c20980b7057e017c02487f704c63a54039805b077e0bec262806d00d607240338a8b07ba2a242c2826300b6176c454883904b20afc02b8e19166a00cc03b84ff001e166429e80e30066019c54580f101bd038e0f880e308fa11241c181cc80ef39047018a8d00ce349c54583dd195e30ac086848b112209fc1518cfd00662a4474184810bb2114c60a807709f618341a2867b0c661a1c21781df0746135c09d877d0e1e371c19040e3951a24ec2ec886708a60d6430e81a109b20e3a06fc033151a24ec0338a8b01be222c42d861d084206d418f83e907fa0d6206fc3011515034e05b8585008e2a442198a8d115e00cc0338a8b06b21bfc42d87f7019e01ac0e4887d078e0a443b081b0819f0bec10880d31109012e457893b151220ec4198b35019e23d4476818113ee195430f804b0c8d034e331852f0c5d01fe5468a8b0f66001c0558a4f147a28a440283470ec20cd43468336808f2a344578033127600fc0338a8b07ba2a2441d8833166a0ee40e0810b066217644338a490e0a0f1c0e78453094a011c0848181065e271439b872b03ae1f5c3e485ea80f3167c28f813680ef02ac20c403f807e054a02fc25900ce2a2c1ee8a890136134c2c1883905f60ca405a81228083026c4a7403f807e018c548403f9526146c21f8a930066104c04d80b7097a0bec3938a8d115e29240c94033951e01fc54a8a8d00ce2a2c3d986fb00c6019c54583dd00fe2a545448c15151a1ecc0c8858b00be10e437d8e971526141c01987a9007e36cc6938a911d06037c24d833b193a0f1c701834708f21d2c03c842700ee30ac0698e41026a104c0208cfd04b20cf4094860d1b8e0d3429d86d101e61cb44158425023e02d4319829b01c61df41b384e911f60dfa071c6fd0a4e027c11e82190781037e5458a950f6605bc11b8699100901fe019806715160f74544803d0a0e038c54783bf077a050403f82950e92155a03fc033077e0ef40a08e03151a390454785db01c6019c54586930a0e00f41a385d5007e36cc1ee8caf1512349c5488e83149203dc2a885990b3e2c3414a841709821d4c3a4851b0a2e137464e80df15263a5437f84811b8e19dc09f85a1091622444418939084a18cc343842f03be0e8c26b813b0efa0a6c1e588e312b60fac17f88730e5a123415b86b5127a24dc6618cc50e3e04941cf87a1030201fc31640f780660efc1de834701ca0322071c507007a0d1c019806715160f7454483510272167c586854701c605341df83bd05f6043c260814102da05fc28b82a901ee1d242ab40f7861e148c04d80f700ae01241c084bf036a1b9c13e827506b903de04d8413057e049c05d831281c700cc1a8850701c60efc1de82fb02820dc2071c033027216642cf8e03151a39042a88db300ce2a2c01f8d2707ba32bc615810d0916224419e8a8f0baa2a2407b8131077e0ef46e3888301c61cb416c85fb1829038e7418a9111c60dac14d86330efa038a09cc03306a20d1c07282fa81c7120474180e300ce2a2c1ee8a890772204458687490a3601841af84b9078e07f41d48189139a0a32071c14f01c504c620983bd1526177c381827903120bec05481ca824b19c424c897081c710bc74a80e2823f175447140e5889a142a06fc90d1239031e46c877d05c603341d282bc8133249c26b8725099a3aa417681de806700cc5474079951620e454a87b310a6097c20b80d30952136c2188a9080cb06fc0164033818e2a34019806500f22a54219839480f30d1c0338a8b07ba2a243d98a3d11721c8c13384830b6e13b40698585030e050412c8839013201e420a837d0d6a123203cc933057d01965488033018e2a340338a8b07ba2a240328079152a16140fa80df052a1d5c12240df80ce2a2c1ee80650a522a2203cc06715161a4c1ee8a891072104c04d8a49068e1ecc45c820f0e460a7409c8483096608c416481a9076a14e410e8757089a150c01e85070f9a01e405482cf062206841b4406580ca00cc54a858503ea087407280650066031c4368e951c82019c54583dd195e30ac15d810d026a2a442408e831c321754701803f1b662a24693815b11220cf407b83e30c661a1c21781df0746) (ReplayFast.packedGroup 6 0x444b985850b3601f42438489017e098c13282d70a86158c0c687670692013c03d81af00da1c2a03ec55b0672015c2918517097e09a4137882f07ea033a022ca8f007e003c003821d0136166c0d48413068e01f408a8045043a026c209811f0092034c1ce82bf01520964082411f8a8a1d1419684130136161429c854301f62a2c07c8a9301560d1c0088973000e22b4243825904ca12cc0c68a17096a18aa08ac115008a087404d84130092034c1ce82bf015209640824115817e15f4209809b0b0a02b418f841f039a0fd41fd850c820b03e454980fb151602ac2598a17068e00444b98349031a081a03ec011151a28dc1478585151e03ec54580f9152625cc0558007096e121449d8867041a19ac2b98243091e05740dc862709661ccc00182590a8a22b2022ca8f01f62a2c07c8a93002202ac06181050b7e01f407d8a8b151e03e454980ab020a16fc0088973142e28440028585007e003c0038347022a15142a18045066e2512022c347151e2a2c41c80c30b7e1eec25a8239151a0424283803d05020ae402286b50b6605ec37f81eb02aa115419b4115868e03ec5458a8f01f22a4c05581050b7e2844007811f151a141c0858114823f03ec5458a8f01f22a4c05585bf1422003c15c8239020a00fc00886811006093c0bd826d05e6011454641158d6a0c5c2d9410b873a0e5c05f4109907201443bb876b0ede13c42794045868e2a3c35a834715162a3c2df87bb047225cc28385b30dfe140c0aa86390922067c0cd877704820dec2228650807f2a3c00780fb1516004407c8a930156001c2198569046a252c54687a9068e28dc022803f018608e415c807d09fa05344b48019073a07442d986b70dfe11cc3b18802808b0044547800f0ad21ea4022857f102501160078569129603ec545801101f22a4c055888d068e13f40a681d105e606d435b83670b66144c54684150dfe11cc0228a370ec6036c1254105943a16fa00ac0d5049500460088a91000e0d1c2764011950a00442cd814080232a44003801500220ef446b410385e612c207dc00705b60ac207cc0070db5003e0078a8481ef222448e882f0f7d03464a880d081e70d1c28d834d00ba03ec29d40f187c20552071c01f00362a4418581f881bf003c1d740d3825e0f52061c7b904bd02fe24382c50d560162029c1eb10e2014a05ec17b02f2181a014c51b0051009612c8839004902de28281e481672a4427f81790e6a1c5a049c521095901de45c8a8e804300845424031807a08b46628cc304660e141dd835d0666022413680930ee202ca010c88f00ee2a340108031151e2a540dd8a370b1e17cc54984390a360f3203bc2231512178c0dd82b503da2a42018ca8f151a1d0445c88af0bb62a542c28a9511960ac40fa8567198a330c119822d01860e141c582dd07da1454169402184462a242f181bb151a0ad438f83850716141c01e8077068e07b40f38a910062088c54485e303760ad40f68347007a019c5468385071602dc0718a8f04462a242f1850703760d1c15a858b151a08b46628cc3046600841cb85a9017a14bc31f8a950b4a152c2ed80bf06c6117417c40bf8b66209405780bf0a3e21ea05fc407080a162c1ae882f068102f61cb8a8f080e101411d81bb056a07b45488507068e03c454a85a5056202f443381550a62232c16940bd8b66209437f80a302aa22bc29888cb01860fc205bc1d501be2a5406980b70a5e0162018ca93017e146c54a8431146e24d407b80f30d7a1bf429380cb0dfe0754044863907b6065c07c8031017a131c220810281e72a341a3893504462a242f181bb056a07b45488a370a0e10c401e81e701e6088c54485e303760ad40f68a91151a28dc1a38507198a330c010839701e216a2079c0f303a9040e04281e281ef2a341a3893504462a242f181bb056a07b45488a370a0e10c401e81e70e261c7c11d80f3037207541cb80f081e72a4443287ed0c7103c649a866b0a1d038e2c5834701c6141c01e839706ea0c241118a890bc606ec03b84c702ea03c404380c881e3330c0f040e384462a242f181bb056a07b403b803d00ce2a343e181d50112037c54a85a501a602dc297854b0cba040c41484c681bf2a444b98a37016d034e21c86f6801327e400440cf953e0d741d683ee8187102c15040b791460c0c28481e680ff1b2c31a81b90e6e0f3a025ca91009605dc083407d951a12dc0a8846480ef141c1b840739b6617540c5867680d71d243ab817480bf141c01e81ea80b715a4301404b80fa050a020c2c5007a1bca01fc433151620e400382350cc1003e0338a8b07ba2a2400787490eae012c01f806715160f74544800f06a2104c10e87530eaa1d5c04d858500662a44546893b020a219c52485d90e0a0d64377884700821b7436f832d040204541f4891308ea032426283fd00060592020c41315261c0c0c4804080970b140f6400f80b61f540338a8b001e0a1402d8033151a1a6c3d781050f62216c02586b080b7019c00785f90fc2019c54583dd1512003c14286af00b62a3402f843300d6176c1df83bd00e6019c019885b00961ac2039c3c70392085a035c06715160a14055839480b700cc546805f00ce2a2c1ee8a8915220ee452485d9007e026c2c2800f050a1a6c1e381050dba00040c9832d0402104c02d835107d2244c26281410192)))) (q (q (ReplayFast.packedGroup 6 0x54461585070192196422583bd024a00c2006cdc711d1001654285a50b3600342628005077a16b2002c005060902c605885a505b60ac2058ca8f001e33a4693815d027d02462ea89391b8e220a045c1bb0181020e6e3832080871bfc46e40399b660e9a00ac015040500de0248036802b0d1c00a80e5007100560418a8f008633f40078ce9085211442d282930412091c6938891040a16642cf8e03151a161400a8e831c32390428b8091151e134426f80430a42148c5498cfd001e33a421484510b4a0a4c10482471a4e22441028b0d151a380c00a8e831c32390461588391b8e1b5404587490a9a0d2c10d815d08da0c84058408b8826026c6158a8f0a42148c0078a8d0b0a2a1403282c50072072444b816b031a1d640f4808b015a183a048c08102ba0d1406e867b0c6603343be870f1b8e0c82041c34701062c3404840dd813603da058c67b02d9024610e84c081072a142cd4081821a12740ff4043855a00e6542821d01050056546841301022a3c219800f0ad22a144a580ff024e01e42cc8015151e003c07f8599086610f403c821d0ad2049c542894b082602042cd806510ce24ec30883470162010c0da81af00922184468809104aa0e3426f861a802b13f41a3814d002a06d44b4863107ee0ffc16083c9113d00561a384fd151e003c2b4894b00ca00642498039073a032c237801481632a3c03c809b0b0a003c2098a85063e058c1f480b107fa0fec3f386250a2e0592040ca8f001e2a142b480810e920ae4098817908c614ac07085db0a8e03741a38a8f001e04c42cc859f150a15a40c4819901a2145c27040e1886615a409340dd951e15a43498839010204ac2e38a8502f20d94546813110361d2403288670bca0bdc4ae89550db22904031813911910206542859b010208740a04081950a05e40ba40659522066c2cf84fd151e003c542857d08662a340c885690b360194209827b0bde05c425d81610096041c23188470dfe0c34070830f036a144c06e808106ba2a7c0e8878107f224ec21e8624833703fc548419785362a320c8c2c51509063e24984868317061c16280870c0604a42eb85710206147c0684017802e004c54482c50a0e00f40a082cd128e1e5c21d418989fa053209ec17900d5047608e813c830f0ebc44641859c3222a438741818f2201720a7c089029d04be1628993132a1d8c3504075921218c41794037806e04bc03a417f87c6213c212401581b600520bec0bb0eb905be35b85c082db18cc387877d01990596423897882c710341fa81cc82933a0c3be82a7019b3a545498a911d0612040a440c78e1e031c3be88e305e20f9c1f280cd06463a0a0aeccfd063900862fb802082a710544ad8492804321a434f8d27004223e2081c347020503f601e8507019603f40da4151858a05ac0e2414f84da09220a4c687051204ea0a1c397042500460d381ad0021037e06f800f0df504ee0a1813b08ad00ce0198446808f011c547404b80962a12061ca8b01862a52032c065150905162b48591152902de2cc80b680f30ba403c406780ce201454a40df81be2a120a1c14303bd019e0338a84806700cc5424143888600141d1404f809e2a5205ec0bd1529031e00280c6819b0014066400980122a5209dc005085d04e6002816281ff001407f403b80762a5209bc00503e904d62bf8a9482670d9c54a4131800a03fa095c00509cd04a61288a94824f001420d4125800a1002091c0050421047e31b8a94822b1ffc54a4109908a2a52082c1d9152903ee2278a9481f3260454a40eb94162a52074ca4d1529033e3dd8a94818b001417e40bf91722a52055c973152902664be8a9480fb260c54a407b8f722a5203bc81f061e026c24381b5047e13542dc406d8136098a02eca950f762304168405985d20b5c3b3405382821d42027c069151e2a440028973009e0d1c54288b901de163c13888a10ff21fbc3fa8a4d00a20b9c02981ad0356004424f841505b6026c1c985370dc61462029ca89149a2a444b9800504e228dc54286e90756015c04e80c510be0b8430b814908b614da027ca91146e1fec03b8266805713fc01b805300560c940a040478d26210c4068010808b02a41e2402f805e017201fc415091900be00c801d0a7500460d5895e800f06143a481ec800b2a14546800515122a3c0038347005e004424281fa8023003c07d8a8b00a20b140d980f9152602ac1a38521000e05d4283828102e6150c02c810b0a4e16cc4678366800b03ec5458007000a0d441a3884b0aa61ae2002c03f1d062a3c007842919d203ec5458e4101f22a4c0088973090202ac6938e95000e33f40228a4f008e130c074895b018616fc11c8db306a628443dd80050baa0d9c0c58dc7052619dc10482471122220c5468e030ba60cfc49c8caf027e132c2fb863310d21a1c39688e305361df404c86eb0d521a940848527193a0754255404781f22a4c0228a4f002225cc00383470afa104c023804f0032006c00e8049025e124c1ce8043071a02d41c88349098a145c0c6858507ae0f7c07582610d39013e04d8007008e03e4549801101f62a3c54580ab008a2a342be8a37068e013c22583bd0b0a0c941db82c704c212241f986ff090e0b5c484857509421d9c44f82c9072204cc08881c2809f03e45498a8f008a0d1c5278007008e003c2be80f91526) (q (ReplayFast.packedGroup 6 0x1384012821e806701a4693869300b600cc018404180c62a1405d813d016a0104033830b015205c4007836301b61d64542830d036a011c41c800f01260bcc01b80f50db20c52023ca85061a06d404d800f080e0d5407a84e1082a147c28b80d301a2036c06a85d680772a14135817700ca118c2b8856f151a01d404184fd068e00ec000830b078e0564057889b00b216ca01dc02d00ca008a00cca8508260064044863107ee055c1ff83d907ae0b04165839905d2227a00ac88d1509003e542800f15220c3400a8a89005a1bfc18582ab027a00d41878a8d0102035c01e888d02ce05f42f281b5001a133c14580490ec602dc04380a90de20a7c297810f04b6218201aca8505562a3404080d71522008e54284e3010e05a40d7400f801e0334546400f950a003c04d841300fe0aac546808101ee04144508075015a0c3c5428a8d0a0e00f4162817d015e032c04485c0803f012415f400f950a01fc37f801515120aac00d801f004609ac546808101ae03ec0538079114201b40cc826508e201bc038806b001e022c5468081151202c43cd809d01e218d2016ca85037e00b200aca85002a0aac1a3852107a601145488957090e03b40558a8c802b00d401d8014808b2a1439086be80772a141558051151900565428521068e0b9402a86bf0a7e0544283803d058a1bf40b98a9106ea03e41cb82f3061e0114047812d0826028400a8120806b2a14495803b006a2a3201dc2ab150900d6542841300aa013429080510cea05440d74009800a2a2402788390e922a1454780df017e16f400485c7019e1dac18a80570c2e00ec37a800104e2011c0ed80a9007a061c1628035035e021c30186c30252175c2b884050232040a082c00503010176002805c80fb001403e40bd800a02f2061c005018503fe002800881fb001414c40fb800a09c207cc005026903de00281bc81eb001409940ef800a03d2075c00501dd03a6002812881cf001417040e5800a0f42070c00507410376002822081af00142b540cd800a128a064c00505a1031e002811e818b001408a40c1800a042205bc0050ae62a52058c005020902be00280fa80cf001403340ab800a163a053c0050839028e00285588133001407c4091800a1bd2046c00501d5022e00280e8810700140674081800a02fa03fc005015501ee002809880f300143c84075800a01ea032c005075d005608981170711001600282a51511001654282ab151a2a3c0028693002a2a3c457895b016e1232002c005151900866748cfd0852008202dc409150900766e38038801f0b1402f400d847624ec0e84005951e003c0328351011a005445780b7000a15a4409805b1c06211c060800d092a26444c4852504f623c415680a6801b0d1c547800f0ad2016c085800d0a360ab427787e6801b023400a82ab151e003c6748c2b04fe0824040815b111e349c44882a500ca22bc05b85691026211c24a8903120e19c40458083120203044cb8991148204f409782c50a9e174c0ca86d50cf632bc1a38e4115263a541f580c7001a007431a807f00060c8c0c4831b0c0a1dea00ecd2718562a3c0078ce9193a25041b04005811a01d42cd8e0301221614547800f06a2131474182ab011a02dc152834719d230ac13f82090102056c4478d271122065400a86d5115e0194720808b010605fc31980cd0efa001464e801d0a5e04dc0918079077a06dc44b88470982063424a852303e501e6547800f1032048a00eca930556023405b801500ca2a3c00e80b100f2219c0e0845f078d01d605b8a8f002a22bc0078065021614bc00e80c10326138c03a4091868e146c15684ef0fcd02361d98a888117349c547800f19d2057203cca8f002a019445780c90325007654780b701620054457800f00f2141c1a38a850afa00f416280c10b82101400e83970b661bfc05180af094a12440468253105e145c0f7401d816e00741a88347090e022c0728091018902360bd88750bea10e404640b780f20d1c547800f047624ec35a80b7012e2a141cb839b02160a0c01e82c50ac624bc0b7876701120b5c11281b4816302c454240c991da1232058c015151e22bc03c8507068e15f401e80c9003a02c4045828304d2121c06b8015151e22bc0328193113a23b423340d786da0d7428b81ee81930d44064859b098903261a3850b06a20312045ca8f001e22bc06084e3068e141c058801d161a0b1401e857d00f2019412682530a7a05ac49580c901161bfc18484a5036a2424272408b8632035c04581b481af0d1c2d980e7060e0b5c1bb40c1868e141c0588a8f058a00f42be807900ca211c04487630dc21bfc20f85b301ce19cc179827305e902c6547800f00ca158c137810b049a211c3b186e10dd9007603c8507068e2a3c457800f00ca00742b1826f049a211c3b186e100850076289822f04560e7400e801b00322a3c2be88af00ca035c07e835d081e064c484842a81230d44547800f058a00f403c8507068e1314043892b0a82042c10a8613049e0db42d9826f04d20d74057851703a613e2045c4e51212064a018c9270d2a0bbc09d4005800a024400a80311a4e16940454031951e00546d98083001e33a41438c2b03fe0572002c0b1032e32bc00a8a8f115e003c67485d5068e238c0028d27150a30542cd857d0b4233f42148079001a0d843da85e309ea) (ReplayFast.packedGroup 5 0x2a14016802f15260054546801f09fe008c0058a85151a0094657802d010200140bc802f152600445448749002a007c011800d09fe016c0048013086e251c0c6834700a6003c2608797018a148c06486450fe602da008ca85004a32bc0028c2b193a25040a88008801700f41a382f3001e0dba004ca85151a0094657802d19d2002c10580810036091c2148cfd000a30ac05285f711ca081436a8e031b8e0084190817f005e2a4c00a801f00460ec400682c51c8206bc05480870c0602542eb852f028a0d6c070858b1c3201a42098d27031e057c18f877d07d20b8c1fe84230012216c0604009950a00140168ce9151a020467e8025195e30ac05285f7005e005400f80230762380c74a8e410066050a002ca85005a00bc5498a8d004a007c040801b01f605e41628a890d260d1c03480c3000a2a145468693010200440128a8901fe1d2400485c7086e210c4fb8016800b00ac0d781c7010e180c05785d7028a050c02f8487045e009c002818a80570544542401f950a0d4200dca8506a22a145468081005e2a4c03e8099078e0d1c0168015003610542468841001a0c2c011401b805e2a4c03f8439005a005401c8a8500d200b40188087151a00bc549807d01320f1c1a3807f087200540bc82c509fe0094544801b005600343a4801f150a00bc54984ff151a020429781450ec60304021401f88ee1bfc01a808d0b7a12cc12c801e807300e4025802f152601fc21c8145007500e65428a8d010200bc549807d01320f1c1a3807f087200340da8189016602dc0a24031950a2a340178a9300fa02641e38347005a005416288130bae14bc135805d015e0bcc018402f805e018a01aca8502f20b140408813029e00343b1402f868e2a14016801502f2146c21682c509fe2a3404084eb005e02ec34d8699012200d401e834d01e6003c179830f018a00c444c8100805f2a140168015151a020401c802d00c200bc0718022805f2a1401680150a362a34040800d007e00ba01cc035001a123420a851b0052147201ac51b085a13fc0168a8d0102008c0c184af064e129c2c580ab06b62142018ca85151a13f400785b2805b2a3406f8062804b2a3454282e501021c0454983470a42014435f8a91014e162c1c94019950a182c2f283530a4d003e5428dc7001e0d8c0398db31c820d5c04080d719d20114657820b151204f401683470baa380c185830d00d2104c0a38025150a011454480810826026c007823b061600b406b830d019a006401a81b50082054c069869309190096693813f1d2a38640ae815b0e5a22444718039092e38840bf877d05c600c43758729004601040da846b006e))) (q (ReplayFast.packedGroup 4 0x143498075015e0d1c04080011522000c066895b152603d400c851b012e0cac2b6811c80072a140008a910102001c70180050d2601d404180af0a0e0d1c03c8025151220e41628e410006026c6e380731b6601946578ce90416091c1cb839d09120b6c08d8d2705aa224400e817f0292125c0ae813e80071ad42d9848d0dfe1b643b1842301d2000c201863080072a14209809b0a0e01e454482f30a0216cc54986ff1142055405681b5000600dc05e806b0629001e2c488a11525001654680071c8200946578e030012016c0028025195e0acc0328ce90416091c2148cfd185602942fb88e5040a00841a28e0300022a440668dc70baa0c840bf8149150a38640c2815f0172349a004ca85000e000454880ab0b16033470c8481004a32bc159806519d2082c123842919fa30ac05285f711ca08141628e411d0603a440f883701f23a546938db302ba0cf402d80fc800f2a4c002ca85058a162440f834d068e104c28d830f01b20e4c16a81110e1100060178a9309fe2a34040801b000a000421a80071276030406480dd0146031c2c58085013e1be2003ca85000a10d41a78001003600b40178a93002a05e416284ff151a02040128a890312001c18580c51082237407280e7036a121c2c5869b00d201b430e84b9029608a43b5805e800b) (q (ReplayFast.packedGroup 1 0x3dc03d80ef078e0d1c0758a930a3610e42ae8a8508260d1c28d834d0b120cac2648029072603640d2811100ee0ba416b863107fe0d72001ca8d0106) (ReplayFast.packedGroup 0 0x5478a8505562a340008a910006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000400000040000040000010000000000008000490a00000a4200080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000400000040000040000010000000000008000490a00000a4200080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000400000040000040000010000000000008000490a00000a4200080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 45, 50, 53, 55, 77, 79, 84, 87, 90, 107, 156, 182, 206, 234, 250] 0x4000400000040000040000010000000000008000490a00000a4200080000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j13.mp hpred)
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
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j15.mp hpred)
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
    exact (j9.mp hpred)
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
