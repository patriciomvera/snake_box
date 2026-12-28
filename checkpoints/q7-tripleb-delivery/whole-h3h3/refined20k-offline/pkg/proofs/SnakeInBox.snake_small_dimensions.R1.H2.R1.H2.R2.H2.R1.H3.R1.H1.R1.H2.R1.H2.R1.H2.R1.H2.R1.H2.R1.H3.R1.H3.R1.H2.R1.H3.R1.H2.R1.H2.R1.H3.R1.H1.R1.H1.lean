import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x19631461883)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1021fc3b86f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1be3746d8cb)) (.fork (leaf 0xf21a432849) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x2023f44087d)) (.fork (leaf 0x1131a7) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x19e32c4784f)) (.fork (leaf 0xd619431823) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x640a813024043084)) (.fork (leaf 0x1aa2d44a893) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d239c638a7)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13d84a))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xc357f2fc)) (leaf 0x1622b454831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d234464889)) (.fork (leaf 0x1b21642b855) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x110a1f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023846f8a1)) (.fork (leaf 0xfa1b43584d) (leaf 0x11f637270))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xb2d5e2ba)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xd219c23827) (leaf 0x107607262))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xea1941a825)) (.fork (leaf 0x14227448821) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xf21dc33837) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xc214426849) (leaf 0xd2d9e33a)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 0 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1ae17c2b853) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15623445883) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xd618c2582b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ea3946a8c5)) (leaf 0x1762bc5582b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1a233c66851)) (.fork (leaf 0xda19422825) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x13a2544681d) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d239c72869)) (.fork (leaf 0xf21d439855) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xcad8e240)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ba3346284d)) (.fork (leaf 0xc217c2b81f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x5)) (.fork (leaf 0x11518f) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1da3a472865)) (.fork (leaf 0xde1ac3382f) (leaf 0x126e46274))) (.fork (.fork (leaf 0xb214424809) (leaf 0xbbd702de)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ba35462855)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x10d613424))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xbe15c27847)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x2023c4768b1)) (.fork (leaf 0x1021e42c839) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x12589a)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(forced h 1 0 (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 3 3 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1aa334628c3)) (.fork (leaf 0xee17c2c857) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x18628c41803) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf61b43582b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1da394568a5)) (leaf 0x1762bc568ab)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe619c31843) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1322240c809)) (.fork (leaf 0x114197) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1e61cc31853) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xc758723e)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1b633c658c3)) (.fork (leaf 0xc21742a84d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x2023fc78881)) (.fork (leaf 0x19e2bc4888f) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e639471863)) (.fork (leaf 0xfa1b42682d) (leaf 0x12363f272))) (.fork (.fork (leaf 0x10c147) (leaf 0xb6d66234)) (leaf 0x17e2bc5588f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b635c69853)) (.fork (leaf 0xde19c23827) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1622b41882d)) (.fork (leaf 0x15629451883) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fe3bc738cf)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13d673282))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xd65a5348)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ce33c638c3)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1298a2))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15a2744688b) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a233448851)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x103e00260))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xee15c1b817)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1d239464869)) (.fork (leaf 0xfa1d432855) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xced96242)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1be344678c7)) (.fork (leaf 0x1021842e859) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x5d03a)) (.fork (leaf 0x1a228448889) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xbfd782ee)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ee35c4b857)) (.fork (leaf 0xe21a433829) (leaf 0x110619268))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x102a03) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xdd5b324a)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 8 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 12 7 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1c632c61883)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12781e))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x14622c41803) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xde1b435863) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da3345688d)) (leaf 0x1d22c454889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1de37c6788f)) (.fork (leaf 0xe61ac33863) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x12620c09803)) (.fork (leaf 0x10f195) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee39c63867)) (.fork (leaf 0x1e61dc39863) (leaf 0x13065927a))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x11f80e)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b633c668cb)) (.fork (leaf 0x1b21642b819) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2023fc778bf)) (.fork (leaf 0x10e18d) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ce394718a3)) (.fork (leaf 0xe21b42682d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xb4d62234)) (leaf 0x1622bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e635469893)) (.fork (leaf 0x1ce1dc33863) (leaf 0x10960b414))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x620bc1682b)) (.fork (leaf 0x10e1a1) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1131ed)) (.fork (leaf 0xee1cc33837) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xd4da2246)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ae1dc2b847) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x13783e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ba36c668cb)) (leaf 0x15a2ac4682d)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e234467851)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x13a2540e815)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1d239c54869)) (.fork (leaf 0xea1cc2a835) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x121892)) (leaf 0x17e2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1da3344684d)) (.fork (leaf 0x1be17c2b81f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x4e01c)) (.fork (leaf 0x1a224447889) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1d239462865)) (.fork (leaf 0xde1ac2782f) (leaf 0x128649276))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xbdd742e6)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xd219c32849) (leaf 0x10e615428))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ea3cc71873)) (.fork (leaf 0xfa1ec3583b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xba15429815) (leaf 0xdc5b124a)) (leaf 0x37c3f8600bf16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 3 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 12 5 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ca334648c5)) (.fork (leaf 0xb215c23817) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15226444809) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c23746d89d)) (.fork (leaf 0xf61bc3582b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x17e2ec578ab)) (leaf 0x1762b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1a233c668c9)) (.fork (leaf 0x1ca1d432863) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xba1340e80d)) (.fork (leaf 0x1422644a889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x120810)) (leaf 0x16a2cc4a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ba3346584d)) (.fork (leaf 0xba1542681d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023e470881)) (.fork (leaf 0x10d18f) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1da39471865)) (.fork (leaf 0xe21bc3582f) (leaf 0x125643274))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb8d6a236)) (leaf 0x15e29c4782f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1e636c69893)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x10c611266))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x20230440841)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xae15429813) (leaf 0xd85a9248)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 2 4 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ce33c63847)) (.fork (leaf 0xc21642b855) (leaf 0xeadce252))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x2023e47b8e9)) (.fork (leaf 0x19a2344580d) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be36c6785f)) (.fork (leaf 0xfa1b435865) (leaf 0x1388c0))) (.fork (.fork (leaf 0xae12423843) (leaf 0xb0d5a2b2)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xde1a433847) (leaf 0x105e04262))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1422741081d)) (.fork (leaf 0x1c22844e899) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ea1d432835) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd0d9a244)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x19e32c6384f)) (.fork (leaf 0xce19431843) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x79072)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021c437851) (leaf 0x12c651278))) (.fork (.fork (leaf 0xa213425845) (leaf 0x11e80c)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b235c4c859)) (.fork (leaf 0x1d21a433849) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xde1ac33863)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e638c59873)) (.fork (leaf 0x1021f42e83d) (leaf 0x145683286))) (.fork (.fork (leaf 0xb215422815) (leaf 0xdf5b724c)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 111 [109, 103, 47] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 0 2 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 9 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 13 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1a631c61883)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x820c417829) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x20220438861) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1be36c698cb)) (.fork (leaf 0x1d21a432849) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622a453889) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be33c6384f)) (.fork (leaf 0xe619431843) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1e61d439863) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xc4581300)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1b21642b849) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19a2744680d) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e639c728e3)) (.fork (leaf 0xda1ac2682d) (leaf 0x139842))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x11a804)) (leaf 0x1622bc558a7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b635469853)) (.fork (leaf 0xee1bc33863) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xde19c17827)) (.fork (leaf 0x1c22844e821) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0xfe1dc39857) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x123896)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x19e324638c3)) (.fork (leaf 0x1ae1dc2b853) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15623c45883) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ee39c6b8c7)) (leaf 0x15a2ac5282d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1a233c64851)) (.fork (leaf 0x1ca19422825) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f23a473869)) (.fork (leaf 0xea1cc32855) (leaf 0x13666527e))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xcbd9031e)) (leaf 0x17e2f45d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1da3746684d)) (.fork (leaf 0xbe15c2781f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x7)) (.fork (leaf 0x14224447889) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13b846))) (.fork (.fork (leaf 0xd216424809) (leaf 0xbcd722e2)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ba3544a855)) (.fork (leaf 0xe21a433865) (leaf 0x10de14426))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xee19c2b847)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ee3d4798d3)) (.fork (leaf 0xfa1ec3986b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xdbdb024a)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 3 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ae17c2c857) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15224444809) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c23746d8d5)) (.fork (leaf 0xde1ac3184b) (leaf 0x13683c))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1622bc568ab)) (leaf 0x15e2b45582b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe61ac31823) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x19222424809)) (.fork (leaf 0x1422644b889) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xc7d8830e)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b633c6584b)) (.fork (leaf 0xc21742681d) (leaf 0xf15db256))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x2023fc60881)) (.fork (leaf 0x19e2bc4780f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1e639c718a3)) (.fork (leaf 0xe21bc35867) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb7d68236)) (leaf 0x17e2bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1e635c69893)) (.fork (leaf 0x1ce19c23827) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x1722d41c835)) (.fork (leaf 0x16629c51883) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1de39c678af)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xae15429843) (leaf 0x124898)) (leaf 0x17a2ec4e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x112a23)) (.fork (leaf 0x13a2344580d) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xe21b43584d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ea3cc728e3)) (leaf 0x1da2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x10e1d1)) (.fork (leaf 0x1ce1a433863) (leaf 0x131832))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e23b4728cd)) (.fork (leaf 0xea1942a835) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x122814)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1be3446788f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x73066)) (.fork (leaf 0x1a625449883) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x108a0f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc0d7a2f2)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21a433849) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xd219c32863)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1021f43d85d) (leaf 0x144e82286))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x12689c)) (leaf 0x2023045f8bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x14624c41803) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf61b435863) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x17a2d44e895)) (leaf 0x3a05c0b015229852028)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xd619c31823) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x18620c21803)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1e61ec39863) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xc658523e)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1b6334658c3)) (.fork (leaf 0xf21642a849) (leaf 0x12b826))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15e2444788b) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e6394718c3)) (.fork (leaf 0xfa1b43282d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x101147) (leaf 0xb5d64234)) (leaf 0x1de2fc588af)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ce19c31827) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1141a1) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e23bc738af)) (.fork (leaf 0xfe1dc33857) (leaf 0x141852))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xd5da4246)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x15a2444688b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1fa3746689d)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ba36c6a8d3)) (leaf 0x17a2c45688d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1a233464851)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e23a472869)) (.fork (leaf 0xf21d432855) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xcdd94242)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a233c658c7)) (.fork (leaf 0x1021842f851) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x5602c)) (.fork (leaf 0x1a224446889) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xde19c2782f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x11d88a)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ee35c69857)) (.fork (leaf 0x1d21a433865) (leaf 0x1348b8))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xb215c2a853)) (.fork (leaf 0x1ca2b452825) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ea3cc69873)) (.fork (leaf 0xfe1ec3583b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xea15429845) (leaf 0xdcdb224a)) (leaf 0x1101bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 12 6 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ca33462845)) (.fork (leaf 0x1ae1642b817) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1922a444809) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf61ac3184b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e2344678cd)) (.fork (leaf 0x1ca1b434865) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xda1341680d)) (.fork (leaf 0x1ba2f45089d) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1d239c728c9)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xc9d8c240)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19a32c4684d)) (.fork (leaf 0xfa1742a81d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023c470881)) (.fork (leaf 0x11218f) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xfe1bc35867) (leaf 0x125e44274))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb9d6c236)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x398370680ce18823026) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xda19426845)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x114a27)) (.fork (leaf 0x1021e43a859) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd95ab248)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 7 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 2 6 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b232463889)) (.fork (leaf 0xf21642b855) (leaf 0x12a824))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x19a2744888d) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x116a2b)) (.fork (leaf 0xda1ac3282d) (leaf 0x11e635270))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xb1d5c2b6)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ce1bc34867) (leaf 0x106605262))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xda19416825)) (.fork (leaf 0x1822844e891) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1da394668ad)) (.fork (leaf 0xf21dc39837) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd1d9c244)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1de33c6588f)) (.fork (leaf 0xe61ac32863) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x610a212422843084)) (.fork (leaf 0x16a2644a893) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1021c434831) (leaf 0x12d653278))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xc2d7e23c)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1b23544c859)) (.fork (leaf 0xe21a432849) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023c440871)) (.fork (leaf 0x1101a7) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1021fc3d86f) (leaf 0x145e84286))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xdfdb824c)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 0 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 9 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 13 5 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c631461883)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ba36c698cb)) (.fork (leaf 0xf21a432829) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2023fc4087f)) (.fork (leaf 0x15229c52889) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1be33c6388f)) (.fork (leaf 0x1c61ac32863) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16a2744c895) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239c63867)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xc3d802fe)) (leaf 0x1822c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d236464889)) (.fork (leaf 0xc21642b819) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023f46e8bd)) (.fork (leaf 0x15a2744680d) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x2023846e8d1)) (.fork (leaf 0xfa1b43582d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xb355f2bc)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b635469893)) (.fork (leaf 0x1ce1a433827) (leaf 0x1328b4))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822844e821) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0xf21dc2b837) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe214426849) (leaf 0x123816)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 0 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x10f1c5)) (.fork (leaf 0xee15c29847) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x19623445883) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf61ac2582b) (leaf 0x118629450))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1de39c678c7)) (leaf 0x1622b4558a5)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e2344678c9)) (.fork (leaf 0x1ca1d432825) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xde13c1780f)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1e23a473869)) (.fork (leaf 0xfa1d439855) (leaf 0x13f84e))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xcb58f240)) (leaf 0x1f22e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x19a3144684d)) (.fork (leaf 0xfe17c2b84f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x85)) (.fork (leaf 0x12223c46889) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1de1bc35867) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xd214424809) (leaf 0xbc5712e0)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ea3746a855)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10de14266))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xde19c27847)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xdb5af24a)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 3 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ca334628c3)) (.fork (leaf 0xbe1642b817) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x13224444809) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf61bc35863) (leaf 0x115623444))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1de39c578a7)) (leaf 0x15e2b45588b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe61ac31843) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x15222414809)) (.fork (leaf 0x117197) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xc758730c)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b633c6588b)) (.fork (leaf 0xc21742a81d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023fc70881)) (.fork (leaf 0x19e2bc4788b) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e639c718c3)) (.fork (leaf 0x1da1b42682d) (leaf 0x13a844))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x11b806)) (leaf 0x15e2ac4782f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ce1bc33827) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1622bc1882f)) (.fork (leaf 0x15629c51883) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe3bc738af)) (.fork (leaf 0xee19c2b837) (leaf 0x13de74282))) (.fork (.fork (leaf 0x102151) (leaf 0x124818)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x19e31c61847)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x19a2744688b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xe21b435865) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1d239c728e3)) (leaf 0x1da2f45682d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x4207c0e81b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d239454869)) (.fork (leaf 0xfa1d42a835) (leaf 0x13866927e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xcf597242)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1a233c6388f)) (.fork (leaf 0x10218428821) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x72064)) (.fork (leaf 0x1a22c448889) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x10616f) (leaf 0x13c848))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xc05792f0)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d21c434867) (leaf 0x110619430))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x20238440861)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1021f43d875) (leaf 0x1438d6))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x12681c)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 8 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 13 0 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c634c61883)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12789e))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23d4798e5)) (.fork (leaf 0x18622c41803) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf61bc3686b) (leaf 0x114621440))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1de33c5788f)) (leaf 0x1d22e454889)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1de37c6784f)) (.fork (leaf 0xd619c31843) (leaf 0x12f82e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x14620c11803)) (.fork (leaf 0x1ae2644b893) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1e61dc39853) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x11f88e)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x19e3346588b)) (.fork (leaf 0xc21642a849) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x10f18d) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ce39471863)) (.fork (leaf 0xfa1b43284d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xb5563234)) (leaf 0x17e2c45788f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b635c698c3)) (.fork (leaf 0xce18c23827) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xda1ac1682b)) (.fork (leaf 0x1101a1) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e23bc738cf)) (.fork (leaf 0xee1cc2b837) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe214426811) (leaf 0xd55a3246)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ce33c648c7)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x13a2444688b) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c23746689d)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1378be))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1be36c678cb)) (leaf 0x1da2b45582d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1a233c48851)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xea1541a815)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ea1d439835) (leaf 0x13766727e))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xcd593242)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe17c2781f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x4f01e)) (.fork (leaf 0x14224446889) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d239452865)) (.fork (leaf 0x1de1bc3582f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11d80a)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ae34c63857)) (.fork (leaf 0xd219c32829) (leaf 0x134838))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ea3cc698b3)) (.fork (leaf 0xfe1ec3986b) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xdc5b1360)) (leaf 0x37c3005f8ba16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 12 5 (by decide))⟩,(low h 95 [96, 93, 91, 87, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ae1642b847) (leaf 0x128820))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ea3cc72875)) (.fork (leaf 0x19226444809) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xde1ac2582b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x17a2ec5a8b3)) (leaf 0x1762b45582b)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1c2344678cd)) (.fork (leaf 0x1ca19431825) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x13a2340e80d)) (.fork (leaf 0x1722844c889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x120890)) (leaf 0x1ea2d452835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1da3346584d)) (.fork (leaf 0x1ba1742a84d) (leaf 0x12c828))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023e460881)) (.fork (leaf 0x11018f) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ca38c52865)) (.fork (leaf 0xe21bc3382f) (leaf 0x125643484))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb956b236)) (leaf 0x1de2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xba15426845)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1de33c5786f)) (.fork (leaf 0x106a0b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xd8daa248)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 2 5 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1a232463889)) (.fork (leaf 0xb215c2a849) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x2023e47b8b9)) (.fork (leaf 0x15a2744888d) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xda1ac3284d) (leaf 0x11de34270))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb155b2b4)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ae354698c3)) (.fork (leaf 0xde1a433827) (leaf 0x105e04406))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x7a0d416825)) (.fork (leaf 0x1422744c821) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xf21dc39857) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe214427849) (leaf 0xd159b244)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1be33c6588f)) (.fork (leaf 0xce19431823) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x2102202402803004)) (.fork (leaf 0x13a2644a893) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1021c437831) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x11e88c)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1b235464859)) (.fork (leaf 0x1d21a433829) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xf61cc35863)) (.fork (leaf 0x10d1a7) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e634c59873)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x145683504))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xdf5b736c)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 0 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 9 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 13 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a632c61883)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x12622c41803) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1d21a432829) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1ba3344e88d)) (leaf 0x1d22a453889)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x19e31c4784f)) (.fork (leaf 0xe619431823) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x11620c05803)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xc4d82302)) (leaf 0x1e22c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x19e334658c3)) (.fork (leaf 0xf21642b819) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ce394718c3)) (.fork (leaf 0x1da1b43584d) (leaf 0x1398c2))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xb4561234)) (leaf 0x17e2c4578a7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0x10960b264))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xee19c1b827)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x10f1ed)) (.fork (leaf 0xee1cc33857) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc214426811) (leaf 0xd45a1246)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ae1dc2f857) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1f23dc798e7)) (.fork (leaf 0x19623c45883) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1fa3746d89d)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1a233c668cb)) (leaf 0x1da2b45588d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c234467851)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xba1540e815)) (.fork (leaf 0x1ba2744681d) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d239c64869)) (.fork (leaf 0xea1cc32835) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x121812)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ba3344684d)) (.fork (leaf 0xfe17c2b81f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x87)) (.fork (leaf 0x16224447889) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3a472865)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xbd5732e4)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1aa3144a855)) (.fork (leaf 0xf21a433865) (leaf 0x10e615266))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1ee3d479873)) (.fork (leaf 0xfa1ec3983b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xdbdb035e)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 3 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ca31461845)) (.fork (leaf 0xee1642b847) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19224444809) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf61bc3584b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x17a2ec568ab)) (leaf 0x1762b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xd219431825) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722644b889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xc8589310)) (leaf 0x1722d459835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1a23346584d)) (.fork (leaf 0xfa1742a84d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x2023e478881)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ce38c51863)) (.fork (leaf 0xe21bc3584f) (leaf 0x124e42274))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb8569236)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e636c698c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1338b6))) (.fork (.fork (leaf 0x10813d) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1c62ac51883) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xd7da8248)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 6 7 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1181f7)) (.fork (leaf 0x19a2b44688b) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xe21b43582d) (leaf 0x138840))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ee3cc738e3)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1101d1)) (.fork (leaf 0xee1bc34867) (leaf 0x105603262))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1822844e899) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ea1d432855) (leaf 0x140850))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x122894)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x19e32c6388f)) (.fork (leaf 0xd619c32863) (leaf 0x12e82c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x7506a)) (.fork (leaf 0x16625c49883) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1021c437869) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc157b2f4)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b235c64859)) (.fork (leaf 0xf21a433829) (leaf 0x11161b268))) (.fork (.fork (leaf 0x10ca17) (leaf 0xda1ac32863)) (.fork (leaf 0x1ce2bc53827) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e638c69873)) (.fork (leaf 0x1021f43d83d) (leaf 0x144e82502))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xdedb624c)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 13 3 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ca324628c3)) (.fork (leaf 0xbe1642b847) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f23d4798b5)) (.fork (leaf 0x18624c41803) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf61b43584b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ba3544e895)) (leaf 0x15e2b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1c61ac33863) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x12222408809)) (.fork (leaf 0x111197) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1e61ec39853) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xc6d8623e)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b63346588b)) (.fork (leaf 0x1b21642a849) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x2023fc7e881)) (.fork (leaf 0x19e2444788b) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e6394718a3)) (.fork (leaf 0xda1942682d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x107147) (leaf 0xb6565234)) (leaf 0x15e2ac5388f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b635c69893)) (.fork (leaf 0x1ce1dc37867) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x14e29451883) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e23bc678af)) (.fork (leaf 0xfe1dc33837) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xd5da4346)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ae33c638c3)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x129822))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x19a2444688b) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1be36c6b8d3)) (leaf 0x17a2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1e234466891)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xbe15c0f817)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f23a472869)) (.fork (leaf 0xf21d42a835) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xce595242)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1a233c6588f)) (.fork (leaf 0x1021842f821) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x5702e)) (.fork (leaf 0x16228448889) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfe1bc2782f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd613425843) (leaf 0xbf57723a)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1be35c63857)) (.fork (leaf 0xe21a433849) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xea1cc2a853)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ea3cc59873)) (.fork (leaf 0xf61cc3583b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xdcdb2362)) (leaf 0x1141bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 12 6 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ca35462845)) (.fork (leaf 0xee17c2b853) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x11e23445883) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf61ac3182b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1da394668c5)) (leaf 0x1762bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1a233c66891)) (.fork (leaf 0xd219422825) (leaf 0x130830))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ba2744a88d) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1d239c728a9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xca58d240)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1da344668c5)) (.fork (leaf 0x1ba1742a81d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023c460881)) (.fork (leaf 0x11318f) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1da3a4728c5)) (.fork (leaf 0xde1ac3384f) (leaf 0x126645274))) (.fork (.fork (leaf 0xd212422809) (leaf 0xba56d236)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ba35462895)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10d613266))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xea1942a845)) (.fork (leaf 0x16a2b4528a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x2023c4768e9)) (.fork (leaf 0x1021e434839) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd9dac248)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 43 [41, 47, 59] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 2 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b234464889)) (.fork (leaf 0xb215c2a819) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x10ea1b)) (.fork (leaf 0x19a2b44888d) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x2023846f8dd)) (.fork (leaf 0x1da1b435865) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb255d2b8)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ce1dc34867) (leaf 0x106e06262))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x15a29416825)) (.fork (leaf 0x1c22844e891) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1da3945686d)) (.fork (leaf 0xf21dc33857) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd259d338)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1de33c6584f)) (.fork (leaf 0xd619431843) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x2402803004003004)) (.fork (leaf 0x16a2744a893) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12de54278))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xc357f23c)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1d21c434865) (leaf 0x13583a))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2023e440879)) (.fork (leaf 0x1111a7) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1021fc3d85f) (leaf 0x145e84506))) (.fork (.fork (leaf 0xba15422815) (leaf 0xdfdb836e)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 0 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(prev h 13 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28744ff433582be098a199c43f0876074a197c43d0b8610ba196c70f06190cae0f88a6e864f00244e88a2b14990c965028a78864329a404b82b701e10c7e4a9895503a10c665178a78862f1abc5344315925e24d45424313923a245454243118d6629a2187c36f039d0c3637a89550db10c2e537876916261d8a184c11b023a074a183cad50f390c162e585928607164c180c3e307c2073a17fc263158e097a04cca6908b2026407642fd87be0f740e74275917209d217dc3b1076e074a17ccef51e0909361268d5085cf09346a742e1849a353216fc24d1a950b6e1268d4883ff07fc63342d983fe3192169c1ff18c50b460ff8c60859707fc62f416f82de3162164c16f18ad0b1e0b78c54858b05bc62942c182de314210bc21718750af610b8c388577085c61b42b9842e30d215ac21718650ace0058c2a846b08d45ee42b1846a2f6a157c23517b10a7e11a8bd6843308645de421f843e2eb2149c21f175508b61168b9e842b08b45ce4201971e080410a8b80852308045be428f94ca0d2a0b8ca6502e10a2e40f8a72850f2424595890c850b24a449c890c850724a4499890c850329d45178837131509fe53580ad04f711940864277919a09d6499890684e71bcc3b3427194e620644ce897284a7076434088c30cf109460888a6a849f359441c8d66849b35140008d46847f07b4537423d94d6043401b8112847702340424237872a01241ce423194da1cfc582873c843b0f5421d83390865086e5da809b176d085e61781df186105be6268c4f02db05b437b816f14e905b60b68a6e840731a463581ad835a29b438a8a6e83ff316c0f28c5c83fb307460d8bf315722fd2005c00b18163062005c237047608d45ef823317a208c45e0821f176608740ff8203042e086c0fe800b1e063c045a1400b80162d420fec1fd16bd086e10d8b68842f085c5bb420384062e1a0ffc1ff172d087610e8ba484772f845f84237846a08cc10c8c05180e2fcc5fa8be117da2f745e78bbd176a2aa45db420184022dac0eb8b6c840308045b7423597a6078c5ea4233843208c45df4219846608d410c821504022e445c98b8b16fe2e045bd8b6f02fa2db211ac22d174108ce10f8bae846308c4116821d174508c610f8bb0845b2e640018b9a843f2e9c0ec8ba8843b07fc10c8b9483ff080c0ff8b848407085c1018b74842f086c10b8b668437086c10e8f011dfe2d0210ec00b169d086e0fe8b5c843307fc10a8b8283ff080c0ff8b728407085c1018b64842f085c10c8eff1dfa2cfa10cc00b1699085e0fe8b5a842b07fc1008b7083ff080c0ff8b628407080c10a8efd1df62cf210ac00b1695080e0fe8b58840307fc5b0820104063be477b8b388407002c5a3420183fa2d520ffc1ff04023bec77c8b3a8403002c5a441ff96ae07f65328b52801729845a2400980122c0c00541fb80122c0400541f980122bfc00541eb80122bf400541e780122bcc005400780122b640054005800a2a5400341e5800a2a4c00341e3800a2a440034003800a2a3c003400180022a3400141df80022a2c00141d980022a2400141d780022a1c00141d594ce298c54041d394ca298453f41d194c6299c53e41cf94c2299453d41cd8016297400441cb8016296c00441c98016296400441c78016295c00441c58016295400441c38016294c00441c18016294400441bf8016293c00441bd9492002a0ddca47001506e6521800a836f28ec00541a99472002a0d2c9df0015068e4a0800a834324fc005419f907e001a0cec83d000d066e40380028333200400141978ffe000a0cac7fb0015064e3fc800a83231fdc005418f8e06001a0c6c6d50005062e34c800683131a5c00341878cea000a0c2c66f000d060e313800283031894001417f8c46000a0bec61f000505ee003861d000905e6003861b000905de0038619000905ce00386150009058600386130009056600186110001055e001860f00010556001860b0001054e00186090001054600186070001053e0048605001505363008008829715ec00441498af200220a3c46d0011050e1b28004827f0d8c002413d86c2001209dc35f000904e61ae8004826f0d6c002413386b20012098c3570009049e1aa8004824b0d4c002411986320002083c31700010416189800081ff0c3c00040fd8616000207cc2ff001103d617e800881d30bec00440e385f2002206ec1870009035e0c2800481ab060c00240c383020012060c17f000902fe0be8004817b05ec00240bb82f2001205cc177000902de09f8000816b04f400040b382760002058c1390001020e09b80008103030c002407f8182001203ec0bf000901ee05e800480f302ec002407581720012039c0b7000901c605a800480df02cc002406d81620012035c083000101a603f800080cf01ec000406580ea0012031c073000901360388004809301bc002404780da0012021c06b000901060348004807b019c002403780ca001201ac063000900ce01b8000806300d4000402f80660002016c02f000100ae0168000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2bc533868c88eb077c0a041e783ce11d2304c1e50e19181e0ec808481d703ac53440ed81da29a2077c0ef14d103ce0798a688c0b075c01c41f383e629ba1b3c00506cd180e26c8a7489c3138453a44df89be29d226ec4dd14e915fe0f5857e83df07bc5374077800601da296c52d14ed149e2938a768a5714ac53b45298a5229da300c1df0db114be2978a768bff25cc53945fd92ea29ca2fcc73d14d917de39b8a6c8beb1cfc53645f38e7229b22f8c97714e5179e0fd8a448bc7281453c4009801229322f0c9fd14f1177e3dc8a708bbb281c53c45db940629e22eac9ff14f1043e0878a6a821b043453545958b2a29e2153c2a714e10aa61548a708b7f076433c44f58f6a29c2277c7b114e10aee0048602855f13bc27a8a82845b0aec1578c2503fa309c6058c0f17f22f8411642af855e16fc2ea82af17c208b45fd8be3053e14cc10d8293042a152c1488b7915362dea2eac2af17ea2fe45f0822c8b7f2fcc5fc8be1045916ee17282ac88f7381423d8e068b7329c43d98b190f6d16de53887cd092d16d621e84390416083c54145b1923e0a1a2d7ca6f034e059411f45ad920e2ca448645ab993e1dcc65045a7801217b43014113822629aa2d2c1d71096194c314427394de1dac139454b8a962e3229dc53b1d91168e29d8ec6855f0abc60a421b84362ee2299c533178d168605682ef04b10ee66db83b91b71167670288f51c0d16661748469021d165e49284811212213c0e84137872a04dc1cb457d800a074a2bdcd2b05d234a22bcccf919ae337a2bbcdb7114236e22baca6901da2acc07545738f8a1eca2b1c9d70ac629d22b8c39d15320e622b5c0b1010608fa2adc06114d5155e53b848d0aa7158429245519262241a22fc45f06b60a1a0fac1f514dd153e50a8a0f150914962968ae70a491536189890c89b702b41acc5d304b10bd6133826085d30ba453582f50fce29ba174c2e914e10ace10c84a684a3136c53a423383ae18a210cc35914d9085e46188bf03a1045e5358251155e045a0ffc43d08722a0a0b7c90b165a241a005c54d0a9e07fc0b7821f1896085c0058be104322fa415981fd17f9002e15981fd0466300460b800b1859153e1018c748a9b321c63b42bd840631ca10fc2bd0a9a0abc60b821f0466300a2a6cc29055e302c60942af843e2ffc5f0822d84022f9210fc20104322faa100c2af0a9a153c10f822d0a9608022a7c21b177515362998bc88a9729ac5c480611715152669b80071a7115166b980051ae9150e6c088551b0514fe5358e3508d238ca29eca6d14e63a644df8e9a8a7729cc76284d31d850ac677281fb1dcd08d677680091ddd08ce10c8bef046a14cc1198bcc84330ac429d821b043114ee2998bca840729b4634820314e21c6c635424f9ace093c53a83491ac914e61358095048d14de1ad81d110a2241a299cbc3015e2f12298cc1b183a1b0435d81d48a3f36c46e28dc71b6e36e46d58aeb1b4507c6047808483db0f54191840a817729bc0f680bb03e1146e0ea81e303a5143e53c88c10995141e31d87408a0b1a0c3ce450382da02bc12c450194e625cc590897489ff0f3c1e281d289d7174c27584fd896613b605281d289d7058c25a44e984be096405e817089cf134c53944e58b3229e2271c42b026210c226ac73b14d906b60d6871b14e1134e50d85ab14f1133e133826904da074c1e084bf1505132e50b8945140d13263e88a6c898b14d42a08a8289870c240e9804501ed13060b48258897f14d41e1839c897b09a40a2824a80c319540308a6e8977033406781ce8973125424981ce854b0a941568ad70f7912de4b78a72896b09a413044b384b2097c05e84b184d6074a257c2b7059e1eca256c6bd0d7e2a12255c99f133626644ce81d50d6e1ae454244a99cf6268473e44a7848a2a9412444a58ebe29ba251ca770a5a2ba429344a1926224dc542449f8b96167a24ec8d9120d126e3c187871509126605d81d286b723641ad449794e21c5c3c987b2892328bc1a58a74890f17bc53887cd0e221f9c3da4485909a0742240c8d70901120e76585d91d991206426890888ff2364484447d8f9a1eca23dc8f911ee075223ccac303e511de6528cb888e733ac1378cec822b045453544718abe110a237ca77091211b62b0844287a724941e9445d931e2c8c4c944538e2e111e37086d88887149453b44279d5a07ac757442594d60b9408b44239092243a20fce050882381a20cc11714d5105e1eb8596881f0f5c2cc411194d62ab408843fd9bb637ba1fbce3f03ce39021e8cecf07a10fc6577859a869f15d41a743ed863e29d21f3c7b714e10f4e424890a86ef0ddc76c43d186ee3b5a1dfc99b13322a121dec70f0dea0ce21ddca2b144e2a121d4c99114e90e9e53a898d166e26421d2c5a90b310e8e3c486d8874316a42cc438f8e221f8c3b68766871729bc2b4832a870b1db43b88a8486fb29b43a587510e750dde76981f91da90dd63ca879303a10db646a836c86bb21241ae436d91a607420fbc1f714dd0d9641c8a7486c729b439c8b150e6d0d865148a2d15090d7e53487cd06a50a8e1518a7086bb233449989108337066c0e8435b91ae07421acc6ed14e50d5e1558a7086ab165c53c435394d22494355434d86da0da40e7434b94de05ac2b0823e861f0dc4187433983be1e3c36f86d8866f) (ReplayFast.packedGroup 6 0x2c5c30846338c6608ca39cc26902be1bda39bc23706651cd638f871d03a11cce5398a85077e26dc2ff4731901e2094312445d88ba29d2397c7190e2e0742396ca6f06161dc43b683ba8e5718dc119472984d6029412e472583ca0cca38dc2370e2b26fc53644478e2e111a386c94712920742385c8130c491c264a386ee8417172c2ec85e0840b081410583328e0f05040e74705933a267c0ea4703835629b40d6847c8e03123c2448a731432175237fc8130c8d1bf617482e30c211be655584088def0984558826288f329bc23c832a89a716a426985d48ddf205432346ed86460c6a374c34506351b962d4808f08050e961d28a788dbb059423a46d990c2219425b44d389a629ca36bc94514e51b5601f81af0c091b4e4a6894f03a11b464a686cf905e1892366c41f1c1d1b2e53887110f8a177a364ca710e3e13ba363c09301e11b1672d8e6c85bf393c71582de8d87382470c46bf85b637ea35ecde31bf51ae66f18df48d6f36f46e94693849e369a336cd931b4d15266c98dac8a8715242a1466b99e23412334ccf11a150b2e1658cda8ccf331c66d4665998e3382160c2c11971198663e8c968407080c648465f98fa324232ec2db0cda37da16dc2db0cd6379216dc2c50cd23752162c2930cce36fa149c24f0cca36a2127c24f05260b1416d8d5a849f093c6ca42938cb60a4c3308d1c8cb7196432f8d068cb3195c32e8cf28caf0b2c32d8cdc85970b2c32c8cc885970b0432b8cba85830ad41658ca6856b080c1608c928477076400982fd0475080e15a820318fd15ce0d58a71036215cc5364039801e00340eb805b069a00e2042c1d9019a0234042453d879e229445583c50a350e8e38e894903be1bd437183a288a7077c4a7879308a514ee3f9869285f3277438042f794821bf216cca3f116905d617b81748403080416c421b8402303c10d853d18450ad610082b505f23042213c4270a7519c621386708a97152c33846b39cf23a22358ce771d111abe73c8e868d5b39dc74346ab9caa399a352ce551cc91a8e71182e68d3b380c70a469b9c02385234cce031c251a5e7008e128d2b376c6f846919bba37ba347cdb31b911a366da8dc88d1336d46e5468785a6367a2a2c5451b3d0936688824c8cfb344c12646639a26198a33ccce719f519de6748cfc8ceb3304669400b801632ca16ccc0f0569080616c820117cd0b665f18bfa846b3b7411a42c99db608d215ecedd1dc10a4676d8ee0843f087c64d400b843e002c64e422d8522320210fc675057a0b64164822d043e312233ac291190919ce1488c82846b3b7c11a43779da20dda29dcec10a7519c675f853a8b473af42d1466f9d76168a213ce97084d152e74a84268a7f3a442a545339d1e14ca173ce3105cd0b8671782e087ef38b41fb853f1c710fde1fb8e448cdb3784335cdd10cd336ec333cda50ccb093c6c842d39ac20b4a2a2cd6305a50b466af82d0858f357416345439ab20b12127c2db0a8615146ab824f1ad115162a28d768a87150c6c2424d9a4a0932331cd2704990ae669182b88af7348415c429f9a3e0a7a2a4cd1b05250b6e33082db0a9234642bd8d2c8a93152469d46619a06197e677865d99b2196e6628659996e195e65182cb991e0b061018c7a856b308410d42038a7a080c16582c11882307c15a4203840631b229ecc0d05f32f8c5fb421596f60852158cb79042908d617c823505623baa11ac2351de50be617c853d05623ba229ec2351de1109e2138eab0a7a3a82213c4271d69152e2a58ea90a7a3a7a2a5c4271d6514ce2998ea70a7a3a72299c4271d610b9e173853f1c790b9e1fb8e4885c30b8429f8e3a85c30fdc72342df85be14fc71b42df87ee390a169c2d305be093c6b842df8a8a35fa169c5431b190b4616882d3049e35ba169c5451af90b462a18d8a858f0b1c168824f1ad90b462a28d7a858f150c6c442c5858a0b1c1278d6a858f15146bc42c58a86361a126c24d058a15ec69a42c58a92350a15cc2e7057215ec69942b98a92350214fc2e1053e15ec698429f8a9234fa149c2df052615ec69742938a9234f2148c29105a608b462282c68523080c638421b84360b4416282b91885086e1018c6e842b0a7c299821b05260854148854a8c87190c0258a68891f123c53a894b14e5195675185631d4919464a786e30f1e1802325ce2708b638a2234c46914d5133e13584ce860729e42e583028c93076405380848283077c0d381650281191e000885110622032322c1d901160212283ca6d0ede141a31fc1d9018e029c042463d8f6229c2223c1df088d132e0ec80ab010912d62658a78895b057c25a44ab9332266c25684aa86e70dcc13b43e594f20f9418242ab94e20adc155463994f228644a689fe861b077c186432d83be0cb2292c52514ed07c606881d901520f640f842538f16094a31ac435155e10ba315ca690d5a2c3c1884111822204521dec95507790e3e1c78a6e818b078c062459b8b3629e22c9c59314f1135e26b8a748c531d9453746278e8229b2312c0011019188e0f589e28c4325c4539461f931a29d230ec99514e9186e4c78a748c3307e451e4617931629d22fdc99314e907ee0fd85fa81e303c453446158d5629a2309c6ad14d118463db8a708c1f1ecc5384327926e0c9a0b8c16d02e118360b68a670df10c6e000831a8c17))) (q (ReplayFast.packedGroup 6 0x29c42f285eb0b0616342c38a6d07ea1d3407182f50e751d3621c843d09890bd617482dd14d5038e3c682f504ce038c12345f78fa21f34075804514d10fd604185f707ea29b22fbc245048603d429a81fe889b2754140444b94e227ec1ad87190c1d0fd6538878d0f8a16e40ad8a6e862f057419942dd815a09620adc08302810106020850b0a220fd41fc85ef14e217942f585830b1a161c536880b02b629c4536809b012e0d7a0adc53514e626fc04b8a6902b6112c2f78a71013629b44058a73012e29a44fc89f513de0b740b6816502d229bc53a871109ea1f943f183170be217ec30d874d032e22c42a242dd812e29a42f285eb0b1a161c23a822904c2121c53782dd03fd112e1f385b905d229bc0b28a6f14da11d40fa823f043200f40e9813d089a112c4048a830c8608342fb48b18c620dd218bca690ea20c5c2f384aa915b014c454c2ef047d01062f78a71008222a44058a6c9153026c04b8a6906a61904536435f94d219041af44c9945e1322453c945145e2822264c85f14e90e4e01e81f4808317bc2c1858d0b0e132445485230a2e21541fa83f90bde160c2c68587115a17bc5388041008e010c01a8a6d0f9a21dc4fd88a7120d01062f78a710726019402080631162202c53648b190ee27ec48388a714d922b60ad83329153025c53448a788f211a45358487114302b4087487787ce16e4174832a89930fd41fc839d046e04f40e9815b012e29a20adca7102b61e340a2814104d20574537824908ea1c8443b84c882b729c453687cd0c1e16e40d6815b14dd132626484f482b705140ad8474913b227411e84e303a50db6517836d1411227e6d18dc11b8615dc6c7866c913b29ac08d80a302250c161828a789137119437cc0ad085507b61ea83230df207b244cc849124a242a44ac2430186091a449c3290739224608f8121150522061ea83450dd921f65368a730dd626fc2f9487b8bde175243bc2e904c120261c98ae707351e5e2008aed08051a8e1eb85a9080519ce08880ef08b611a448840f981f2038c195465583ca0752158c2b10f2d192e32586a285bf202432582de8a670ac429943f78c960fda2a1c6550ce5093e3d98542842b19543d98215049e36b2163c7b3058d196632a82150cb2342a168c7b305a11a1e3d98686845b1954116421f8caa087a16dc2150f66195416d8df4852719543d9821505251a4e10a86550f661a4a165c655042a0b2a32bc655042a195a32ec2150f66195432e42c5842a19543d982c51ba5080e10a86550405196e32a82150cb521a610a86550cb23412160c655042a0b0215ac655042a0ad20fec655042a07f233ac00b0ce91afe32a87b3042a1afa2a5c2b10a95109e15884268ce30ac4338453f856214fa355c8090d551a9640486a485c3192c17042e78c963894173486790123942432c8091ca5218649685e690bf05a423a42ab94e20b9415547a1868a10aa3cfca7502d60982331c1b3036a073a297c52b159e14ba31dc47319ed141e47f85dc89ab29b4283863b0ede13521b2c7a10f3e07521a4c34906c9059e2b08167047d1516536862709ab2c4426a41ef83de2b340fb453d9b6e14f46dc4413807e03b215cc7b30c9620241588cd708e6199c67a86691a1e0ae433182d10a8a366c3478daf07fa371434b8dd90d4637ac3528dfd0d5a383c2a58e1f06ee0b844038e5307a239843378e731d0614fa208c4110826096210dcddf083e086a42ec705128a117242dc2190dd6092a42bc9450e0a17f2422c6d3100a0742154ca7103560b8c15448439d063a142548e6b1cdd21065368631107f1f6c2f9483d94e20b9406582a69077085432a82b508ee0b042d58c8c905b149c57c8528876b0e5c1d9c3b3076a2a0a412c9331225207e427881d92362422077ca6901de2a940794783993e1e0c536481786ee19bc1e888069023268427d8a74901b15a453b480b8f9a025c534480594e6285c40a84b68017195463b88050015202653b8e4b091e393232acc3d043230fa158c65514ed085653682150c860ac2403cee304692016116821e900726cc4d881d490030d0421d86348fff30740918c1a80a300ec02886048ffb20dc4cb436394e206ac17582a2813f29b44de86eb06c5021e04f80868ff7135c26f834101ba074a3fcc08d0c7d1fde3b581d48feb327c1088ca08fe716ac646865e8437379c100cdf91c1507f610081fd04351fc66cb8daa8fdb327c3c08ca08fd339ec4d98e7c8fcf03c402180ec889338142248e068fbb29d41288ae309bd1f6672e8e6e8faf29ac056810c8fab0a4416447cb907210d23e4c11509c60c223dfc0a10189175e51785d714e91eee675879f19d91b6e36d86008f7318040e847b79bd61ed66fe8e0e810f021c30347b39aa60cc46aa47b185ca0a8a3d2ce610f3739cc741444f889e074a3cbc54b0a7e0ddc337829107a20b223bfc2e514d51c3e387871303a11df66658cde8eeb29dc2b087748ef719fc2df462f8c5e08ca3bbca790b5216523b4c76914ed1dd653b81ab08851da60d5856908851cfe3e6873e8ecf16843b1876582da185a3b1c5d302d616823b0c8a9114e2a123afc7c50e5e1ef23a8c919124e0efa3a7c5630ad222323a5c8170c8d1d2612e8ac304bd1d160e8873504651d063e2873f8e221ef2395c7950e5e1cac1ba473d94f2172c1d2473b89de) (q (ReplayFast.packedGroup 6 0xbd41bcc09705150bd62408909109e0dd20ccc32903a5059e50b88f881f3116c04b840680c3038c02081df0bde29c42c1858d0b0e163c0b385710f2a27bc4fd8a730332086417a895f11920dd429b80f900c10bd65368a7114d20de425b87cb05e906662c6858314d2163c2c385ef008215c44fd81990b1e161c2c685ef14e2010453480e302ce15c44fd814114de29cc419885f02d21c8453687cd09ea0b74535483394e2077c3938a748f971c6431885f28e4f1d2c46483748dff2b6c203457194d215c45388a6d0f9a16e40a08a6e8ae329c453483790c220ba40418259015a29aa2b5ca750ac2135a267ca750ac2137a264c4f9134229d20b3ca7114d227e426486ff01060de42dc861114e629bc174894514ea15840b384df03ea13e406a803d03a5132653489f914e61bfc4a2885f14e90e4e0868ab3021d0a2e22d891b080d038e07189f90bde0a2c539894514da0db653a808314e21cec17484db14d502c65378083016229c453a856109be135c06a813303a629b439d82e9072615aa145c0e30bde161c14580b514da27e45358a7105ba1cea145c0e30b1a217c53a894514e5094605785be82b72144312882f106618d2071c0410b06163c14580e314d2056c198825082b7038c534828b008217bc53885830b1a161c2c7815b14da29c45348379010604d44f7873b0c1e0ba45398a17043217fc39388f5080e08a4130415b94da1f34535815b016a06b416e84f482b729c43e68a6b08ea217c0ad8a7508ea05b4538861b107218d441a83750b72050453742f594d2077c1ad8331033109460ef835b03330a1c2d8845b0815056e4fa815a828b10c4570842e81c7244c07188fd03be0a2c1ad80410bde29c42f285eb0b0616342c3858f028a29b404188fd03be0a2c1ad80410bde29c42c185870b1e23dc5398135102a0dd40e8873b05d2096405785bf11be0a1a0a2ca6d028a129c0cc815d08ea217c0b68a7504aa10c4264836d0c361f2c1ba415d816a148c0ae845b050d06660ef835b028e246c143414788162a9c20240e391fa077c145835b008217bc53885e50bd6160c2c685870b1e11a42d68907121a215422d891311ee29b4071819914da0514253826d04ce094402282371012051c262425184ce09b40e984bf150611845354199810629b40ef82190ae217f453981350e36066446f81d306ea07442df8127027e2824057842f145e09420aec4750a220e7411b84ce828b0bd445b8475034e29ba071c5ef14e2160c2c6890302ba038c3e281450c1e06b423a491391fa0cc409a8a6c92071e3407148fd8082160c2c788f9142e29ca47dc16504b11f2e41a87ca851701042f785830b1e0a2c4f788fb0516285c53948fb91f229a40aa815108fa29b247cc459012e101a23eca710e5e11f2145c15502a201042f78a710b1e160c145804103be161c2c789fb11910a2e536872f0516183a47bc4590815052e0aa8151029629c2145c7cd14d2202c14548f588b62b6c30a809b080923be22d8908851711642068407051604d609a8a7291db29d430e8b130c3523260a8857f10a6241c23488ad94d61c5605684308ae3086453986210bfa0a2c38a85708dff29c40d38a6f14da1f342dc45b580aa044228bca73142e251409a444b815a29aa1bcc7cd14d90c5e3e386850c29056e2dc815a85eb22dc0adc15b14dd052e3e2872f0c1d05264568a6e826b188458885f081f311a40ab857f106629ac056842a81c7051413484a680c32144312404181f2146402085ef14e2160c2c6831701f2038c020801d0036145c0ef85ef14e217942f5806114da14642f785e50bd6161c5358a71026a1c4453782ef00a615640ff82f506f104d60ef8a710f9a112c2b1860f09ea27e44fa82e9015a09640b6816902ca17ec5398a7514de0e3c3f28751050d01865348459008a29b409a871106f607fc0a4855502961d3453a884914e6251453583090aea17dc03b84af0896018437f872a826b29a4022845914de15640ff8135058603aa18bc5b5062d231e50c8a08862f0ccc538831708ea030c536873b05d21bda2dac78d11920cca2bfc2771266154642985368a57127429b437b94d204d416180ea86f308140fb42f58e22059453740f981c601040ef85ef14e217942f585830b1a161c2c7852b10aa148c53688c706660dcc07c87cd0896241c14385510b6211a449b8a6b08b6249c3cb837b06f229cc17a812b006e01340ff887703d615fc4fc89f5015a11e42158711090e0d2427a82590fc605b40b48a85135e186a17ac93714e21f3417a803d11da1c442da8a6e91db13d4056859885eb29c43e6807700a629bc38885b909ea27e44fa82f50fc605b40b488ef14e903e653881df14d2116402280f9023a29aa07cc5f701d6112c4838a6b11da1c4453782ef00a60cac07c820f03fd23b630784f513f227d417482c3015a07fc12c8599079605b40b4803d14e629d4476845c91df0efc22e48ed934215fa45ac94d1169236e1308aad04b907ce53781f3153e07d2463c8c71193051423a80bd0489231e538878d02ba0bd439d48c5924a242245ac84d0e151f46534804508b203ca295ca71116a14ac0d380b114de29b439088b704861f4427a88c385ba29aa45bca710f1a1f142dc48b5816a14aa458c2cf04851d361e5845907eb01141cb42dd85d20b72071c0410bde) (ReplayFast.packedGroup 6 0xf3470786ad125a1c4c158499387b60a1a19bca7911820cda4c8ca79119a1782322c3e3015219124c7c59d1be526362738a1904852046264881103a5123e2478a769317151c2804785993e1e1465048ab9b6e22ac6dc498788e633d24c2c71114d925ee42986531119187e53a86171666187a4bcc91b109224424bbce7f1d0212a472c86c492eb285c45347cf8f821f3c542497382a605442bf4971800a07524b7c2e504be02f412c496d86ea229a377c0910ddd25ae17282588fef02843fb456b94ea05ac2b544239266108a4b4c26d04ce2a0a47cc0a111f1259e0b689528f2309a40b188da8f1f1e3c3c881d092c329ac0658a6892bf0f6c2f0495b94de0b8c0d5834a8f67345c1678d14843f1ecc10f89591929087e10f8cac92b3327c6508c8d15a6322a4abcdcf07b637324a9c6d30f7106160c281d481eb090c07a82448b03139c2c085e286770cec18d462f909e18ba11dc061047524be0e984b1012a01d603a885f00da03123d8c7b114e1234e1ad8906917f382c706859d1be61ae245aca6d0ed61b9c2fa420f84922aac1254207840e083c199486799d60a2467645b388122aac20541fb8b6607ea33bc67719ae338a432c5ef0972164a355ca73143212da352c613031618521dac4c507690a96152860e85cf0b9c35542c785ce1a9214fc29f058d1ece10f8cae8d57219435543f790ca398a169c3f71c123872168c2d10f660b4c6d0482785a236723f0c2d11b350fde1fb886685c3388417042cf94da0b3c3f08a688ff71fec53a480f904e203a079ca69023a0184079485d90ba29d242bc85714e5207622d892e8f3f033c40e45d7945e175c3cf46378c6e29b23a5c9470e951b4646986d0910329e450b894513fd1b561b886d48477003411d473b86de122c4404655914a13fc45586548dbf235c45a436d8c6e0db20f7c1ef14dd14be2978a7689b31cec538413f94ea049c09f84d88c031e2436f87170c011c2645f870890430cc453188208f071e0c65046618a8619824a8c3d5086d1b1e3638a68929729ac0508112928728bc2ee411594d6045455b810e87670dac26281fb0765250650e85da927f122c24681ce927b1e342ea493b89720c6a49cc30f063524be48f892a925b387c170492b94d200fc07949298c8618c40794923917a29e248bc6e30c010ece1d9839c92270b9417f40eb81e62ad4075490381a2034c0e7464b94d6044c54f8114879b192c35243c987920f3454148fd923e243247cca6b02262a8420c406d80da01c412348f79c1623d64338e1b07ed237e010801909ea0ba405084b29197008400c84b101421d22464c9ad1cf9230e64f849b1941084e64f8213194104a60948a6a90bf01ec040824680eb01d403e82468fef008400c82e509651dbe3b787f6908b158453a484391c2238c25b46ef8042007c00c84b10ddd20fe01f81ce900f307460d812914d51ace5398e571cba39d4359854b06ee201c1e8866f108614fa1e6cdb7079a36e2407c70d101e18921e4cdb9079236da361cdb715d636e216fc6c305bd20e627a82e904bd166e4628485909e12122caca790b2a2bc42cd437994de06ac1bc483382461aec534481d918a29a2402cbe1181607f23e5ca6b05ca044a3dfc13d03a51e96121807904911c9e66f8cf48e4329b4320883e8e2721943d246ef86121efa258c26909610c8653480cb06411b262d4859e89bf135c09984de8b4b232c46781d089e706d40068371007e13ca1cac03f07290abe08f8121055e0c222c6c91b1182207c24081d08ae329d44a287050bf5154651784b48a330b9413685c3015a097a285c8c1103913ce0e784bb0c09130632984558e260fd63188232871f11a411e436d8e2616921b2ca69124a190430943139182247c48442f588b6249440441678ba613020aecceb06ca33b20a3c551120d038e1cc8adb072d02d6288850b06550126024806301d502c6054860680c3031c06481ce808329cc03080e30082077c2f785830b1a161c2c780b5010605740a389fb06b615c405841478b1e161c2c185ef0082038c03080b502ba051c4fc836d14d9051e2c785870b0617bc02080e300c202d40ae816714e20a1c0ef88c90432020c4af8331028e201446f884506ea16fc057825905d21cec536416785ea077c4648a6b05d229c40ad837502cd0bd653a808309b629aa0b3c73b14d90576599815d03be29c4464828702ce1c9c1ba86ef028d059e5998167141225ec515897f08b6266c4cc838f01060c4c17a8a6c871f025c20342f594e20e3c2d08a6a82bb230422c8097080d050622d890c81f3219473040b58b1a0504537806105ea038c02085ef0bca17ac2c785830b1a161c36489f913f629b4538878d094e099c136890301f202d428885230a3205741fa8a7103be1c9a1faca7509be13cc2648a8303a611541e383f48d9329c42dc86c9012e22c22a6c0ad028903e653887110f1a129c3ca81df08ea217c12a8a751332266c39084f50fc61f9407c84690afe10c207cc90d0a9a03e2390c78d012e22c2364c7c514d90bd603080410b06163c17a88c108b2025c203457191861b221bcc569047d0bd62b8858f0b06010403081df06f217bc538858f0b0e160c020806105ea1c821bcc1d1109e0de448447218b5a11a41438933051610c404d82508ae3163c2c1804100c20de424042f593f6)))) (q (q (ReplayFast.packedGroup 6 0x1da526ccc31996199455b4a499bfe383a1e8ce7f07a10f1e661865708e628021e0c969078e0f02407c021014212ca33ec3f70d6508ee0098015047513ce0aa8157101d003e008800f09e50b4633e82d0849b093416846878cfa1a1a1bbc24d0d0d0af61bb82bc85230ddc148469594921a52525ca491bd928ee5248dea843f087c526457b9a1e15ea511ccab149525b6466896c90cb219453c4417882e29e245dc94714ad1b3e45d86ce909f28ec53a466b944629e21d2c3a514f10b5616782d48073032401c4645909e18ca0dbc1b714e9031e0638644849f19ac12745b594d604742da4ad5811618fa452c8a51cf91926047864895a702b43a4486990d2093a520c09501891e6e1e68e0f0f3504a65358129148101c612c807104c10026518800895a30ba417284ee959b33d4334465999ae261a1e0c3c109610a7e32c829e862f0c5c5344acb8b96298a158ce6914ea29cc72b84a905612b2623b86648cd70b2c239866a8fab39bc7418e7f0a7e14cc3ea4ac581f239747398e6f1d0639fc560c53f07a12afe14d82588f6f29243db892c840308041704abd809e074a527cdc3149d2ae66cb8ab88b4730740978c1a87a3109c29983770b460af41e88234954b2a94535489f913e093a349c5310d250e4e1c98a6a94fb29f45354abb94ea2674415861c872702b4177839291570fdc739489f952e19aa41dcdb71b7222ac41d46c3949e1b0c44f4ab99b562a9a55bc47319e92ad62c18242956722440774aad9a1a15ea408ce7b102239f2555c45b0ae91e862e381cf06021e823dfc0650f7d2aa66548a4a938b0ec444944178b52105a1f1c3e313892a9e6e08a4e954b0bbc13f4aa392360a1a1e0c3c112d12a8632f8476953f11a448842ab94e2032c1554a9d82ca168254dc47719990a3e271842b06920a3a54cc74909c612c254bc4770ccd2a5619984349527168c1e84a919b3236aa547c66714012a366e08a4f1bcd2a2e002853089db37e447b4435886a10c419e84ec9513342414f4a8788ee333466f4a81815a25ba3cdc92d0d5a03e47398e830a7e205a32dc65b049d0ac635680f90f360ac2401ce7b100639f253fcde91bf2107c705464b8146192a36ac05901921b5201cc03f007129f6056839294f729ac234893302260c2450f81270859193606582b70b7518be326862e8d271a4c1dc86b694cf19b435b4a65872629aa13ecceb04fa33b2004c7e50011298e39c84fc94c302840e947619b6e1d846dc4a5f87fa1a5c1e64a5d89c612ca52dc91f0c29296632982328d9f205436747d5884e168c3ea44458892074c70284451c0d25d645e897494af2054418862494ab17642e584b494a725a437b4a51902a1b42522c5d90b921772144cceb051233b24d2c1e303a9268e01d8a4492ef1a4c35b4957920629aa452c9a3134a2a1241dc8a503a91f561bb83d10fa91a4653a8e691cde25da337c66f07a1120e4ab84830d211ace24186b28573255c24182b88f6732d45f0883a8563120c15846b792ae1ada10accb517c21ecc10a465997c232d432c469592ae1a521fec95707f90b6e4ab8be1196a1ecc16d429397c232d4149469397c232d434942cb97c232d4165465797c232d432b465d92ae32d45f087b30cb9080e5f082028cb72f8465a865a90d32f8465a886885832f8465a82c0856b2f8415a41fd97c207f223bccb508ed19d665a8674801732d40058cc119a91afe4ab8cb517c21ecc35f437789060dda1e8c48307a1293e4ab8dd6949b32d465f4a4b996a32f2524c9571bb1291e41b861c948b013c3024a4394ea1bcc4cf81b69483028408742c5996a255c5f082930d6e28541624817890619c440b48039022078c4014a3f89ce025c3cb4a3d812e263251dc5d30ad528e60658a6a946f32d45f08c77058128d633386698cd20a7a49eca79143224f2519c55b047d288e2ed8b3512bd287e03f80630f7d118e23182ba943729e44608940942b1b0c6d1457999ca15e2103c205040e07fa146ca790bc6179c1dd4289851a0a240e9463b99ae338c31d4a05940a29aa509c12f021d283e07c8e72941b214442981d0940b0b744b584f4872b11641ca4a0394e626742f849e988b227a2500c66b049d27fe01d80e293fb190c536408581560f6404249f3924a213c48549e9808a0e7a4f2c8530981092e25881d3012a092a4f1ca73133a04d24f0c433156210d24efc33307ae103213ccceb04f233b24eeccc308e6332c39349db97c229ac60587ff056927660e885a50c49275e2e585a0939312c413145fb97c217ea4c3cccd19be261a207c5cb081d25ae056896a938f1f846d743a58b960f5c2d4835515f60e924e2c0ab0855182e3c4878b03a117ee60581fc8a7718940e843a98f9a13d20dbc3a9164a17ea0c4c189036e182c519853b146d04b609683c703cd270e1a385d311352706538878d0b7113fe6db84ff1b7126fe05689a6936b0a7c67a8d088cab36dc32a8db89367116c14349ad87aa073a06bc0d703a526a605b8258934f10ac576842c932f265c2f0407b880601ec205429f8f660a7a127c7b3049d15ee3d9857a8cfb1ecc33e424d8f660932149c7b305251a4e3d98692858b1ecc1624997963a17724cac1d306660ca420447cb94e20b8c151471394d602b43e5406b80d201ac21546919b2e36c428f86891bb21a446f586971bfa) (q (ReplayFast.packedGroup 6 0x6ec0d487cf0c1e1cbc12884b286f728bc588404991c60a1a00aca6d0b1e160c2f78a71064600543e6880b14d21164201401580920c8c01b858f0b06161c2f7837b14de29b4191800114d2005423e89f70806116c14349f7813616fc11480af0e9100565388a6914da16dc5378017000200543ca83750e5e166c31885f3061e151c24cc2871532116c11b404994da00042f78a7100921264191858f0b060dea24cca690b7227941ba437b812e1164201404994da0c8c2c785830bde29c43e6880b08061164534403794da163c2c185870bde29c446089f711ae23644fd872f167229a401b8a6b009213643e2880b116208645ae82dd02da020c3dc81d7039e0c8c22c8402809317bc4fd88d711b229c4536872f0c1d00de2f78a7114da27ec46b88d90e5e00dc167860e806f230424c85ef14e229b44fd88d711b21cbc59c8a69012e160c22c87970662163c37f89ed13ee17942f5860f14de081c21d843f14d2116404b8a710f8a22c444a821903a612dc02285f706f601242a384d9006e07fc07182e90ab2148c195449994d629b45378a73137a17bc53889fb11ae23643978b3914d2230404b89ed13ee163c2c1849914da29cc2f78a7113f6235c46c872f0b0e052c375895302da168224cc4991162086425b833108b2100a24cca6d0bde29c44fd88d711b21cbc30743cb94d601840e78059022d0f0e047809500820c3a032c06509310f06134826b07820f0c1e581d28333116c19986ff081602540cc4b679d1a29fa355c6eb0d552d96051858f0b06161c5ae8b61039e10c402084690126242c0b7845b080d2d8e18f81d106b6191a5adc8c10b6101e603c80808147028c0548b5a8f931f24535423b815208ea5b0cb5d087e2d6a5afc349105e269a5aec0a904752d6e02081ce96b328645aa4b578f1a074436986e30f712d5646688a696a7012c2ba4939802e005422d85b3026224e254cc9fb0f2a1e4c2bf814708d2112c54c428b8c6a0a2c1ae46f991821e543c9857f028e29ac23486f89583158c2af85690c2e1bd453746919cd2397c73786911d0a2b025a8c03f00c2116448f881d01e60c2419489de969f29bc2b4805f16392d2e2e5889a80ff01fc03784308dff1bfc202408181021bfc5a54b4d82da09625a5c08100f21012062c43f0146046c06246598bf6150c64a8aa90cb12d2653a83450916213a40bc53f102d2d1e53c88c10ba91d0e32089bd0e851e2e3c585be8b5f29bc39c85690b5e059402b86f7066612c419485b296372ab43268cfe8c9729ac08d864a90d3335c43448a5914a39ea345c68b0b7d1c2e5368711070a2c6a17ec8310e15003600682fd011e181a104cc9f194229b42d58a6f0fea08225a2c15f0b412d0e2ec80ad09c5264653c8a2f1321153e21884691119069e2a781a68eef29e42f78776907b29c415b883c9683330c66b847305250f1e5fa8a6914d6302c3ff83c6951f330c66b8473151d195e2fd8543192a2aa432f8477149a330c32b84730cd12cfe331864c967729e450b8b3a967b0dd4105435982d60d6259dc6d30ba92ce63e6860e8eaf0ba43ab4a2182be28824f1c94514e9206e539881b13c52cce1ba85d4965b2c1453483a5118216c2594c3fd0d2d2c9e2588264964b23041f245bd8b7a09b412f4b238b52025c22c82fd08192c8647188e102692c7e0af81d28beb1f1437585f48a0329cc373899f0a012c7617785ae87230e341c8857496371f3c313433f867e074a58bc84103a10cde53c878d066d118e3f0879a825f17442314075896201d40e9412994d604a40974b158f9a183a589c2ef09212c4653a816b099d082610481d2827704ec0928602928329e43c689408f37365c28f8db114761a246fe86950d3a1e6a2a8ca79117a1542072c0e511291cce539813513361cca587c1d305f6015c1d746198356177a13ac2ef069507ce5068274834f186454240dd835e069a05fc0bf01ba07ca3abc16d0eae08fa132c15f04c92c363f98c76960b29ac02f82ef16092ace746853e944308240f748c9919239ea1c3ca69070e14d455940919d1a0ac203ac09100e91cce5398733137629cc3998a21096d17162e2846296170b3c3e680ec8f6f0ac43f087b6961317240b58258960f1f14305860e91f3332c393c72715111fce3308aa90fe6288a378ca6b023623e236dc6f10db52c16535846514f92b160d6844294ff37cc53f86cd11ea0b8456241a7834e073a581c78d0f8a183a580c5db166e1752130ca250dc6245c34287c702da0c1c1304aff8f8e183a57eccf50af51ede6d787b6825f04bc0e942bd8bf60af22b1c56314ed276e5348bf513b52be66e286948aef15dc6c742bd8cc22aa211ac2bd04692bde2e583010b3d0a7e66b829e95eb15ec16846338ca618ca579c3d70eed2bc64138dae8f6f37143db4aef8972167a1c0c49509720c04058437f87020dfc2ba47b98e6a1ee2576c5a915d70f5c24f47158b961c52573c5cb15392b964b9896c8d9f24cc4b9849d0da61b3c0e84a478af61f82164ca75145e291a148c29105912b8e538878d0f8e16e2570c9030b750e861eb83a095bf15ec1fe87e10d2e36bc1e68dc50f6e0ac256ec1fd0cbd2b666e28a3a95732ae46f34ad78b52025c12346c59cbe39bc742853f084e0af411a8a930a663a0472b86c4956f0f5c0ff843094af268c0e7407780aa) (ReplayFast.packedGroup 6 0xdc2c18715081a2a7c1918b51039d056e3c688c6822329a422c8403064600ea051cb5b0b0600dc2f78a7114da16dc05187950b2e29cc3e6858f0b0e17942f581a90b06005401b85ef14e229b42db80a30f2a165c539878d13ea1f342c785870bca17ac17487a911be0104056883904b2099c13483c102da04445388a6d0b6e1e542bf411182b60a1c0a38a0d033211a42188ab7020214d417a80e306460fe41b8830f16ca2ad408882d514de0b5c0b58194835313d4388872f14de0bbc14381a588b612b4056876303321d2453a83c1028e1d2c2348101101106561a7828e82b7226c4e183490c3e222c0a340a38bde29b45ad8015006e163c2c185870bca17ac143845b14e6028c0ad85ef14e200dc53687cd07ce0ba42dc8287124a363c67f8c77045a087c00585870b06163c5ad801514e6028c6618ccf0cee0ddc7468c8d14de377c2f285eb0bf61fcc32f863b155a1f840ca8c7714da2bec2c1858f006e17bc53887cd16b60f9c2dc8b39035a0a1c53985fb0fe6161c0518e8d19fe17942f580c2832b11cc05a80ad01e606643fa8477149a2a246cb851f1b6228ec34483fd01a9056e37f8403048a03d409c8a710f9a16e459c81ad14de12c4029812482672d7c31241258b7229bc10381ff0ab221da079c26904c902d6047809b0bde29c401b8a6d0f9a0f9c17485b9050e29cc5378afb16b616dc2c78587016a014c02c87070afe0c8c2df8939015e12ca05ac0371412282c2f78a7114da1f341f385b9167206b41438927123229bc2c3827514ea02d407981bd106e1d9a05ac0ad124a0f0c04b809b08b617bc5368a710f9a0f9c17485b914de2d6c2c785830b0e17942f58007032a12b412f85bd062206641e08643072e0bd405a84c507f2013423081e681e729d454283bf13960b22061ca6f018633b44f389251b1e08b410f8cc3199e18ec55687e1001619dc1bb82e9191a377c66b89dd1512365c28f8db114761a241fe80d51626175c453837b00a615ac09984b081ab0ba42568cd7012e2fcc2fd865f198624946c78ddf1c2e37cc20f8763015a06646fe869914ea39a412f85bd0b461fd470784a904ce0f2423b892d151e0b9c2a486ad154e086c47a83f71ce61a4416f86b918160b12061c26f015a1d22051ca710f9a0f9c2dc8a6f14322824051822f15a5028e0dd89271232116c1748a71167206b453787cd08060cc425b8135034a06a45428191095a01cc282800300a61c1413a8a74807718fc2038403039e04e40e9803b01e501b6538878d0d960ba412f404f91be0b3c42f401594d601b400a803714da163c2c185870bde29c42f285eb01461c4406180a314d601b400a804f012e09ac062404f8082018402740c394d21f342db84871672035446f8a050f2a010405c80ad107216f411483c104ce1bfc21c8333098a030c0888469028d044608080e310aa0dcc48483e305ea0d244f283310a7504060218035021d030e18789ff039d013e2c38583012e030c0808b5d0b1e013c21d86fe809f0c2402081d3039e013c08840c38172030c46d4101812e29b42c785830b0e2abc22c8403080e04e45b080c9007e0494243810112550496092825f044203da092c11d0965035653885b716721e542cb40a394d601b400a858714de028c535806d002a0492051c0a3045202b43a440a394de0bbc2c785830b0e17942f586ff0872081c0518059035e0cac2ac80ad12d21d22051c58f0b061bfc21f80410bde29c4537815b14d20bbc01b8a6d0b0e17942f58afb0146073c0ec824700a60ccc54c89b30172035423e8403099e1d2c539424794de081c21c85b703de02d405c83330e920f044b48559028e11e42348523021e010c071415b8b1e160c04b86d516c21bfa092ca6f006e163c2c18587168a02b417787490452049453782ef153a2d1400e8849118a29a456a815a824b2b2c1998405024a0a2a0adc309079501ce37f84030272074c00c8073096501b600a815b00d9065e02284b082b717bc53887930f2a27bc5ad8a0d14d229ac0cb8b5b14d200dc04b871b0e660b0c0ad8625102a29ca0cbc37503ae02c64b98b6480db005401b8b5b14d201b442880970e361ccc16180b111c60a1a058c15b0c4a2054539406d94d629a400a8197059e29a400a858f00da0184123808d0161091e534801514da17bc53881cf048e1c4436a8a6e848f29b42f78a710c1e202c024419794da17bc2c38a710c1e16e4397824714de076402086d5039d056e01b8a6b0b1e161c2f285eb15f60d240cb88310932056c53a80c9088210ec0ff88e90aaa207426b80b906111cce01b8a6b10a2161c47288e7153e18940568b5e8e3729ac534871b0092126238dc03714d62144534858f0b061894198845900922d84206449994d621444178b6484a31f9c199406d94da17bc26c82e90b06161c53880410106091c30787c500da0962123c711119629ba024ca6908b200fc2ba401594da17bc00a83230092136400b8011000200dc536858f0b0617bc53885e50bd62bec3c6879506ea1cbc40f84f506de0b3c3e6880b063622541238a6907821164591839b026201144974049802a00dc2c785870bde2bec024812794e629c41748a6d064600041b782870636116c48d891511ca210c4708b210a8e069438d839d024e09445368a710fc61f94399834514e9094653784991412))) (q (ReplayFast.packedGroup 6 0xe1c53643118f9a0c420cfc19f14e513765178b4284eb09d453742fd928e0bf226bcb0314e1135658e8a6e899f288453744b7967229c2257caff14e1129e38f863287430e8453c400993a600221f8ca7907e2164a24cca790bc62cc42ea4487940e29e2046c3df011902d638e80b4818b024c062430d861a381223cc7f314d911c604a86fe88db250c53c444f803a006410444498046007c104442d8ba610b2218c2e904b11026194843b0b65101646c877a81db012c07643fb86b62cf21f1c67b0d150f2e3e68246865b26ec508832c878f273431143c394f229dc58085d514ea123c23843bf94f229dc58085d514ea123c236439f928a250a1c3c7f318ed07d65998a7881af07d401e80d686f70b8c47d434f898a08da1a2cb0114f10cee42a8110865b1f7c2f34139812e100c2038895027201d218eca7509c22b1c26e4243811e090a188c2cf05510c367038449089d0b5e0b6857085ab1e3450c85e2827b0ca4449813d0b650b0e08d86c680af11e40fa8057163d00f60fa803d047d0ace21f840685172c34536426594da1f3438884d4848f29b438888b4848b29c43c6814b160d08ee3698a78845f2a744814229942e2d1a110c3db118216ca0f9c93b039d0236046863e837b29e4204840107b6139c12c85d9140d06a622c80451329067e3758a190bf906760ce819f111d06966ff869d079a1ab42a582350cde14fc7418e7301f224b40cbc41f1c1d0656370832c824b0f5419184088227139c2d485e28023005c00883010b9610aa088ca770a8e149a07ac4691215030e6458a6f14da31dc2d58aa0816316a444a40a3869220dc217408194d604842308112802b0054535406d869607d401e87fa809f251453940418b3a377a01bc4b103a6129c05c88da802b17bc5388a6d00da29bc388858f0b0622dc01b804113f20052020cb390b720b3c4058539112a010408840378bde29b40368a6f116e00dc1438a710e22163c2c1858716b6245453480a313f227d43ca87930df207cc0a3834908d224dc0568431009e010405880ad018e1e441a287a100c20202058c8ed14e629d4538871101aa266c4cc816d0f9e2812051c5ef14e22d6c5348a6d00da29bc45b80c719fe31dc116821f0b56322c64a8aa919a2330c31d8aad006e0a1c48d8d8f0fc22fd42fd865f08ee29345448d970a3e002c33b82d11b621a2434a87ff123a245422d87110b1e160c2c38e170bca17ac57d84d90b7212bc17487e30fca302c1e38cd7168215242398539015a293c162804104be16f45258de91bfe1a745398e57079a03d4534830f078209a406180a301620c2425880970bed028e1878a6900c2073c1c380a281eb29d47348975114a1ab45b340d594ea275430f40c3861e2024374883e816b1e4c18640b1863a0cea051c03f072d02062718abd0f9101ee05783070e9101ce3568a7e80db01b404b807b008201b436a801500e607640e78a73128a1cec53a4073802a01cc040807b008201b422c801513f229b42c185ef14e21c640a5860f059e22542ba81a9008a277a040c6d314e501ee03d806d01261b5421f8459002a163c2c1840d14e60c8c3698853016101ee0368093002a27e4177803700f60a1c47285bf015e29cc4a28b0914e901ee2c78583087e1bfa036c037050e29a45ad858f0b0601b40208095087e1bfa036c01514d2116c03d8a73128a29d419185ef14da27e40368a710f9a16e438181cf00b209d203dc5ef0b06163c536801515f627e45ad806d14e21c0c3e685e50bd601ec2058041061e29cc4a28a750ac21ba410381cf00b221da039c5ef14da00544fc8a7116721c643698a7280db29c44fc8b390e3207643698a728077026c04b835e802b29ac53680150b06086453986eb00da01cc2f78a7100da29b400a8583043229cc3708795141a27d453586eb007600dc2c785870bca17ac5ad859b120e09dc1438469015a269c1a480810c4a0cc4051879505de0692051ca6f0e22121c41c8a5d02020f0417a40818e5e0744260863114de08cc444876680e729a404b82b301ea0652036ca6b0bde29c42c18a6d002a086453986eb007600dc2c785870bca17ac57d806d048a03d41358269078201040408b5b0b722ce41f382870dfe29bc0d682e908b601cc0298124810309a4135826d14d204440d4863f08b21034187808106362a8c0988197101101b62f78a7114da00542c1821914e61bac04b8a6916b6377c67f8c77045a087c6618ccf181607f43f9863b155a026c1af8d8f0fc2002c33b82d116721c8c650803b0b72323432f8477149a2a246cb8db10d120ff428f8a3b1d1a0f9c0d68a6f006e0a1c535858f0b0e17942f58afb08e6030c05a80d480770b3c4058242802b29ac0518a69002a29b42c185870bde025c01d8245024e29bc056806c824f02b43a4403b84d6028c534803b047627d44f3803714da163c2c185870bde17942f58afb0082099c134826d07820444040812709b106a65348323065201840e983090fa102061878a6908b201840e7892b007e048418484c506520e7a01dc0a314d211642c1801514e600dc2c785ef14e2056c253809701ea06545048a1708060204191804114d209a401d419594d2025c2c785830bde29c42f285eb0f2a1e4c506863f04d20f041358041061e0444367819507f60ccc0ff853513d106562c7863f08b2) (q (ReplayFast.packedGroup 6 0x2d6539819d14de0e3405a83c3071229da1e1c2a1128a12a46d18e8d19161414005814f1be60a646c78a6d18ee16ac1168cd7192a11cc554867919a218ec3438e17100a1f3c06183ad118216c453480cb14d50eb666b89870af61f846d7868908e639a472b8a731bbe107c57683fd1d6e1a5c24183cd0cd207a43338db71b72330c1e283cf0f1a286415884b2871b29dc53a838985321cec3e78167120629aa138c99f0de60e9a110ca73128a20641388a030432263205aca7705420a74251819d14de14942b2855f14ea0eb46c783c307120e3453685410a6a0a542d688d9118229cc4a2803b04421e5c21c84e712d2216c36c80b50efd0f0e1f285ac875b0a741508a73029e067453b85250abe29b466b8c8b0a0a002c53785ab18ee08b464a8aa919a219dc53a84a91cd23a346f98e57075a067453782a114da29dc33e829d0946151c53986eb0a4a157c53a83a306d60df43c68a1915da0f0c535835b0196210453443ad998618ec343847313ba15ec3f08aed100a3adc06186670cd2385c3d08b2514aa1f3c1d583ad134d0676150829d033a29dc2b4852487e32bb42ea437d95e629e21b9c3430dd90ac62ec85cb0bc507fe13586f6833b067453480cb14d507a675b86ab0c0d077624e8b62833b29ac2fd814f015a034c70b8543043e002c7468da31be6395c53982a1053a0a6466b876314ea06741e98b5b128a363c6ef8525083e158c0ee82a115d9077675b81dd0bb218744cf82d5198611cc19a8ccf0cf214f46718cf70d0e1a3c1fe8697079a0ac44968e0f1bfa28ec6e28daf0fc215ec4ee828a83bb158c3b18a7519ae150c10f800b1d1a368c72b8a73168a25ac0b681e903ba0e9c646828b193e267c63b8cd10c7614f432f86770d0e11dc347898715bd06760ff8a78829f0a8414e87b3029e0dcc499819c86e729dc41b8a750ac214920cec29d05421ecc0a78a6b01a629dc53985250ac6158453a837303fe2514517819c86e729e44668973128a241c4c8885106e907fe3828302833b172c3b3414f829e29e43d982a10b960fc20c7c5ab14d9053e0a780d314d5053e5378a6d0f4a29a440f8a6f05421ecc53b837314da1e940c78a7314d209943e6829d0a4e150429a8985022214942b182990abe1574535827712e623344998851121a0dd448c89270ba61cfc3f1814f14da140c3a382310a8a1b8434f85bf1419053e2298a0d07c607540ce80af05fe0964133896902d21344230814f03fe07c44a881ce833b20a453685bf0d3e0df42a2819d0ee21f4240fc81f0e7e1e543c9857e903f29d4539894505421ecc3d58aed13211f461b088f28f4b032c53545958ab60d2c53b4423924a108a296c7d114d90f2e53a89451575063e0c78a3914d1063e53987b305420a740c784e70b2a14b41e5837314ed0f2e3d287b314e60a8414e83ca8b2b29d44cf85250ac6165459a82c8831f1ecc53982a1053a063c29687a514ee0dcc1e5418f8f660a8414e818f103d0f2e08883ca8f4b1ecc150829d14de29dc2b085248a5b1ecc15087a4831f29cc53a899f02ee05cc517894510ba0b240c78a770a5a215a40fc7b314f20a842e583f08f4b29e42e483f087970f2c53647818f0229b206bc7a501ae09223d9ca6b14ee123c06980d1097224fc53c8a75103a26443ca857e87630ec43d9481d94f21e4c4c848098ac608fa3fdc90b165e2422165c2cb08e619a23d1c7a30ded0cd613483348b0317642c047f581ae1bda083c1070062073a0aec2790afa05723f9c3330dfd07be5378333007a014c2b3820703dd1c86536872f137a1bac390461394d6014c509459986b62312094ca690c6208cc309855b025216623f3c53908ee1f7e40387ed151608223e8c6410be519f61b5898514de15a45628a6c8c7b0ba4171863c89ef24b447a84f185ce19f2157c2af09e213dc44847cf815a29aa3e4ca0d12662232159c093056501ce16280728baf1bac2eb42bf85d606ac06582bf0559091646b88d914e21cbc122470582ca275a310c33114e61c144a286208f6f05b40b281cf03b21cbc0e8831f06711ece194839a814b2304440406d94de29d40b585611692029406e806c8f5329bc0d7805904e91e866ef841f0f351dfe242890a886f0f5c19984368ef30ba413f473394f2251449e409f94da190404f43c7915e1de41e3425b80fa096a391c7ed134a082223dc47b00060c32217c341087610ba38ec2e514f914b62a385630a59027604e8a788e371b4c49e46078af61eda058c097016112661eb85d4813b1b4c50c84988113022404e86068df3014c08b4659937a1962374c4670b4d1b3e2ac85671505094612884068d9702b44e446c794f2230459d458389ce160c2f140f194d20adc078462d8c5a193c11946ab99ae261a348c4490a791a2e10c8a3c8cf7214c31889e5146608ca0a9c15302a215fa32cc6ab14e5190e47a863f883e382a319c0a5148118ae538883d159e0aaa008c011020a2bda2fbc8891106187203fca6b0b9602b417784e3021e01fc0e945e7926e22622ebca6d0e5e17ca0c2c62b0d4a06122cec78d0f8e1bf22c7cb2d14ed161e2e5820b0ad70d6c53c44358b9610d22aac021003213aa29dc5fb018514e63d98a6c8a47156c3bf810c8a3f102c22d89088a0b087c1168c7684c31e24130405780ae29ba160c2c10cb1138658a8a70870f) (ReplayFast.packedGroup 6 0x39a44f6857b1d6e1f843cd86690cce302c51b414d847e29a41e98d8f17e629b4003820510621cbc0a781f3083e377c6468505001620141458cd10cee3a3470b8a77105637cc150829d053214dc50681d70c62242c5358c0b0466116c0688873110e16542d984b91b72368c0f48a370a62168c39240cf94e61e4c4f889eb016a117409a85fd10421b9c41182f70c1903365368205047e019446c81f314e6251453b8a6f05420a7414a8111019a067c5398331026a17fc27382190dc2090c4c6853707fe0fe40eb81ed0e0d03361028a73047e251453682a1053a04440cf806511b20f6c0f9800714ee29bc1a4831b02ee033c06684bb0e0e077c10c8a0d0bfa242c22d814c82ef08fc1ed800706920c6c150814f03e62bb45378a73040a1da46d1877511b23234402828b1d1a385c41584a91be629a45f983d31b1e31dc32f817708b6242c50681df120629aa0bbc50519a218ec00586770d0e3adc734841f1bbe395c20485b3087e082423b8c0b149a07a42bd86550fc205dc3cd85310cad01960f98ddf040a29b4539823f100a385c4a280071062053c6f982a1136616b4483890d1b1e21e443688531b4636e41ba84d306b229a4493891900ca08fc1028a73128a001c418890710a60dd41058323045d019603283f115da0f1450585e11456230a032c1f3047e26cc5398007040a20c4483885306ea251410585ad121a29dc5378349053208bc39c811914d606640328509046d08be537822f14d50f1620f8c8d0a0a002c1458cd10cee3a34537877515da31dc55081e886b329cc150829d052a025c3cb8331064604d425d8a3d043202cc08885fe83e708145368a73047e25140038a77106229bc1a482a1053a285c251816f118229a442a8853019e03341ba81f5141212e44be85270a2e262c19882190dba0c040f9434f89722bb21a5c3d70b521bfa16cc91f0d0a1ad211fc3a514ed081614c829d000e0d2453b8a7514de213c05aca6f06b201a4015c93f00560d2a003ca77000e29d405a848d0916240c53541e99cae33342bc868703d21a3c52f41ef8fa621820a6c4e7012e100a003c00714d504261dd8a8514162822003ce8d14ee02d4247814f1be629cc150829d05320a5406580d301a229a45f984b9127e29e400385d90212041448181df016e053405a80d314ee0344003848f097229e408481051206077c0658a6906ce2794536414d94de07bc2b1850907ca05342b4861f133e26644ce86f70c1a0f4c1b386fb10a60b640fd890b0e9e225c1e089190c9e22ca0f7ca790946107c6ef8e1707a6363c102410994e629dc06980b501a212e453c848f000e176416a80cb14d2128c75b85fb127e3a340a78df31cae0a64084823f03de1ce41a7816d0eb61bd40ff836712f60dac232805f07050d3e2ec80d483df29cc05a8a7701a6034449f80070bb2042406a80cb0bf60a2c5398a7701a602d406884b914f2123c00385d905aa335c4ee84731cae053c6f98a69127e3adc2518109198639a470b84a90dea07bc1a7438385f60eba1b3c53702ae0fea1a7c543043e002c66786770c7615ec1688e8d1b1e1f840618a350f4108fe2ec848f198639a470b84a90ac6187c37a8cd7047e158c2b4875912f61d3c42883fa847f0a2c4ee81ef0a86087c0058ccf0cee11cc6718cf70af60b446c787e10f4219a433380c283df1b7c4f983fa821329cc53b80d3016a034400385d9019629a449f82a1053a0a6414a8a6f0212158c28485150ace156430f816d07a607ec11f81ff0e721bdc1e08969112607bc1a781d2821329cc53b80d3016a034425c8a79091e001c2ec82d51986032c5f985fb0a86087c667828b0c7632340058677029e29a4251841f1bbe24fc7348eb71c2e3a342548df31cae0a8414e829907a6363c3438205020e240c294811901fe29b463b865f02120f3c4cf899d134214c41b38c8d0bf6197c6618543043e333c145863b001619dc3438a6f1d6e12a40ed8c0b193e1f9c32b86ab148e1e821b3c0bb078a113c3c283330e4616cc1c18366878b11dc355857b0fc21e846058656869f1184096423f8ab2159c2288a5283f7115c0fd4109847e00f40818109043a1b2a102ca7314f2123c2ec82d5198617ec2a1821f199e0a2c31d800b0cee1a1c6468a6f1cae02dc11f803d00be03ec6d18c0b183628dc355857b0fc236bc34483fd0d2e0f340f48db71b720f14365400794ee02d40038563019629a44ea83d300ca041448180b712d5001e05a80cb14d20d3c481810507a6032c5348a7701a602d406884b914f2128c0a78a730532081422d8007120e25ac28c8855015a02dc4b789a704be240c233846104ce03fc0f684c50e6d0816486890b11b208140b6896a840b28342298a6c80cb29bc0a782990dd2034414e842b047e0cac05d80b7020e240c03281190c69019621e843b087210fc102820700ca0ccc2628457008f011c1cb442b820604244d3434f816e25aa003c0cb14d22464493845b14ee034c05a80d1097229e4251893f029e29cc14c83db0c6a102421e843912d605b405b83a70c3e041c481899901fe0eec00380ad085612cc233834e8947230447e44838b9625aa1f2c48f0ac6131c30e43cf891e05b4266861a857328dc15c43c392320eea1c6c40914c50e261b58a76833b171c36440b5854202d453c83d7060902d605a83d312c1))))) (q (q (q (ReplayFast.packedGroup 6 0x363c02a8a770ad214140058ae9100a0e1c66886770c761a1c5378a6d0b561c442848e8d19ae123c0348a7514e6001c1db80e318ee030c0228043004e27f44c38a6917e6306c2bd87cd0a8a1dac0358a17103604ba035c9870ad2322c0358c0b059501ae6c787e108d204b475b858909720eac03540cf819e03ec05b82690ded03ee4818a6a819f363c282800b19a219dc31d868711ae335c5398a75095239a472b8df30666041c75b87331986277407d84730af61f8470b80cf14aa0fac4e284fc819f1e843348667018500c604280cf121200c425c897d0a0d04be48f8184825b37cc6c78a7314ea12a47348e571c2e1e8207dc333152a278407d833d09ce24ba083c591086903ee24785d90b12121a02ac05501a229aa059c7c30fa62a1202ac0b300aa04144818a6a816729dc1b580b700aa0cf4003829d05320a8437b812f0a5214d42a08969096211a42288439025a29aa02bc5d912d501565358e1705ee1764247858914e60b542398cd7100a150c10f8cc3199e338c67b86750cf201a453a850f029e2ac42e885c31d6e12a47348e57000e11a46f9829d052a0a6415080cb14d2015455885d908d205b405b8903020e046410e89e1087e0c14537805700be1ce43df83ae80ab07fc37b826904ce0c6c0ef80b3065e015402f80fb066610cc29d83db01fe0a2c3558667090e1e542bd866909ce26342cd82d1104e0fbc1f48d8f0f420bec74581e707650c6e37b826908d2240c0838119043a27844e4805506360452197c00708d20bec1c483ae8637287c1d74305910a035217bc14f14d625ac44d80b70232240a034c069053a0a8453b836b0abe110a034c06914d50ae641a89d884db29b43188544849320dc4ea897a848725140ad423f919a0f6c4e1422f87be1b92108c6890d1a28546d742058bf6197a073c0e7022d07ee537816b115107ce64a8aa883d7085c4bc41e986de0c6a0eec945132105de1b88394829b28642e98a75128a0ac207fc5d907b6162c33540fd94b629a206bc48f128a0c12066cce319ed030642a846e80d3034c068893f14ed001e00382a114f2172c1d04007800e29a40658a6a80cf285c51f403194e617fc34585f0800f29dc5358299015a019c01880070f2a1e4c29b89e514d9019e53a81670e76240a003ca73029e02b406880d3094600c4003834905420a6414a80670bb226244b5825f134e119423384611b460f4c6c78069100a150c10f800b0516334433b863b0d0e29cc4a284a9029e02b470b8df305420a641ea890302ca02dc746853b075901a61978267098a07ec4b48a6d03d61cfc0ca89e50fc60d6c48689270785019e539894514da06544f2835b069e1782032c3db07ae19aa023c22103a900c606b8065047e011c42a890b08b6241c1ed8a6d000e0814418849d0e5e00c40f98a73128a29dc537829d05321f341b780c114e6077c3c98447039e1ef40b6806900ce033421840c191a618c41198a6b0ab6240c26a81650a2a07dc36e82190182189c10883330b65035e53480cb14d503362c0879680cb011c07e806503be240c5354065847e01941948a6d0f9a011c07e8331000e08144188855093a1cbc53b882b14de0a7414c81dd0c5a18c41198a6b0ab6240c26a81650a2a07dc36e82190182189c3c082110a35019653480cb14d5011e07f804701ae08fc1e98d8f14da29cc0038205008e26042298983029e07cc20f8ddf191a141400588050516334433b8e8d1c2e20c44158df305420ca405a8c770cbe11dc066823f064629b45398007040a2604229897d128a0a840a8879511b20d9c50485e109ce0f5c2cf80cf00c903363978537141a18c41198a6b10e6221c0658db91b46019406640d794da29cc11f8007040a2604229897d128a29dc1508a6b01a6034406b8007040a20ac539899f0a6232346058a6b01962fcc51b823f07a6363c536898108a6260c0a781f3083e377c282800b100a0a2c66886771d1a385c4188df30542051c3978537141a0f6c318823310e6221c6dc8da3029a033207fca69019629aa06bc1510f2a23641b38a090bc2139c1eb8aee819b2bb40f440b58f0a1c8a032cbf3047e07cc1918adb000e08144158a73133e14c44c18e6912fa3a34402828b128a29dc254814f1be6395c14c80b5047e0ca41918a73000e29dc5378349029e0a8414e8299052a139c50c8a6b1206059405980d7131a092428483ef07f2099c13681fb00ca278205ac0b507a6363c20f8ddf191a14140058cd10cee385c53784951d6e177416a83db198618ec6658cd70e7216bc6058cdf0a7a368c15c40b5920629aa032c4610d9d011e1028a6d14e608fc4a2800714ee20c4150829d05320a5403288d90e5e033405a833101fe04d40678a6915b60ca40bb83d314de077c0b28537141a19ec318823314d6159c284855b03f607dc37b86cb0782011a0bbc90314d502d605a80cb14d5033e5398295097602cc51e40b5819a29b4102823f00ca23641ed8a7314ee29bc150829d05320a5453483d3016a151c29485670ab205344a28793088e05b437b81fb12d20f04228839c816b08fc53483d31b1e2fcc5368007040a20c446c872f07b6053c0f9841f1bbe3234282800b100a0a2c668867714e63a3470b894514ee20ac2548df31cae0a7414c819f198611cc31d8687019e053437086db19ae02d42fe853113ba) (q (ReplayFast.packedGroup 6 0xa4e14986b68423209c10843e5904e36c21eac7e104210f3e3f08db0878f141466743c58a0a3342005c5050015087e10f8cce8787087c66843c1843e002a1d7c5390cc90e8629c8666873f14e4666439d8bf61982165c5fb0a8507f60fe866085830b04165406d815601b20d8c1b10c31038e0718a78853f0b0414f43958e221f8c3e087bc870f25541c34391815a244a0f3c1e714dd0e261cf8a7883bb077453c4229845229e216ac2d514f109c61388a7485870b0c53442ed85da1ba21bfc71d14d50bf62268a74814b029453c41278bb2049a0c4c5d9031103ae0758a688557265c53c428b81a60dc40da89a280d701ac53c426b908e0bf2126c84b094d030e4248824816f02dc53b8d010a0a0e541268aad075e0a2c0fe862b181102de1358a770186141453785fb051602dc15586d514d50aae15584b8816f29dc0618a6f016e17ec1458505055502de05b86d514d502de1d08d8f018609ac1bf878d14de02dc539814d0b4229aa1bfc48f039e29cc000893d11b229b432c89bd10c60f0a155c389075e02141688cff155909ae1d08d8f109229ac0618505074229bc53b83c10bf60a2c1c48a731b1e09ac492806909021c82135cbf505560e741688aad19fe032c17581ab0f1a2c6c00a8297012e09ac462873307220dfc53a85610a5d0f0e53687c50bad0f061e085fb05150f066808505071209341d78aac855732345358c0b0ffe28da0aecc9502ba2aa2061c0c314e229b438884d68187030c53540fb8cee03ea061ca770742363c53680c30bf6150c10f8c7708f20e2431585ab19ae0ebc168857b130e11dc4ed87110782233415543c185560f6c46c83c108d222621e0c0cb0e3a0d642ad85d30c8a0fb2155c925050d030e5368c0b03fa150c10f8a7719ae0e5415581ab01fe030a155c2ab0c99030e0618cd10c76261c57a42ab8742363c5368a7714e626f450c86eb01962b3c2f783c107b6230446b88d90e1e11641e185e30bb20aac3e28297012e0c6c07b811b023a2a044ca42ab94ee2b3c15543c381961e3417282b706ad0f062f78acf127a0aaa1d9caad049903ee07d824c875f334431d43a18742087c2fd8542875b335c239867887430e54343827d19a20e821d5c1fd0a850e861458c0b03f909ae46083db08b2025c53980ad0812053407984c3018b09ac062439d99a233342bc427d99ae11cc06640938236024c07b415d84fa113c3c2815c872b335c00584730cf10e260058cd10ced0dce1ea837285630ac42e989e280272a9c12d853d0892093a006c01300190e1e37a844c81cb1bd422940df8612037c0724379900e168c2be85308577159c15d43678d7a22fa083c023020d0d7e535805f15490d6653580ad05ca2a0444e435594e6245c371897f0bf90d0e17482e309b10cbe53580cb05ca1bc2196cdf304350c6e02585f28337377c35e863e830f061c0cd4305835a14a217bce7b1cfa26c426480b514d90bc63618aa6853b09ac21f86328533212446b82fc852b29ac065830908490a362d4806b002a12242cf42738bde2cfa12dcaa7149e2854336403185e200c2110ca6f00be15b40fd421d94d2025c22c82b7082507fe24485ef025d079e02f838a834729e419b8b371435067653989bd0a01065604684b8831703443244185983a306c40388330ca904be1eb819c825b29bc02f837882330b942af846b0b9e169a08aca6b1296028412d4107803a0cf421b40ff94de322c2d581f281f718ec55640e391a216a403540cf94621d42035c4e515f60d52034c92508fd00d62348a64804f29dc01382a1053a3a340678a7300d229d44028543043e002c70b806b006a12a47348e57029e37cc00385250cfa15a453680c3070e1f34668863b19ae19dc23989870af60b445ad8aed1d6e038c50c8a0b1422330c3338669104e1e8449889371b1e0e14320854481c7053c0138a77019e29cc0348a75128a0a8414e806b006a29b47348e8d0a4a15a440280c3070e335c4c38543043e334431d857b001619dc1688b5b15da107c6ef84730f9a19f472b800708d237cc14c80e307b6241447f88d701f613041ba40fb8e7e06542f182b114d60d6c26e80cb015a2a0409440e39d6e251470b84a9127a0d1466187950f26199c2cd86691b1e118a067c2a1004e0df2035ca770542009c537836b0ed10156199847103a500d653480cb14d5009e0138a7914ee124c24a890314d500c62b785c4804f0a5414c802700620154539814d0069015613486f70172083a01aca8114d500c60358031076e0154003846914ee2ba428480e3008600d453580ad022901ae0a7802700aa29cc003846906660eac3e789e101fe269a013c02714d9011e1a1811913c1009e013837500aa29dc2b48047019629aa023ca6f13ca29a2018c02700aa158c0348a7514e60a544068a6f14da26f438880310f4e1eac1ba82730c5e29ac065835f06ca00ec0c5804680630154539848f101a29bc5368711137a29dc0348a75000e0a5401880cb14d500c6534835f124a1f34320873f013629ac19683650d4a1f943f1822101a603440d184ab0ede12e43a182190dce26340ea83c70519009e53b800102ae0564247806914ea29cc14a800714da235c0138813090a1b7c4de879f0062166c534402780aa29dc2b48ae9100a0e1c2848e8d000201a40038469029e0a5414c80cf029e) (ReplayFast.packedGroup 6 0x172c21287d712de046c0a7807f0646018c02182f485b72a6c20480b485ab29ac2e585bb044e1d22169ca6d0ab60b4c1eb8469120e091439e42d394ee15cc1668a7514e629ac1eb84250e7a172c37583d70f8e28645aa82450e2a090c0938b4506660c1c50f800300861a0c31082f4859b29dc244855285770aec5358a6d0d0a1f1c5398a250dd60c1c14942bb862629e2149c0ad0b961d22147c3db121d09fe386826081bf247c3e380df062d045e030811681cf1fec48584691159036e06d80e684e321bc43a890a843729e44a282d483d72a4c7468532836b29e416a85db11b21b4a070c949088d0366174855b01360d4c06c80e1022d046e4818a6a814329ac050811b083106be2ec84ad09f9069600c880e8337211c23c40c3919a030a0cbc3a11402363c53386910589048666b8473113d043621a8e5c81bf048c16c409188e623e2019ccdf005f11cc4da402d86ce23d2014c1b504e206b430781af14de29b42d58c77045a03fc64581b514e229e40d68c0b15ba2a6c67f83c30c762ab41d98cd714d63adc017802d005200cc0eb83750f1a235c6618473152e10dc50082111b320f9413f8a73129a04340f5821b07d6066c42881a51176191c418874b1bbe379c6ff81970d3a0244428894d11ae29ac0908a690ce6037c22c83b0812305dc517832d0ef20b841d482e7012229a20d2c8511d1a0ee46c784731986235c66b8c0b14d616ac67f812114d22fd433987ff023a046c14988111bd2395c70b81a482ef05dc243412194e21de41d440df8612048408f87910b82173c52284e7012e225406f82cd076905de4b188ec812305dc2888090833729ac426819a843715246c78851033507ae6cc885105e215246c7819b853211e41a38a74821b06d467f8a7114f21e340d78c8b18ee29bc6058add14da16ac11680ff1536330c21b847319ae2a5c5008d991b4636ac17881d714da06bc53781b514e229e4539837510a23a3467f878d191631dc6058add0b5608b407f8a9b198610dc2398cd7152e28046cc8da31b560f0c31d8aad076608441f2827f0f2629ac75b83eb021a363c36f829908f229d46f980ad0ba637f4366869d16be11a470b81eb043504360da8cff14e229e43c681af191631dc53781ad18162b7453685ab045a03fc54d8cc3086e11cc66b8a97140236646d18dab078618ec55683e507d6075c539837510a23a341d9821104fe235c5358eb7005e00b4014819b10a229e446b8a71075204342348906821b0ba453580ad0219066e5348bf50ce60474079811b1bd237fc34e828f1176066c0cb82e11cae0b9c07c86b31c2e23d2147c7ff14ea11cc66b85d30f2213fc22286bf051e0b6c32e8df314a2377a10dc21b09ed0a3e7088e0b05a60b842784271836a29c4536802f00521f34534880b08b22c2a135c71b14f108de23489330896138a03ac021003e006416787c50f9a01d45344203900e08220bac85508d2241a0b8c85508b624220acc25f0e920ba43a08a6e82af365c1e740f3840a2a5c5008da314ce061416240c3924a030a074cd990a9101ce0b6885c802729cc0ac815506b6214448384690026055c2bf828708b62d8c198826b0e1229ac1eb8715087210f400a82ef0b960aec0568aed045e03cc25c849d0666016411b842502561312009c0130b520f5c2448015093d004e009801515d9004e535801302ae05642bf401394de20c45398cd713aa09c42548e57092a16442c28e691916002c6d1800102aa05646f9848106b60a64384874b09e6363c6ef841f1c2e03a4030890314d22fcc67f853115c60b2c661851f13660eb42398409043e10fc6058377019a08241f78203155a332c54b843707aa271c5008d9707fa07042a486971bfa3a3463b8013079a01ca074ca7302b2055424a8001093a0d6c53785890b221c2414c874b015a12042c280e908b6129a074c40b087614ac234828f06a205d40748483150205c2074c0e905e605b4274847f05d227d426c8a6c85e7006c25888da81d311a4056833302e208dc1c788db0a6a150417980e9156d129e0ac815506b60a1a24ec48914ea29cc3848495061e05640aa835b0e960a1c22d822e8903055c0ac8a0c88ff20c406a436786ce066a1ecc3d913590d5e24789450a4a211453b42a794e20d5c56782a685db1744176447990261b4223bca61139106b60d68a6c88e339ec4d78e7c84ff2be413f83e888df0e7407f8c78868f0d1c2e98465137d11ae2d5846395ba2a5a1f7cc8b07dd069673581a488af2b641f6827f942a36aa11eca6b015a08f202dca6b00b609fa228ca6d137a14b2226c79509c1110e535811d0df10e761ce8aa9144625641024437959211cc4da443591ea11ec705443394de017c17580ba886331dc0fe442b98ee0e82212ca6b05de228218eca750abe0c72096ca6f05d604b220bc3d70519104e2fa8a6c88070f0c31d43ff9cae0f32146c5c90519027e3ed809e87f3081454b43f1842e16c213dc945091e29e42e3841684f3017c13d41c599ae11cc0e1ccdf15f907066c78ad907da14f46d5844904f2365c54d8726837f070c0e081bf038a0eec12141fd83fa2aa4511895915b90fbe1d58c95144603fc63c8adc857b29b463b85ab057903ee33a80fa87670f041e186770c760eca094c2e9025104264a2810887db371c51d43eb9b8e292a1f4cdc70d29))) (q (ReplayFast.packedGroup 6 0x463c688d911ae0d6c3af801103231c641fa418794d6192c0e082c281532a9c0d682f0814302a413c407b80f61d8c535406b80d602820a5c00b075901ee5368a6b015a0bbc53a819114e601ec3c6814b029a1bac39988d911ae069a03dc19100f629dc00a818715d906461d28a768257232423884a081af064406b812a80f701ec53a876314d501ee03d8a7914da09143998a728387061412740bb83a21cbc1fa407b80f61e64534807b0cfe02ec5368a7708fa004c1d2407b94ee01ec3c683a480f729a453b80bb14da29cc2e586eb0f8e070c1228013143211f403d878a83870e9453b41c188b603d205dca6914ee02ec57183a4817729b40e080bb14ee15cc3c683a4817729dc1eb85cb0175070653c82450e6629ca05dc56914d6017c23282ef01760e2c212804d152906263f68785031106ee60e86c11835041608281ce835b29ac60581ac836b368c578817c8147028c2a741b187b612620d6c1850cb5067e6cc8dab05e106562bb89768327363c533418399da09bc67541738046008427f416182c205cc41d417b82f205ec41d415f8032006c27f40a182be028453b8a790f1a15ca0becad90aee005a050ca6d02be29e45348193012e29dc3c687c50dfa1bac0a6855b14d60e4c0cf80ad08d229d439983db11ae23643978195034e060c0be814b12161514003845b099e02842218994834f1cbc4a9816d04b1067e53b8a7914321e342ad8a6b072609d43ac87530ca619441ad8175077d06563ac865316ad064e53c878d06ae08a20c8cc77073906264b8820883030ca4104415f94d229dc535818715d904d639d81ce824729b463b87ed08c5045e1ad890881fb096c6f340df8f1a29e2019ccd70065035e1cf8c7680d729d40358a790f1a04d43e387bd030229cc399835b0e2e29b2035ca77026a1f1c0c4806b0bde13d430881810f12085c2d8406b94ee06240358a6b08d22d6c53a81350f8e156c573842505de037c3eb817d14e61c2430586110b96240c1f084930b2501ae53b818901ae060453a81350f8e29cc384860b0c22172c0d68b5b000e0b8c1eb82ad047201aa06bca7516b61a143e3855b14e61c2406b860b02be075c0be8ac302ca0b6407e8a6b0606048c249811681af247c5ad8a730b961a1409a87c70362177c00382e3055a0adc07e817d01ae1a143e381350bbe06c417182ad056e03f44fe817d0b96156c42a860503220764432830115ce29aa0c8c27f1419035e147890f01ae098410b4189831229dc00a83a4831329dc0c4878d074906260c88a7703120604536871706b60e920c8c13514ee06242ad8a6d074a1f1c0d6871707ce1674143845b0b960f5c2d4849f071a124c24a819108d2255c3eb4191920e051c003885503b2014425c418994ee06243c683a4831304d43e387bc830f1b540ca415f93ae29aa0adc78d16b1053e54d81c4826b004453b878d074904ae66f802e82532a9c1f5411b829e183a073c7ed0a61005e6cb801681c3363c4e38457005e365a019ca9b0065036e54d8ac881b3152412d40c194da1cbc58b407f9996070a031c8a30c45005e1f28456802300441d28a768023018c5358011030629b4174807f0f5a005c46c835b063e0ce40b680ad14e6053412c4017802e018c3998a7280ff29b42ad875d002e29dc2b9807f14e5018e5358a770ae61d742ad827514e9005e0088a7714da29cc00b80c10022005453585731202001c0318aaf05a903063e38a1914da1bac53580110ae600540608a7503060ba405685cb04b205640b6830701c2061c143401794ee15cc00a80c114ea29cc36b87c7092e09140df815b050e29cc50c86eb0f8e005c0c8879d0cfe283200bca73128a249c48c8751077626dc2fe4011802229e453b8573057629b43ae82e90f8e156c5358a730dd6286403f87ad01b21ccc10d894507b6236446b85d9037602b44ad80db05422afc3eb816d01ea254c00b819304d9036e3ae855b14da004453c857314e601fc10d8a6b015a176439988d711b20f6c3e387ad0dd6036c065800708d223fc11b8057150204a44b340db8f5a29ac3e382a5044e049a06cca770ae629ac13a8a7480ff29e450c86eb05d21f1c0a58245036a0d1413581bb092219fc3bd81890f39010e2348906802f29cc53a845b124e24643a8819f026a26dc19883bb150a16cc22e844102da1e8c0d34011857629b417487c70ab629cc3758011124a19044de845101b21eb413880db10d5004653b85730eba0ba42ad815f01ea00443fd812a802329ac0af80f514ee0f5c174855b15ce02b42e584250fae07044b7811b01a6053c073801100fe287c1b7832307e6010c1cd4011802e00420e0c15f07ae29b414382450e79036e3208331102611f433f861501b61a8a0afca6d14e6395c3ae8c8d18ee302c0fe8add057608b4174855b08b6057c53b85ef095e1c5c6c7800b078a19dc67f8377029615cc5358ddf19ae100c13a8aad14ea39a41ea84a907fa07dc53b85ef19fe005475c8e171b1e3a341eb841f1bbe11a423289071b4616944e38df30d2e0f3435688171d0639cc07c892d1c1e37f40e0845702f61eec6cb82db0e4d07de09585a51266241a0afca7705a6018c1698a770ae629ac2348aaf000e0b52095c4250bd6179453583d70e2a10f421c8207065607dc367815f025601fa031ca6b07ae0ba42ad8ae7015a) (q (ReplayFast.packedGroup 6 0xb1200fc2e5003e00843fb8ac708ed05064d3833d096504363c8810c800f001c1d28a76821b1fdc27f40a994da31dc2d583f880f3067c6f3400794d2001c48f88c1050d01962518b2b0625001e53b83a514ee29bc0868a6914e6001c0328df314ea12a47348ddf0596330c10f82cd0c76332c0e2847319ae01e46c78e17083e2fcc165821f059a18ec10d82d104f20ff46658cdf1b46322c5378a6d18ee16ac1028a971d1a2b340da8d970f6a36ac054892d1bce37e41508e5680f329d4424824d01ca29b2032ca75128a29bc4ea8933119a05641408a6b015a01940b6894505ca09641058795028d01964ea883714da1c440d181ad0eaa1f22003c1411be601945348a6f14e604340038e171bbe0b2c661821f059a18ec10d8ccb038a0b4413c83fd08e6335c66f8cff136a06d420f8699191629b463b87cd0e22279424b81a3040a3a341ad8597031e363c6f38079032505060038a6f14d204344b9827710a20dd42dc87cd14d901962d4801509122baa003ca6b14d20b941308855109209b41308853021a21441ba8b2b000e0b945348a73119a174c0a087910e7607c43e784db121a059c0b689271232073c14584fd08121084032852314da28b45148a6f0e220e541c28361139e18a2136c73b03e21f3c2e983910a32198c0b3879104ce073c14584fd06660ca41a08801085a0f6c2338461050a131425f81910bd22a0a130c2e504ee1cec0f887cf0ba6059c3c881cf051613f41998341085e10b41ed804283271ed449682e70d720b7c6fc88f7032501e66458bf319ae33fc6618a6f0b5601e20c7cda31986067c0c781208327397c13082710952395c73582bf0d89043653b83a514d6385c5378a7314da3a3453b8ddf0596330c10f82cd0c7634045568ccb191631dc10285ab086e06d407d827907fa29c46d1841f0d3204346f987b5125a0b9c090819f1bce37e447b8193002a0aec72b4193925a0b9c7468a7714e209fc53a8e6909520b0c1eb8e57051904366ef82cb1986087c1668d0101f618ec556827907fa332c6458c77040a29bc53685ab086e06d420f869914e2385c5398a771b460484172819f1bce292413681ff0722155413484ff021a09dc35e8849032509b66ef82cb1986087c166863b1a022ab46658c8b18ee08145378a6d0b5610dc0da841f1b4604840cf8de7149229c42398cd701f609e41fe86991c2e29cc7468a6914ea39a44ea8945095228bc5218281079605b42988483058623dc13686bc84ff02b453882e503e21cec0b3866312060a8a086c92d05ce3a3447b810d1cd612a41358209046a09fc0fc426d97e6302c0ca410d925a0b9c47b88ab0d62082472b823504da3a0c254810c851b3a3453b82bb1cba0a341308a751cd20afc25487d484e309ac13841959b46065416242bf81f21ac42548e6a8577397413082bb095203e415f42bb94ea39ac0ff86b11cde082474282ba85a714c41d0424d849a1662166c2cb08dd0b0e49682e704d622ac15fc2091d060aee1368234857329e446b8638854b07e411a42a1941e3a0c29f869911ee0f3472e826b1cde0f420aecc770739033666b840302ba0332101ca97040610aa13fce5704fd0a6e0d582cc821b39ac53a8e831d0a39ec73e87e91cde13ec086407b80f629ca13ac41f0d322924163827484e30824138428f83fa31da13fc53f1d06093e72e824e84f3368c347857707a909d6356892d0412283c138c2351d0609b629f81f884d70fdc357426187ee39d207cc0f90d5d093e07c8e74848b37f434d4239878219e211bc6750cf1086e1e086768017002c33b42178cea19da104ceb70a95081e75b867083f33adc33741f79d72152a0d0ceb90cdd051648381a11211028e0a280a283a30ae40e8406d956201b20d3c55d034d06b61d48a708347113453840e3919a038a0cbc5e9057d06464168a76830f04441d74159870e29d20a4c36906e504461ce839e810f021c0e7410587fa1a6203dca7700f6041453540bf829202fc0e941058ec629d2060c3c903f21d8204cc7ed032d01ee008815b074901e66058a6b030603ca035c45913290046008876314d5004600880c114ee01ec0d5806a802329cc04c878d029a01ec1718a6914da00442478a1903621bac53b8a6b015a26a45ad811100f2120c22d816d020a0a1a088c07b14d602b453980990f1a05341718a6914da29d4008848f0e6606b4300816d04b1041622981ac80f302b43e2878d0b0a124c4b7890302b20c1c03c809b132a0a2c1c040c194da02643c68a750022123c53b807b0bde0a6c15080c114e62864375809704361ccc0d884cb11b2235c39785d914d6110c0568057150226a40b6833312a618d40eb8104818329dc03d85ef14da026453a8011091e29a4539821b0e6606b4300816d00ae29aa04cc3a514ed0046008809914ee01ec0d5806b8c9a29aa008c09914ee01ec0d580110ac21492008ca73030e1e3453a814d00f60b8c5368a19013201ac4a28a690dd629dc0d58aed04361ccc46c88d70e5e0304088833b06de0dc40c880110f6e077c0d1825881830d5406041a381560c3a0c3c37d013329cc53b807b0bde29e450c878d05620a8414b8a6b015a29b43e286eb0ec625ac540874914ea05b418381a30e66114c04d83db11b206b45068a690132061c0d441c18ace0bb20d6c8d9141a00420d3c5cd0b4d) (ReplayFast.packedGroup 6 0x22ac3588209046a07e41328e570fb100c617081f8801b29dc0068015074900365398a7714d2172c53580ad001a1d8c1778a9d0526275c2de826702da08941d28aed07ae124c536845300760dac2b48031027e2d2c2a683490872131418281a3096e28344fa89fb01ce187a01dca7314d600344eb816d14ee172c54e8293044a089c1d28a6d08a629a418883d715da16a41778b45015a0094009803b06e21484187851505e20764047823108fa02ec3f989fb0ab605d4195804d021d00ee53b8a6b001a172c54e8293044a00941138a6d14e6368c5348311083e0f5c2d48ddf05960044661821f04fa00845a284ff0ec639a417780ad08e608e466b84a91cae37cc70b803b14ee2bb424983d70b52240c0d58ae105e2014411187f2807733fc55682d104f22ca41e686ad02ba1df44da81b505be24b4507824d04b60a440f58e7f0fb223dc6fc8a8d0fe2363c492803b06ca21243f980f50c2508c64f283750b71089e53b83a514d223042d842258b960aa4130822507c2124c2cf400d94d602b42e58a7314ee29a453783a5082e2bb41eb8493092a089c0038b4b069229b400687cd0e2204fc2dc8a0513ea05b406a400d94e20034138413f815a29dc0068063027e08c2113ca7714d22b8c172800d1206097c11382ac85e3018c1a742e1941e0932005c02300150b5e1e3800a804705741e2401b8046006c17785cb015a2c9a101cdf3083e0b741dc820282c30bbc0b9815f02c213fc0d7847703c60b5a004c935001108e666b847304710926499824882172fcc0ae8a6902161f7c06d405b85ca016a002cc8d17e631dc102800485bb368c0fd820305b315dc3f842a39b462a4414f423187ae172c15140fd81d203f206bccd717e60574534803305c2035a0f8c1f1131e08c20e1cbf300f2070c54640799b4601e2012ca75004a105c53b42a7856a335c1478033058234040088c8a853f04a42bb81c48317062c2bb819484eb107c0f84215853e21a46cc821484cb3a1455942079d06081a12dce83084d09367418ab2848f36641f241f79d1a07da104ce8d0411091657c824484630fa4122420395f21a5a0fdc3e90d2d07c61f4869883ab2a6c2bc41c584b60faa0cac25b1bd1062e5538de883130b3c15b860e81db03b45344187838a29c20bcc18914f104561688278821731dc0c3410394da1c444938919150a0e144db8412801b06cc3318903001902fe4998a0d120d029e0b6880880e31d8c645406387be062a012ca6b004a29a453a8a7700c629bc3d4816b05de15840538071004a29e43c987950afd029e2e9870304b207ec053810b020624fc05f406394d200940388a79119a29cc143827712e624cc493891910a20dd416a8a2d145229b413287cd0e220e141ca8a85139e26dc12382310dc214dc1f181d51356018a070c16305b902fe1778a7502d6158408a84df017e2c4205dca0d017503665f98c77040a335c6618178803f368c00f402b800e29c40d585610a4a122c015409998ee0e741658403155a038200fc0990329006600c801e804b01c453c8a69004a22f448f8286815329bc0b5812c804b29b45388a6b05ca01c453c8a7314d209dc429885114ea048c1018ddf1a0229a453c807105da363c1658a7514e229cc13b885310a229ac1728123198607941bb821f04fa2ab41ea83fd08e6009466b8e8d14ee385c73582bd1996337c4da80171b2e07c46f380d914021d8c05442038ec6001a0f8c2e51cae29cc13a8e7b1cfa132439d80ad03e213ac3318167027f240c126412394f228643ed86eb0f1e027416c8404804b01c453c8a6905da009453b40ab941a09da015c02b000d01c60558a6b14ea01c43b1800680e301c453c8a6915c629dc535807114ea29a40918a6d13ca29cc17280ad0ba629a43e38a790f1a286415c86eb04b2097c0b683070cfe2d5a091ca6b14ea1cec2e980ad05ca059c481825f044e0a9a055ca75068e29aa038ca6f14ea1d8c535406d88ca017c1b58382805729c453b81ab0aae0982012ca750ba629bc53882e302d6096405580710ac206ac4ad806d0fea123449f802b027e04ec18780250f9614341cc40058246001410142ed924a0d72170c4490fda0de202dc05b14d50a865388ae305410b7e6f9841f0f690b5653c82d50bc107be50889b903dd0b6e53c8a2f128a285c45e848685b319fc057c0af060e0bfa16acb350bb50b4e50583848587057c0b088028223044466f42bb8fb61bac18342a388ca2a0454a404191ee010414442019be6107c10042a1802229ba146c2851259027e04f8a6c85131af43214285883e292213fc493092a09fa010c019004109fe331827194e2240c3d8418f85ca2bb40f88493092a063c1a7402180421ca45618a6282f328040bc8005024509b6171873884c329c4481836283131e5446a85e082f3330c66b847304c1034e5f980d281cf222c48340d381a6201c6618c77073a332c536843701ce05e40c4412398ee2fcc534812305a5039e6618bf318ee0e746658a6d14d2034c073843684c3080c500424d869a295a069ccc318ee061c23989b4814329ac17580d10141016e069805a8437335c23980a91599079610f821a838b1f3441c419f99862fcc5348a6702b205ec0f288670d25064e16286bc82b3330c533817302be13fc1448158831f240c02d40a9991602a45374159900e)))) (q (q (ReplayFast.packedGroup 6 0x1c0429785470a8221f4209831b0ff61dcc353807701ae03aa04fc03b14de29cc53b8a750e7629ac06582e50f9e02140b381cf0222027c10e411194ee29d4088873b010a00ec53781010f9e02d45368a6b05ca29cc3c68167039e075c2e980e7016e322c63b8c0b15ba08b42d581f3078a07540a7827919ae368c6ef87ff0f8a1c447358e171b1e024c018854710fa0b042098bf50e7e1a9c3a38651022d035e157810e812729dc39d84590196035c0b38191039e0a5c01f828b1502024c09b81d2822309dc05a410f94ea1f7418e8163067d040653b862b14d5020605680808137026c35080ec81cf021439d866281af0b9404280ad02ce0c3a066c35b068902d653b8a790bde16a420740a194da31dc23540999572016a03bc11d008a0edc03b4069849a09942548e6b0fb100c66f989c7083e1fc40fd8e5714e600c4161800c802303a407e8275051a0042032cdf30252091400882df1259016e6f9841f09d900461e6801080a3032c535404d82a60c7a01dc03b14d500c66f98b29002e00c2023c0e9038900ee53b807b0c5500ce0348596804f09d41e68a8d051a0042011c68f07aa05cc0bd80b5029d004650780f900a1003620f8df302520b7c49682e7151a039a002c025001a29e4534800514e625145388a6d0b6e00445358763009a17640138795141a008c53487cd004a251402340239b1e385c0068a79000a29a453682a114e601340088a6b0ec617640198c8d0046107c6f98ddf0596330c10f827d03ca33fc55682d108e6335c63b839d0efa26d41088b291cd2005c3da892d05ce00ec47b8df901fa302c06c404d94d602b400882ef000a29c45348a6d0f9a0134492884906ca03d44c9861314b9013670b801114d6008c20f8df31bbe0b2c534800d14f200141508cc3043e09f40f28cff155a0b442398cd718ee0e743be89b504222ca43b18e6914e600942548d8f002e1ed449682e70d5a082411a81f9049a283c72b40478bce0f4c14c81ef06ca1cac25585f6806729c453487cd004a29e44a2823111ae0282013ca71096e1c642c34023801a29e45ad8a68802300145388a6914da1f34012800d14f20a84539894514ee29bc003871104621f3c1b58a6b035a235c41882990e96191c23282e9068e05dc2ec8187034a050413482fb020226cc1cd400b9b462bc416e400580160044002802706bd00465368025001629ac0068a7914de02b4002802708ca29cc29182e514d2251438880e513ca08f41ad814104160a1c2ec87ab124e2464243832705a60c2a005c005008e29a40068a79000a29ac00880231bbe29b413683471cd211cc66b8e17083e34040128a730952395c1dc8df317e60b2c4ea85ab00ca31dc15e83c30c760ecc5568c0b02220ad44da821116520f343568209046a07e41268a0f125a1ed40058ad88047247c4608286802329bc002800d14e6009453685ab1a02322c01182cd0c762ab416583b314d60d1c7348e17083e12a472b8df314d231dc1028033042200446808bf305960b341d98c8b004618ec5568a6f004a29b42d5820500660844002800d14f229cc53489e514d60d1c73482e5015a11cc66b8e17083e25142548e571be6285c026881b1816330c090824704060f343568209046a07e41268a0f125a1ed414f80e9042a363c0ce85308023377c59483cd0d5a082411a81f9049a283c49687b502fa002e00b82471b1e048404f8cc2800b29cc605805b14de29ac3b18e69004a12a404c80cd1c2e395c6ef8df30016008c13e847319ae05740088cc30efa2bf408a841f16520f34356800d041208d40fc824d141e24b43da81b5159a0012066c00d14f22d6c53440999cae016c005802304fa3404556811514d629bc70b8025001a12a43b18e691be60264534800d14f2247c46082868133377c20f8b29079a1ab404c81b505be24b45078207046a09340fc40999816323463b820514da035a032c02514d2307460d81bb06f21aec379876b0dce267c2b880990c11016e032800714e6003453c8a6b04da00944ea876302c239a423982cb1986087c13e8cd71c2e29b453489e50952079420f8da31be6395c02d80e507e20d6c6ef8287124a363c343868f16520f343568209046a07e41268a0f125a1ed456c89c715fa1df415e405b9cae01940038a73001a29ac01287631cd211cc1658cc3043e09f466b8e170952079420f8df31a022ab408a80cd001a016c53c40cd9bbe2ca41e686ad041208d40fc824d141e24b43da81b5136a1df4605828e814320c40bb8646813309bc0934065804a003453984a91cae107c4ea8da314f237cc1658a6914da0ef44f2835b1c2e1ccc680806504da0b8c53580ad0ec6013473481611bbe0af404f83c30c760ecc6c78aad0d1e271c59480a080cb0034539802514da29a44f28a6b015a0b940268ddf1816322c01182cb019a0b3470b85ab0472335c2548e57083e368c6f98d01155a045459483cd18ee027c1028d8f150e00cc04c87f105be070c03240a195b200c2032c92d1bf223dc12780ba809b009453c8a19128a29a43428709009900c61e68030809b1e3c15d804d0649016e0328a68809b176412f404794ee29ac53782eb0356079c2b4843300be0284232805b169e10940e7804d02920ccc02340318d5a0b7c104892d006208d2073cdf911ee00ea05dc26b00a3093410382a48077) (q (ReplayFast.packedGroup 6 0x116409282b7193e00f402284bb007e003c07b81e103b601f403782628057021c00f8097089e1124199834b14e611644ca803d07b21b54535401f810e11242278025000a007c1ed88cd119e29e43bb85a9091e038c2ec88eb03321fcc21487fb012a023c5068023158201b4535401f8172256453982f7089e1124002830d004a29a40438ddf193e328453687870b561e043c18a6b18160de401585ef14f20e245088a0b062a241c5398025000a29e451782d5128a01ec66183c717e618ec16b8c77040a29b408580a105a2385c53481ab106e054c176885106ea363c66b8d0107aa11cc06980d902ae02f407e8105149224b417380bb0512007c096887f04421d92015ca6b14e600140128a69010e29b42d58783126620dc483885310a200ac14d828705060224011812d0ed221fc0b6848f0c2e033c0db402b94d629cc002802514d229b42d5807b1942327c3c0878314f20e2451789451422282c16a8375050e246424d89d1064e03043f782f901620a04054802a81830ba43f540bb8176093c72b40b9800a21544998906811303441ef822f01120602058c18d0c19021e0438a69000a247c45c8286810f084c6508c9f041a02061718a6b00a214640cb81c101022a0a041c277000900862ec8020808b12ec1ec80868047008c1d28a76804729ac0118007000a233453b8a6916b60a0c17585ef07ae1024565828b05e1008e0418023056e2b5c04b85a914d629dc22c803f008a12e413984b107ba0c8c0f481310819020e011809714d6032c15b80b10b52116407b811d06120ca44ef40078136001a03fc0ed0465015e53c88d90f2a1782023c47319ae330c1d5821f04fa01fa01eca6b05ca039c53c894514d618ac02380c10172025c04180eb0182011c535862b010629e44a280b903be1e54506805712d6033401e81df0f2a02b450682e5019627ac48388ef071e019c19486ca807b17741ed84590bda008c53582e50dee17a4065808112d20adc04b84bd0366035c11584750a3a143428980ef14da1d341b6803c81df092c09e863714b208cc2ad84d481d7015c4af858308b2035a073ca7502d2136a06bca6b05ca032c01182b70272101c208823c819b29e44a2835b08be0fec2ee874b00cd020e53c894514d60b94011809703be0adc0b68165010605a4537820f131a275417e825704aa03343ca87ab094a156c32980350a6d033653580cb012e29e40ef82b7068a06c446c835b06b2283452c80f500961a9c5554047812e29e40ef82b714d618ac17287af01ae011c0b2808314de263438f80cc81af29d40b484da808f1ebc53c894503be25ac2c3871914d900460238010818306cc3268a6a817b2b641f68a1505b102e653c8a6b0c560b945ad80b9019629e44608a17012e0adc4a28709096a220405681f50bb21ebc1bd885311de29bc0768a58817329d40b484da816f02f405c820e816b02f405c824080f701ec04d404f809e044a057c2cf056e184203fc1fd00fd028e22c83290812019c0d840a188e62bf204fc18b00b501ee011807b14e102765398005004a054c4b6409b813a29c404d8a6b14ee17bc0318aed14e217bc13f406595b22a34032409d800a0094539815b074a29da04dca79000a23340128a2f14e62514155406584ea0a14032408594ee0212049cc8b014229ba042c02314e201ec5378a6d0f8a27041d24065879a24b43568a0f03ee019203bc93311722442020c04100b5019612681a1046900ee53b83a5004629c403d8a6f13821f14536403195220ee45464023804602d4539894502021e3450c803103621164158803b14de0e8c3e789d514da1c4404b8a6b019601dc46c835b141a194c0518a59087601944944077816a00ec537810114da29ac0658a7314321e34011894514ee1ccc12181bf10f6289c143839502060874178406592de0c22018c101004602d43c68b5914e5008e53a802303fe29da011ca77016a00ec537810114da29ac06587c50e2229d43c680231182250438085d900ca0dac2af8a730a5e1bac2a3854108260c6c3b9832f05ca046403b8031021e2104157845901dd01965398093007629bc08080b514da29ac17280b7191631dc11685ab03e60f146058add03aa008c5ad8bf5029e09e46d188c11282176419b8a7701961ffc7358a750f1a385c4a7803115460a9c0a88d8f15e21fc43a08395050e051c3f2891d08d204ac38981a7023e395c03280850a820302049c0b5020229d4536802312e629ac172803114e502160428092806328743e2878d0dd61b1c1298681015d008e53b80b5007629bc0808a6d14d6032c3e2871114ea1e3422c809f10aa008c2af8a73012e0ae4197823f05ca0d1c08c814d0e0214bc2a3854110fa104c0bf8773024601dc06b80f08047027c4248d8f10a621446d18ddf14ee00ec6458c77045a29bc53685ab03e60f1405a810118162b740ea8a6b0ffe1f143888e6b14ea1e3405b8e1714e61bac0a68cd7029e008c018809f109200ec05a8a6f020229b4539878d029a29ac429845901961f143888a75119a027416a81d911e2024c3c5809b10f900c6018808501260b042a3887d17ea104c39f86a70e8e0a1c46c895281370adc04d409385ca29dc3e780e70125027e22c8a77016a00ec537810114da29ac3e2871114ea1e3404f836b0abe29cc04b86eb065e08fc0a683470232) (ReplayFast.packedGroup 6 0x395c63b863b155a005c66b847305ca02a405689d501560bfc1348379056a048407e8285125a03e4001824d049e00b403882c4800f032404e8031000e1d8c5354007800e18ec55689c7014600bc3f84031804a29cc002803101ae377a018c47319ae00c4645876314d500c670b892d006231da076c09b1986081409040e58192060c4da40a3877229cc002802502520a1454680d71bbd022e0648473136900c604a803104d6000c126824f1cad00c670b8031001e006c538403197e6081406489b5181629ac04d8cc3152e2804018802d014603ca00dc02514e600d400280eb01ca006c04540eb810e0c62004c087001100f6043803c8127021c0494011810e0042026c08700990036043800c8067021c019408d810e0232045c0870115039e04382d481cb021c0bc4089810e0222014c0870051021604380848107021c0414067810e019a071c08703b9038604382288037021c00d40df810e1b1a052c08701490206043808081bb021c24340db810e06f206cc08708d9035e043855081ab021c0a38a7880eb021c03a4073810e01ca069c0870475034604384b4819f021c2b5406f810e01ba036c08700d90186043806080bb021c02e401f810e007a02cc08700b101460438050806f021c01b4035810e00d2011c0870045033604385d4802b021c00a40a7810e037a03ec087004a001441b8a73006a0c6403e80a70c35032604d8cc302ba335c3be40c7830626d2043c08714ed01fe162819480ef07c405f4041832a0102034c24f057e01a400140578632248c24380810036015c03f8a0d11ba01da061cdf3088a1ed204fcda30fe2027a060ce57125a0b1c032ce6914ea29cc72b84a900c901066fc8040817f377c20f8104817731dc102409199ae024205cc469072502ce5368c77045a03fc53785ab1916081406d821a816305443a2845516a5027e533809e81571bcc41b899f01aa09ec3fe408f94d222e449988fc80cb1ab41708002804f2b6403280268007000c04782088147026c0cf4033806629e2027c5a9009e29e2050c5cb056229e200dc01b103900c601880788007000c11a403b8076026a04ec09b19860b2c10f4095804a12a4539400383f2000c0d04009801229e2049c0a314f101960018064809b013453c408f800607da046c2ed14f1022e0558a788113030c53c408780060e92042c19b14f1020e14c8a7880cf019c53c408182a629e203fcb6314f101f61648a7880eb163453c40738dbe29e2037c3bb14f1018646b8a7880bb09dc53c405991b229e2028c79514f100de4608a78806b251453c4023929e29e200dc95514f100563c98a7880270b2c201827d059a087c03d8cc2801329dc001800914e602943c98795141a014450b894511821c240fa87ab0f5e295428780130a1605bc0a2828708d229ac490891d06fe1c4c17280ad1502156c08f8a7b0e5a08cc040804b0a6a0e5a009c003001221545398313118202940ba817114d61ebc1bf80cb0ab621540018009056e251450b803d11760c3c0fa808b00fd002600282db14e5000e53b8a6b001229bc03e8a75006e004c0118a7114e60bbc00189fb13de1e543c980ad013a2b940a385cb0069000e0018009018e29bc00a86d5069d000e03e8a75006e001446680ad004629c41438013013a139c5178a6916b6002453782ef14e6172c00d83d70332000c536847d00ba01cc12c403595ce11a401a805300b20c0452e400980fa29d401b801300de008c5388a73128a005400480050b961f3c03088d913f61cd42dc84ef14d616a404b808d05d222c41a78b4d0432075c3dc406180fa29d40118a71006e29cc0098009000a0054030837503ae29ac063834e80c301f453a802314e2020c535807d14ea008c14385b9037229cc03081cb038e0724084406180fa008c53a8a73006e004c004800500c21f3c2e5801500ea29b40e682870b7206e453a89d509b20e144db82e90c462d341d3887110da241a03ac5b9050e01d453840838fca0c9a030c07d004629d45388a73006e004c0048005050e16e435482cf08b6251400a89991336020c03e802314ea29cc037803700260024002801509ce285c04b889515da0f5c249849504a201845354083941228ac53580758d5206e4167845b00de16a457683d7012e124c24a88b1112a08642ba80610096094448a870a801329d44ea8a71128a23341248ae500120bf4164828706ea282c4cc896512ba116c2dc8a6b059e01d4534809714da15d438884d900961d1c2fc4075923202ca02ec79507c500de011803700fa29d45388a7300ba00144668a6914da1c4407281a3017d017601b8a6f0b1e15a41b580050b96017421d841d0836105421f8b0f04d21d2202ec01515da124c5378569006e01f453a8a73128a008c1a5808f01ba0d3c02e8a6d14de00144668a6914e216dc03a8795017d01d600284d90eae0a0443f8082806f00dc5828a6e806f008c53880370e2229b201bc06f00460054535808d0b52172c0568465069e041c06485b5006e01d4536406398ee07f46618c8b15ba036c5668cd70125008e5358063004600540c78a6a80fb0054244812e80eb29c403a88de80df021404d406d86ea29e2022c5d301c100fe605828e805729ac0658442801f003c53785ab14d9003e0078a76803f233453c400f8056021c00f8097089e1124199834b14e6))) (q (ReplayFast.packedGroup 6 0x246458029002a007c071893308b239ac70b83cd0056007c4998247017a0a1407e85ad1b1d00ae4968069141e0afc001824d1cf639f43f482f709f211ec18488f7064233fc2d68d8f01fa31dc0c94029800229cc53a80e305be385c0604025965200a200dcafd0efa302c1f74015868e0b7c03c82c7040201a470b805a801b00ec002800d001229bc3e78269012e018402c8735000229cc0c480b7112a139c050825c801b0014539800101ce17640048a6f012e00341748b1914d6062400a8035015a134c05a8258802b0034535804514e90036539800101ce1764006803514ea1e44535400d800a02bc04b84d31129001e6618009016500060288015141a0174002802b00da000400d8d8f014e00245378a6d0b5629ac2398c0b00c629cc6458a77001a1fc40748da30042003c01e8006801b001400d84590062029c239800919860f1c13e8cd714da31dc11680ff0efa2bf453785ab1816018c6c7815702960b441088203000a29cc00a802b019e0144069806d141a002453787cf14d600bc5fa8043001a009440a8132801b377c53687cd0036116439880a708e6330c1e3827d19ae31dc11680ff0efa2bf42d58c0b00c6363c0ab871116be1894198806701ba00e448c86a7124e15143b687710ede01bc0f18a751cd61e4427f8e17001900e600a802b019e0a1a018c005005601b4539805101a6005406785d90ba6037453a874b00cd00be0028a6d001229bc05384731916330c1e3827d19ae31dc11680ff0efa2bf42d58a6b0ffe302c031801b1b1e055c0a582d10422196c0e2807705be00145398e571c2e0f34060892d0ba601a43c88347013e057c27f83330ddd00ae00280a708e600246458cc3078e09f466b8a6d18ee08b407f877d15fa29bc2d58a6b0ffe302c031801b1b1e055c0a582d1042200540288e5714e600ac6d18a0d09821fc45fa865b054601dc01782c70062014400a8a0d00b900c66f98e17018224b42e980690f22027c0208159021a33fa017c05d05bd00ae00280a708e600246458cc3078e09f466b8a6d18ee08b407f877d15fa29bc2d58a6b0ffe302c031801b1b1e055c00a8051077228342608bf50cb603a4094802b00ba0b7a015c051002a283402e8005014e11cc0048c8b19860f1c13e8cd714da31dc11680ff0efa2bf453785ab14d61ffc60580630036363c0ab814b05a208441dc8051002a28342608bf50cb603a40178e57058e116432980050ffe11cc2d5865b02aa025c1a380b100ca0adc1008cff00fd006e0048a6d14de0db4539806d00e60d240288015019e00ac2428a6d00361f3c2e98043134d00ae015800914de29b41b6806c805729cc0418a74804b174c52a8a74804329b42d58cc319fe02ec090401b801229bc1b6808500d9004e07e80891b1d002e100805b00d1002653580090ec629d2004c0050012116404b801b002a0144506800b003e020402680d903a2139c1988796801700140048459012e29dc36a82ef015a1ce453980350016001403d800900262c1400240139c2e107c17787390ec602b46f980971bbe0f6c0088309053a01ac029800508e6330c66b823718160a541d58cff043e09f455682d104f22ca406087b5036a0244218400b80160ccc37781ed03a6001c194816501b5002e002801b002a014402980b901a900263b18a750036014401080051be601ec2398cc30036335c11b8013006e014400a803f0efa2bf41688b0504f2368c70b82ef0ec629d4056833501aa01d405c8d8f00a6271c2228a6d001233fc04887f1001629d453980c101a2030c0d7817302510086026808700ad006e012801b02d600843e78258804b0bbc53540218ba6006e5368a750062013c010800514ea29cc05280350062134c02c80610e5e18f427381b10036009422c809703a606a40c4802a8063001400d802514ea29cc0528459012e00c41ed805900c20acc02a81a914da1cbc1a1818900570014535802b08fa15d2018c00514ea29cc0528459012e1e5c191803514ee082c53586d5153a001a012c02514d500a616f80c0804b0bbc0568334803700a40088a770ac205ac5398025000a174c22c801a805329d40128a728023001422c8010804b001405280350125006e00284df0276123c07080cd09ce025c20081430262180a008c3db006e1022007c005005200e2003c005039e0f643fc40058022322c00d8a71001e340400280ed18ed001600d8d010136330c04e863b155a011c1238a73000a009406b8ddf01f608440038e691c2e0254534808d1b1e00c2023c01b1a020324063401194e6001401280d71bbe026c661809d003634045f98c7701f6022c31d8aad042229c400780071cd2385c605809514d2011c4ce899f0a62395c15a808d1b1e04840ab8010808f29ac023805f14ee006c53882eb0356001c0128a73006a0014075883711da01f2023cc771cae026c661809d003634045f980fb011618ec556821114e2003c0038e69000a007c70b8c0b14d602545348da3011e108c5788ddf1b1e00443f88027030a0ad409040319cae0042003c00514d2001c0468d8e800f001c00d8d00805f04a403b4007800e039404d8cc3013a085c1bb8e17181600140478c77008e377c1ea8017017e0ffa003c0e5000a385c6058a6b0136330c01280eb013a02545398a7717e629a40038da3011e006c6ef8a71001e) (q (ReplayFast.packedGroup 4 0x4535885314b2012c0c484590ae9000e0008a73000e000c01b80df14d616c40028a73000200dc07385d903b2029453a800914de29b4388818915a2001404b8a770f9e00540b48258800700146ef803b012e00246458cc3078e09f466b847305ae00340008e5714e629bc53b800314d629b4388818918ee0084116803d019603fc3be8afd05a20844005801f01c611640738a751cd6176400c810d001e007c49985ac801f363c2618157003a204470b80270fe2368c00783d90811002e6ef8df3083e2ca4002800d002613fc0658ddf012e000453984590986385c00884090126002c14383d90046363c42c8033009100560248134800f00ec0034013818a0012005ce57079a29cc00b82df018224b41a380691b460262001ca6b1bbe00ec0048cc3078e09f466b847305ae395c00a801b05a2091c10880bd004a02fc0058013050a0b1c70b80050112363c539800101c639ac0068e57001229bc4968069141e00b415f8003049a39ec73e87e909f214f41848a671b46119453687110f9a12dc08d87128017395c539834705be385c03c82c7001500960008a7314ea038c6f9841f1c2e009200acddf0076330c1e3827d19ae11cc16b815d0efa2bf41688247042202f405f8c0b000a377c12380bd17ea1ffc01d8473198600340008e5714e6) (ReplayFast.packedGroup 1 0x2800114ee18ac535400180060024537800113ca29b2000c005012e000c0048a6f0e3e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40004000800800000400000440000000000001004a0200000a4100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40004000800800000400000440000000000001004a0200000a4100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40004000800800000400000440000000000001004a0200000a4100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 50, 53, 55, 77, 85, 87, 90, 100, 154, 158, 182, 207, 219, 234, 250] 0x40004000800800000400000440000000000001004a0200000a4100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j15.mp hpred)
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
    exact (j14.mp hpred)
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
    exact (j13.mp hpred)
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
