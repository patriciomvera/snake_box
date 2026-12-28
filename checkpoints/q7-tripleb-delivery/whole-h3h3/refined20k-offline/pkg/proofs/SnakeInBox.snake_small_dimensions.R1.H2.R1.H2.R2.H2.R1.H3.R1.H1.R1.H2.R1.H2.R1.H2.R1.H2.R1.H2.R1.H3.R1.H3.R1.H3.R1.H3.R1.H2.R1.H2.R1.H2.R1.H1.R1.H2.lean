import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21b435865) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x4f01e)) (.fork (leaf 0x16e2bc53827) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ea39471865)) (.fork (leaf 0x11518f) (leaf 0x13065927a))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xbf57723a)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xde1ac33863)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17a2744681d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xdcdb2362)) (leaf 0x1ce33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1aa34c62895)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1da2c45682d) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee39c63867)) (.fork (leaf 0x16e2644b893) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xce595242)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1c23746689d)) (.fork (leaf 0x15623445883) (leaf 0x1388c0))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1be36c678cb)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1822844f821) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xe7dc8250)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 8 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 15 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1c234466891)) (.fork (leaf 0x1de1bc3582f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x14620c11803)) (.fork (leaf 0x1762b45588b) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1a62cc49883) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xc6d8623e)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1f637c6e8db)) (.fork (leaf 0x2022043f861) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1da394568a5)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x148860))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xe2dbe24e)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b235c69897)) (.fork (leaf 0x1ea1d439835) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xea1cc1a833)) (leaf 0x1de2bc5582f))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d239c54869)) (.fork (leaf 0x1b22644b889) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xd5da4346)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x116a2b)) (.fork (leaf 0x10f18d) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xb6565234)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x10ea1b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0xeedd63aa)) (leaf 0x19e32c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(conC h 10 (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 1 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(prev h 17 7 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e2344678c9)) (.fork (leaf 0xe21bc3582f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x2102202402803004)) (.fork (leaf 0x1d22a452889) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1da39452865)) (.fork (leaf 0x1a228448889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc357f23c)) (leaf 0x1f62fc5d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c23646a8c9)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1da3345688d)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2023c4778d1)) (.fork (leaf 0x14227c4b81f) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xdfdb836e)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1aa3144a855)) (.fork (leaf 0xf21d439835) (leaf 0x105e04406))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622bc5588f) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14267d284))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xd259d338)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19a2744688b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xb255d2b8)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1822844e821) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xeb5cf252)) (leaf 0x1a233c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 13 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 9 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 16 7 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b635469853)) (.fork (leaf 0xea1cc29833) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622b45582d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1d239c53867)) (.fork (leaf 0x16a2744c895) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xca58d240)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1c23746d8cd)) (.fork (leaf 0x18628c41803) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x17e2ec5b8b3)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1c22844f89d) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1288a0)) (leaf 0x1da344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ee35c69897)) (.fork (leaf 0xfe1dc39867) (leaf 0x10c611266))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1a233c2884f)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1422744a88d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe619431823) (leaf 0xd9dac248)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e6394718a3)) (.fork (leaf 0x19e27c4788b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xba56d236)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x2023f460881)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x168eca592))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x12c828)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e2344678cd)) (.fork (leaf 0x1da1b435865) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x72064)) (.fork (leaf 0x1722a453889) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1da3a472865)) (.fork (leaf 0x1a224447889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xc157b2f4)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1c23646b859)) (.fork (leaf 0x1021e43b839) (leaf 0x110619430))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023e440879)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1de39c678af)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14685c))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xdedb624c)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ba3646a895)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x131832))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x14227c1081f)) (.fork (leaf 0x1da2f45688d) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1428d4))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x122894)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x2a0340380600a213826048) (leaf 0x1d239c728e3)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x112a23)) (.fork (leaf 0x1422744c821) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xe95cb252)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 56, 104] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 16 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ae35469893)) (.fork (leaf 0xee1d439863) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x15222414809)) (.fork (leaf 0x1762bc5582b) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1de3a473867)) (.fork (leaf 0x1aa2644a893) (leaf 0x1408d0))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xc8589310)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x14622c41803) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee39c5b8a7)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xe3dc037e)) (leaf 0x1ba334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b235c63857)) (.fork (leaf 0x1ea1d432835) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x9611421803) (leaf 0xea1942a845)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1722844c889) (leaf 0x144858))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xd7da8248)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e639c728e3)) (.fork (leaf 0x15e27c4888f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xb8569236)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x2023fc7c881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xf61b43582b) (leaf 0xf0dda256)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(prev h 14 6 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(inc h 18 4 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1a233c48851)) (.fork (leaf 0x1de1bc35867) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16625449883) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xc4d82302)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b235464859)) (.fork (leaf 0x1021f43685d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ba3544e895)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f63d479873)) (.fork (leaf 0x1be27c4b81f) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe0dba372)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xea1cc32855) (leaf 0x10760740c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xde1ac1782b)) (.fork (leaf 0x15e2ac5388f) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e23a473869)) (.fork (leaf 0x111197) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xd45a1246)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1be36c6789f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb4561234)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1c629451883) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xed5d3254)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 17 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b635c69853)) (.fork (leaf 0xf61cc31833) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xba1540e815)) (.fork (leaf 0x17a2c45688d) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee39c71867)) (.fork (leaf 0x1aa2744a815) (leaf 0x141852))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x121812)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x15226444809) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1be35c678c7)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x14227c4c821) (leaf 0x14a864))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe6dc6250)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ee37c6b857)) (.fork (leaf 0xee1cc33837) (leaf 0x10d613424))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1b23542c855)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1da3946686d)) (.fork (leaf 0x17a2844e81d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xdbdb035e)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xbd5732e4)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x85)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xf4de2258)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 15 5 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 19 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1a233c668c9)) (.fork (leaf 0xfa1b435865) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x5d03a)) (.fork (leaf 0x15229c52889) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ca38c52865)) (.fork (leaf 0x14224447889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xc05792f0)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021e43b869) (leaf 0x1348b8))) (.fork (.fork (leaf 0x102145) (leaf 0xf61cc35863)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1e23bc678af)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xda19431845) (leaf 0x12681c)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ea35469895)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x103e00260))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x4207c0e81b)) (.fork (leaf 0x17a2b45282d) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16e27c4c897) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xcf597242)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ba3546685d)) (.fork (leaf 0x15623c45883) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ba36c6a8d3)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1822844e899) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x129822)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 8 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1a233448851)) (.fork (leaf 0xfe1bc2782f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x12222408809)) (.fork (leaf 0x1762bc558a3) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1d239c718a7)) (.fork (leaf 0x13a2644a893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xc758730c)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1f63746d8cb)) (.fork (leaf 0x2022043c861) (leaf 0x115623444))) (.fork (.fork (leaf 0xa212422809) (leaf 0x17e2dc578a7)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xe35bf24e)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1be3646b897)) (.fork (leaf 0xea1942a835) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1722dc1c837)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e23a472869)) (.fork (leaf 0x1722644a889) (leaf 0x146685286))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x124818)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x2023846c8a1)) (.fork (leaf 0x15e2444788b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x11b806)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x2023fc7d8df)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x12b8a6)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 14 5 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1c234467891)) (.fork (leaf 0xde1ac3384f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x2402803004003004)) (.fork (leaf 0x1d22c454889) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ca31452865)) (.fork (leaf 0x340580a012223846010) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc3d802fe)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c23646a859)) (.fork (leaf 0x102a03) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1de33c5788f)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227c4781f) (leaf 0x14785e))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xe05b9370)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1d439855) (leaf 0x106e06262))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x620bc1682b)) (.fork (leaf 0x1622bc5582f) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d239c728a9)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x123816)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19a2744888d) (leaf 0x12363f272))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb355f2bc)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x2023e46c8b9)) (.fork (leaf 0x14e29451883) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x12a8a4)) (leaf 0x1be3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 0 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf61dc39833) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xde13c1780f)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1de39c71867)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xcb58f240)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x15224444809) (leaf 0x1378be))) (.fork (.fork (leaf 0x10114b) (leaf 0x1da394668c5)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1822844f899) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xe65c5250)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ae34c4b857)) (.fork (leaf 0xfe1dc39837) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xea1cc2a853)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14968b514))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xdb5af24a)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ce38c51863)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xbc5712e0)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x2023c460881)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xf3de0258)) (leaf 0x1de33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 15 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 19 3 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1a233c66851)) (.fork (leaf 0xe21bc35867) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x7506a)) (.fork (leaf 0x1622a452889) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ea3b472865)) (.fork (leaf 0x16224446889) (leaf 0x133e604be))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x11e88c)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f23646b859)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023fc4087f)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1de39c5786f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xda19422825) (leaf 0xdf5b736c)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ea3646a895)) (.fork (leaf 0xf21d439865) (leaf 0x105603262))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xda19416825)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ae27c4b893) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xd159b244)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c237c6d89f)) (.fork (leaf 0x19a2444688b) (leaf 0x1398c2))) (.fork (.fork (leaf 0xae15429843) (leaf 0xb155b2b4)) (leaf 0x1ee2e45b8b3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1c22844e891) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xea5cd252)) (leaf 0x1be344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 9 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 0 3 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 16 5 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xea1cc31853) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x7a0b40e80d)) (.fork (leaf 0x10f1ab) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee3a473867)) (.fork (leaf 0x1aa2744a893) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x120890)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x14624c41803) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x17e2ec578ab)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14227c4e891) (leaf 0x149862))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xe45c1380)) (leaf 0x1da3346588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ee35c698c7)) (.fork (leaf 0xf21dc39857) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc611421803) (leaf 0xee19c2b847)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1d239464869)) (.fork (leaf 0x1b22e44c889) (leaf 0x148689288))) (.fork (.fork (leaf 0xd619431823) (leaf 0xd8daa248)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ce394718a3)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xb956b236)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x2023fc60881)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0xf1ddc256)) (leaf 0x19e31c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(prev h 14 7 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 18 6 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e2344668c9)) (.fork (leaf 0xfe1bc3582f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x11620c05803)) (.fork (leaf 0x15e2b45588b) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16625c49883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x11f88e)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f23646a859)) (.fork (leaf 0x1021fc3b83f) (leaf 0x114621440))) (.fork (.fork (leaf 0x104147) (leaf 0x17e2dc4f897)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f63cc69873)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x12789e)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ea1d439865) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1622bc1882f)) (.fork (leaf 0x15e2ac5382f) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23a473869)) (.fork (leaf 0x1422644b889) (leaf 0x145683286))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xd55a3246)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19a2744680d) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xb5563234)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1c62ac51883) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xee5d5254)) (leaf 0x1a233c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 17 6 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b235469895)) (.fork (leaf 0x1e61cc31833) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17a2c45682d) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ce38c53867)) (.fork (leaf 0x10e195) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xcd593242)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1922a444809) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1ee39c6b8c7)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1c22844f891) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xe75c7250)) (leaf 0x1da3746688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ae31c4b857)) (.fork (leaf 0xee1cc2b837) (leaf 0x10de14426))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xda1ac32863)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13a2544681d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xdc5b1360)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ea394718c5)) (.fork (leaf 0x11018f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x11d80a)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x87)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xf5de4258)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 15 6 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 19 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21b43582d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x5702e)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ca38c62865)) (.fork (leaf 0x12223c46889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xbfd782ee)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1b235c6a899)) (.fork (leaf 0x106a0b) (leaf 0x134838))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xee1cc33863)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd219431845) (leaf 0xdd5b324a)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1aa34c62855)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xee15c1b817)) (.fork (leaf 0x17a2b45288d) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ae2644b893) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xced96242)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ba3546689d)) (.fork (leaf 0x19623445883) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1b235c6a8d3)) (leaf 0x1ea2f45a895))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1c22844f821) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xe7dc838e)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 4 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 8 6 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 15 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e234466891)) (.fork (leaf 0xde19c2782f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x18620c21803)) (.fork (leaf 0x1762b45582b) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d239c718c7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13866927e))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xc758723e)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1f63746d8d3)) (.fork (leaf 0x2022043e861) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3945a8a5)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xe2dbe37a)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b235c69857)) (.fork (leaf 0xfa1d42a835) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xee1cc1b833)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1422644a889) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xd65a5348)) (leaf 0x1ca31461845)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x2023846f8a1)) (.fork (leaf 0x13e2444788b) (leaf 0x13b846))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xb6d66234)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x110a1f)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x12b826)) (leaf 0x1de33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 1 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1bc35867) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x610a212422843084)) (.fork (leaf 0x1722c454889) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea39452865)) (.fork (leaf 0x1a22c448889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc357f2fc)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c23646a899)) (.fork (leaf 0x1f61ec3986b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1be33c4f88f)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023c4778b1)) (.fork (leaf 0x17e2844f88f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe05b924c)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfa1d439865) (leaf 0x106605262))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xde19c17827)) (.fork (leaf 0x1de2c4578ab) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d239c728c9)) (.fork (leaf 0x16e27c4b817) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xd2d9e33a)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19a2b44688b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe615429843) (leaf 0xb2d5e2ba)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1c22844e821) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x12a824)) (leaf 0x1de37c688cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 5 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 9 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 0 6 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61d439833) (leaf 0x130830))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1da2f4568ab) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1aa2744c895) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xcad8e240)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x13224444809) (leaf 0x13783e))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x1ba354668c5)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14227c4e821) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe5dc4250)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ee35c69857)) (.fork (leaf 0xfe1dc39857) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xb215c2a853)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1422744a81d) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x12589a)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e639c718a3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xbbd702de)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x2023e478881)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x12c8a8)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 15 3 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a233c66891)) (.fork (leaf 0xfa1b43582d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x73066)) (.fork (leaf 0x1d22a453889) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea3a472865)) (.fork (leaf 0x14224446889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x11e80c)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b235c64859)) (.fork (leaf 0x1021e42c839) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2023f44087d)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1de39c6786f)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xdf5b724c)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1b235462895)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1318b2))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x7a0d416825)) (.fork (leaf 0x17a2b44682d) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16e27c4b893) (leaf 0x14167b284))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xd0d9a244)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x15a2444688b) (leaf 0x139842))) (.fork (.fork (leaf 0x106151) (leaf 0xb0d5a2b2)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1822844e891) (leaf 0x14b866))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xe9dcc252)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 13 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 9 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 2 (by decide)),(prev h 0 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 16 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1b6354698c3)) (.fork (leaf 0xee1d439833) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x19222424809)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x16a2744a893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x120810)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1f636c698cb)) (.fork (leaf 0x18622c41803) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1622bc568ab)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14227c4e899) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xe45c124e)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b235c4b857)) (.fork (leaf 0xf21dc39867) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xa611421803) (leaf 0xbe15c27847)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23a472869)) (.fork (leaf 0x1b22844c889) (leaf 0x1448d8))) (.fork (.fork (leaf 0xd619431843) (leaf 0xd85a9248)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ce394718c3)) (.fork (leaf 0x19e27c4888f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xb8d6a236)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x2023fc78881)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xf15db256)) (leaf 0x1de33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 14 7 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 18 5 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1bc3584f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762bc568ab) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1a625449883) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x11f80e)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f23646a899)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11462126a))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1ea3545a895)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x12781e)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xea1cc32835) (leaf 0x1328b4))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1622b41882d)) (.fork (leaf 0x1de2bc558a7) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13225c4a889) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xd4da2246)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1be35c6789f)) (.fork (leaf 0x15a2744680d) (leaf 0x125643274))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xb4d62234)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x15629c51883) (leaf 0x14c868))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xeddd4254)) (leaf 0x1de3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 1 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 17 5 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xe618c29833) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x13a2540e815)) (.fork (leaf 0x1da2f4588ad) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ce38c63867)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x121892)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19226444809) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1de39c678c7)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1822844f891) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe6dc638a)) (leaf 0x1ba3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1be35c4b857)) (.fork (leaf 0x1ee1dc39867) (leaf 0x10de14266))) (.fork (.fork (leaf 0xca15424845) (leaf 0x20238440861)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1da3945686d)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14585a))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xdc5b124a)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1da39471865)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xbdd742e6)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xf55e3258)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 15 5 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 19 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c2344678cd)) (.fork (leaf 0xda1ac3282d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x6a054)) (.fork (leaf 0x1622a453889) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1da3a4728a5)) (.fork (leaf 0x16224447889) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xc0d7a2f2)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021e43b859) (leaf 0x110619268))) (.fork (.fork (leaf 0x103145) (leaf 0x2023c440871)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x12689c)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ea35469855)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1422741081d)) (.fork (leaf 0x1da2b45282d) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae27c4c897) (leaf 0x142854))) (.fork (.fork (leaf 0x10615d) (leaf 0x122814)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19623c45883) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1f63cc6d8d3)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1c22844e899) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x1298a2)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(pinD h 9 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021c437831) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1322240c809)) (.fork (leaf 0x1762bc5588b) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1de3a4738a7)) (.fork (leaf 0x16a2644a893) (leaf 0x140850))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xc7d8830e)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x12622c41803) (leaf 0x13683c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1de39c578a7)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xe35bf37c)) (leaf 0x1b633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1be3646b857)) (.fork (leaf 0x1ea1d432855) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x20230440841)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1b22644a889) (leaf 0x146685508))) (.fork (.fork (leaf 0xce19431823) (leaf 0x124898)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19e2444788b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xb7d68236)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xf61b43584b) (leaf 0xf05d9256)) (leaf 0x1be33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 14 5 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(inc h 18 3 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e234467891)) (.fork (leaf 0xde1ac3382f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x640a813024043084)) (.fork (leaf 0x1d22e454889) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x12e25449883) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc4581300)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f23646a8c9)) (.fork (leaf 0x104a07) (leaf 0x13583a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x17a2d44e895)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ee3d479873)) (.fork (leaf 0x13e25c4781f) (leaf 0x1478de))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe0dba24c)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1d439835) (leaf 0x107607262))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xda1ac1682b)) (.fork (leaf 0x1de2c45782f) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d239c72869)) (.fork (leaf 0x10d197) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x10aa13) (leaf 0x123896)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19a2b44888d) (leaf 0x13a844))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x11a804)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x15629451883) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xecdd2254)) (leaf 0x1be3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 13 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 17 3 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b635c69893)) (.fork (leaf 0xee1cc31833) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x7a0d40e815)) (.fork (leaf 0x1da2b45582d) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xcbd9031e)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19224444809) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1ea3946a8c5)) (leaf 0x1722d452835))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1c22844f899) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe65c5388)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1be35c63897)) (.fork (leaf 0xee1cc33857) (leaf 0x10d613266))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xee1cc2b853)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1da394668ad)) (.fork (leaf 0x1422744681d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xdbdb024a)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d2394718c5)) (.fork (leaf 0x19e27c4780f) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbcd722e2)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xf45e1258)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 15 4 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 19 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1c2344678c9)) (.fork (leaf 0xe21bc3584f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x79072)) (.fork (leaf 0x1722a452889) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da39462865)) (.fork (leaf 0x1a224446889) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xc2d7e23c)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b235c4c859)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ba3344e88d)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xdfdb824c)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b23544a855)) (.fork (leaf 0xf21d439855) (leaf 0x105e04262))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x15a29416825)) (.fork (leaf 0x1622bc558a7) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xd1d9c244)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c237c6789f)) (.fork (leaf 0x15a2744688b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xb1d5c2b6)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023e47a8e9)) (.fork (leaf 0x14227448821) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xeadce252)) (leaf 0x1a233c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 9 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 16 6 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1b635469893)) (.fork (leaf 0xea1cc31833) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x13a2340e80d)) (.fork (leaf 0x1161ab) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d239c638a7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xc9d8c240)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x18624c41803) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1722dc5a8b3)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1822844f89d) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x128820)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ae34c63897)) (.fork (leaf 0xf21dc39837) (leaf 0x133836))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xde1ac2784b)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d239454869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xd95ab248)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ce39471863)) (.fork (leaf 0x15e27c4788b) (leaf 0x13c848))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xb9d6c236)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x2023f478881)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0xf25dd256)) (leaf 0x1de37c6788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(inc h 18 7 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a233464851)) (.fork (leaf 0xde1ac2782f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x12620c09803)) (.fork (leaf 0x1762b4558a3) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1a625c49883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xc658523e)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b23544c859)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee35c5b897)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xe25bd24e)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xea1cc2a835) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x720dc1a833)) (.fork (leaf 0x15e2ac4782f) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1d239c64869)) (.fork (leaf 0x1722644b889) (leaf 0x145683504))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xd5da4246)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x126645274))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xb5d64234)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1f636c5d87b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xde1b435863) (leaf 0xee5d53a8)) (leaf 0x19e32c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(prev h 17 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b235469855)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xbe15c0f817)) (.fork (leaf 0x1622b44682d) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1de39c53867)) (.fork (leaf 0x13e2644b893) (leaf 0x13e675282))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xcdd94242)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1c23746a89d)) (.fork (leaf 0x11e23445883) (leaf 0x138840))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1a233c668cb)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14227c48821) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xe75c738c)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xee19c2b837) (leaf 0x10e615266))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xea1cc32863)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1da3345686d)) (.fork (leaf 0x17a2744a81d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xdcdb224a)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ea394718a5)) (.fork (leaf 0x11218f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x11d88a)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x4e01c)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12d82a)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 8 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 15 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17f450543618b0a27fa1afc8071012286a1aec7811415056e0ad822e86b71de43fb4347941e076c1a343598ff22afc3fb435793fe1c841a0434b8ed6267c48c434788b6111a1a2c25f09190d0e2218a0e868327fc45d8584867f08ec18f87730ffd0cf65018143082e06aa19dc417083219aa19cc14307610c9e2fe822e864b280c2fd866a835f06bc50143238dfe0c7a190c7fb15761ffa18fc80b100a08ea18ec4d710161f12187c58913fd0c2e440888304750c1e2c689fe860b03dc07c8230860711f421f42fd8ed2254c48d42fb887e0be616c82d704590bde7278e5e85270a4c66a42f58526334a179c29319a10bc61498cce84cb09945fe42ef84ca2fea176c26517f10bae1328bf685d309945fa426d84da2fba173c26d17d90b961368bea85c709b45f442e184da2f9a138c27117a10b7e1388bce85bb09c45e642d584e22f2a169c27117910b460058bc085030a045b742cf85022db2166c28116d50b2e1408b6884df09bc5a7427784ee2cfa164c277167909e613c8b3084d709e459742679642099c1358b12858f099c58742c593f214ea160c9fd09f50aee4fc84de853727ec14d42b7869e03a2155ca030cea2a5433942a98bea19ca153c5bb0b7a286a152c76712a62472151c76712a61e5a150c0ed14010a7e671878119c90a4e665800119990a2e37286e70dd21bac11d82899042208c50d41ab8356280a13dcb47169209ce29c8a0684e32f141218bc684db2f8c5f281458c02280c0a28603141509a65e98a4f17a909965f8824f17e5098e5d88baf170a291c5c3400b96e6002c13e82811756098c5af8b6f16fe002c140826f1756098c5d68b93172a2e145c38b7b16da0a245ae4263973a2e6c5aa8a4116ad002e145829305022dc413e8b6304f62d4c13b8b4504e60994134826d04e2098c0058e5d1cb62b52005c00b15c5098e1318af084e309c457d426d84da2c22134c269163109961328b2884e709cc59b429396e62e0a145c28104fa09bc5cb8b99170a2e1c5b98b7f16de2d84144cb4f168e28ec5a4426784ce2bf411e8afe84cf099c580428196ca091c5b3427d84de09ec5a8426f84fa0a04137826b04ce2c8c5928b1d16222c4c5868b01018e2bfa140c279166509f613b8b4084f709ec13c8273166909ee13b8b4284f32cac0018b2c84ef2ce411f8b3a84e709941378b2684cb09a41328b1684d309b41348b0684db09c41368af884e309c41398e5b1cb22b4a139c00b15c109c61318aee84df09941358b1484cb09a41328b0484d309b41348af684db09b41378e591cae2b42137c00b15bd09b61318aec84d709941338b0284cb09a41328af484d309a41358e571caa2b3a135c00b15b909a61318aea84cf0994579826704d2394c7288aca84d3002c56c426784c62b9a132c26504ce39547298acc84cf002c56d426595d2098e4fd8ae4801727dc56b400980122a34005426180122a2c005425f80122a24005425d80122a1c005425b801229ec00540078012299c0054005800a28ac003424f800a28a40034247800a289c0034003800a289400340018002288c001424380022884001423f8002287c001423d80022874001423b93fa27e450b423193f627dc50a422f93f227f4509422d93ee27ec508421f801627d4004421d801627cc004421b801627bc0044219801627b40044217801627ac004420b801627a4004420793ca002a0ffc9d1001507ee4e7800a83ef239400541f58f26001a0f8c791000d07b63c5800683d71e2400341e98f0e001a0e2c785000d070e3c18006836f1d4c00141b58ea2000a0d6c74d000506863a58002832f1d1400541958e86002a0c3c617000d061630a80068307184c00341818c22001a0bfc60f000d05f6306800682f7182c00341798c0e001a0afc605000d05762ed800282b7176400141598bae000a0abc5d5000505562b6800682a715ac00341518ad2001a0a7c567000d05362b280068297158c00341498ac2001a0a3c55f000d04c62ae80068243156c003411f8a42000a08ec51f0005046e28e80028233146400141118a2e000a086c513000d042e288800681eb143c00340e78a16001a071c509000d0376283800681b3141400340d78a06001a06ac4c70005034e262800281a3130c00140cb8982000a063c4bf0005031600384bd0009030e00384bb0009030600384b9000902fe00384b7000902ee00384b5000902ce00384b3000902be00184b1000102ae00184ad0001029e00184ab0001029600184a90001028e00184a700010286213800881330aac0024097854e001204ac2a50009024e151800481230a84002408f853e0012046c2710001022e1368000811309ac000408784d20002042c2670001020e131800880e30574002406f82b60012035c157000901a60aa800480cf04840004063823e000202ec11d0001016e08c800080b302640024055812e0012029c08d000901460458004809f0224002404d80a60012023c051000901060278004807b0134002402f805e0002016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x11960218a0309f21192231c23d09650f8612183e088bf253c4a8846308bd096e12d889311cd110e22189fe8b3f08fc2914303941e0b6c18142a3800a0a8a2cec687038e2ec45d785b90b66143408789fe8b0f27fc2c38a99060d166e0c68a4b031d03b607680f087b30f64500409b848e026a2c9c66f1405111e2238a0e887f10fc50744498892283a1d8c3b11415164600387468b1b19c4501458b8ce6280a2c4c0010ea916164a28a0a8aef2534505425f84be275a2b7c0050f2d15b64a18a0a8ad7252c50545698b0a27fa2b3c58713fd1596123856e8ac7216c503456190ae281a2aac08113fa15522afc25b11cd157612181228ab7093c30c4559847e017a067c0cf13fd032606489fe819b03344ff4031847a00c20d8c1b114050ee61dc8a0a876f0edc50543b5876a282a02bc00300ad0fee1fd8a0c87eb0fd450643f987f228321fbc3f71419154e12185de87fb0ff450640eb81d62802074c0e9140111062208a0e8a8f168c500453f847e148a29dc5a71401127e2ce8a0085bb1c4c50242cd8b422802004c009093d09e616e82cd17722eec5d88baf04c614ec1668bb904c62ebc5d88bbb0b662e745d08b8b16e609e229dc9ff01fe2e6c5d08b8b16e609e2166c2cd0a7614fc1668b7304f22e345ba82cb098a09ec164826b0a0a0b1c5858a2f161914fe1668b8717162dcc13c453b970a2e2c5b982788a730ab4157822c8357280c0b7813d035514965008251008603a2290cc330d0230d228fc8d90f361ffa1b6c36d045903be0778a00899308f43ce84f309911476449889b143514162828b1e859f0b3c713451b859e3892166c2cd174d09ee13d8b4a898b13145ac451983821a4450145178cda280a28acc830dda3212289cd69110a35aa288cc830de63212287c7c709ba00e44ff450d8d1e073c11d80050461142e65a8259196514266478c8314ca3212283cd27101a34a227bc895143510664c58419141512e614b83b8877b050c1db404b809613dc50042d1863e12e411d41b38366280a150c72f140509f626987c084b3281413e82590e6e280a13ec73b140109c61de8a0e84df280c2ff845484db04d4120818a84d308f42644265905e20ac11740f394020a8451f80f2801709a4283826504da09dc5f0827100162dcc1378b7b05a2098c5c7400b85a2098c13e8b931752002c5e1450782da302a134cc1d1836141c1348c0c8a0f09dc5ee82e705de0b7e0b68c0884ef0b7c28382cd175209dc13e8b948a0f2efc1668ba517362e745de8bb114922eba166c27717222dcc13cc26716ed09de133826f16f9099e16685070a1209dc13c850504cd142613d8b4c8a0f13145ad45058a0a280458d84f71639141658d804b1639140e65f8007198113fe677800519e113ee67d87a719f9137e26f8a011b2e0d4c6ca44df9b2a237c6cb44cf9bf225e46fb42cf9c46118471042619c7e098472042819c8e0024724427d84de2e0414084c504fa2d7a137c2cf099e09ec13744cf898a2d7213dcb4704f627fc0368b4882db2ffc600816d14190a7e672829f14160a6467144c78bfe1cbc36f41af940606f401f81ae898b2d540408b5689872ebc5d885cf0b9208ea260cd211a6234cc6938d291a3629c468b44bf8f4222ec26887c0897b136445d839484eb0a441568274897717d433844b98eca1f2225bc461132e112225ac6e90dce0c7a259c4cf099112c650085450b3e054436e44af940619bc0bc84ad821a08ea255c91d156e247a254c4a50e020d7a253c853140d05e6501845502f219ba252c7030e0e0c7a251c077046112866b48d6b113a281a222c445141d02461888091062d1276501815f02fa19b2230c9a308c2283a24dca010b4211c424cc5ad047507660eb81d9045912362c589fe891704b40dc819089130894096820c809713e40258a02890f0e041bf822c890b100c2058a188907281c3b588b3105a267c234447b940e216455b885a88e328042d081310b3911a642a8a0688cf089c118446593121152231c5cb0b9a286a22fc95512a2253c4a9823b0b8a171c50d445d9bb6255c6ee430b86160c4c22cc899113e08ea0fbc19703ee286a158c2b107f111563358a0288a728341fd8a6f07e9113e46588d714350a3e14783310625112e2e885d31435110e2968584887b1a9c35284358f3e08ba219c6f50dde286a218c5ff141510be37c8a1a88570b6c1ea442993fe16ac1eb858a884f30e4627422b990608ac64244218a8a1b72078c0f114011076502861b0e2510465068373082a0f6a204c85d140d10161b4834687ff1dfc4c4835887e728341b983ef882e0f6a1c1c73d0a961ab41c143e7928e2aec4a543e18bce177a1eeca0d07e629f41fb43db87e628321ecc1210296168a12ece0b04ba38321e3c8bb078d0f5e090814b0b510f563cd88ac87a7376c6ee895f12c208ea076ca01147a03b2040c0810aa628021e6cd431aa90f2e6d0825b1b450f0e71683c287930dcc21f43c78f362b1c45643c593ba28121c9c3931c6d0f0e1c98e34878325444a78a1a877f0d941d143bd8892298421f41b79292282a0adc1b702b50ece0e181c50f7d0ebe37386e0875b076c22243ab8d3e177a1d1ca0f08f20d1a1b8c9c306e10e666ed83c11bb90e5e4008a950ffd0e563e08abf0f7d0e4e718825f1c650e1639e838393760dc62ff86d686df) (ReplayFast.packedGroup 6 0x1fea3d7cc330d0e30d23d6ca0b1b9a0e643068dd31bc61dba31ecd890c7a362a3d5ccd70eda336206ec0dd0b151e1e302863b0c0e360430482f10f0d1e3e372878e8f531d943e481f108111e5e11d82d10eca1e5654887c68f2713d450047238bda255448b41138dce1c8a087cbb1175e043c08982308f23154c117478f8dd6286a3c6cd611ae51e2e20a83fc8ee70c7c11d877310011e263b387c4863b25dc18e44af8fa61f5425747878c1a36d43b787859b861e0e6e98de28edf142c26f83930b460b7c1e182608ec71ba411d475d98c631da3adc7c315661f123abc53510bd042e4ff84d50f861cfc0858a9709191d56295853e8ea724640c08920899b133413447518be61b9c36f4187830e05ec36f474f8ed603d63e080f50f911d3626a85ad09191d2e506840708a51d26503876b136611a23a3c4d912ee1f023a2c54d0a7d1c9e4ff88c309b227fc29b87270ad11d0e2ff855113861b5a3a0ca070a6a19fa39fc10b01ea159a39dc71b08390e3e20c83f6870f0e1c1c784488e7308bc37982688e6f1b7c36e85f30a8a0c7a396c5ed12de245a391c5f70dbd1c4e040807b093d1c2620c83f68e0f0634526819287df05941f746f5941e11f413841b5863e1bd40da4115822e045450c4705933e283c23081db08891c0e2a285ab0b511c06501898904dd1bfe26882688de7189c312822e86db0db450186ed8c520fd2371c16904590f9e1f38a0a8da7188430f822e8d73134c13441d9845a076435846b3824e04fc2ae46b1824e05842ae46ad940e14bc4d9867e8d5327fc38e85ab0a6222ec18746a393661dac48d46818c3e0f8233fca070ed618e21d7c5f7075d19ee11d831f0eea200233ac921123e1d9c339c5ed047519c647588ed045d19be3af85888cdb1514374866b8dc22aa436e44f98eba13e2325c8eb0c9519a611681d90245198e4a98955047519563af84f884e709cc4ff464b8ec213e21b6c3f514b20ff21b5c36b06d9192609781908c8f0df41bd822c8c8b062452a818a8c83064c31fc1b9037a08c231ec8c5140d06d61af86ef063d06860d081b50ad918ee6ba8d5d1a8e353231cca07116611a231acdbd1b9d0bb66d88d8d05d918ce6b68d7c8c63352c6af46239a96356a30ccd2b1a79185e6848d1885c7342468e42c985920b8a30acc87193114f66438c9c8a1b125c639450598be31ca281cc5f18f10ba61748c4e82db05b46154501982230aa27fc16d184913f66088c2489f7133c2828c88899f125c2818c74892f125c27f8c60892f0ba427d8c5085d30b841748c3a85c305b41708c2682db0b3c0b68c12892b1a1c0e3850c8757189447682430bf617a41d542f791c21402173c9e309f90b4e4f0853c853b125c14e41d5892e0752142c4950509099e13382e684f7099c5d0827b099e2eda167c26705a60bdc5d1425d84ba0b3a2d2c25d0b49142e28585a48c2737646f446119bae37a2307cdd91bcd18366eb8de68c1736dc6e446099b6e371a303cd8505e518166b38d788c0735946bc46019ace35da2f2cd651aed177e6a18d568bbb35146aa45db9a4634d22eccd251a69175e6928d368bab0a7c689429399460a4a2e9cca5052517466408c928b9b31fc64945c7990232522decc5718d516ee62c8c6c8017002c62342ef80163112173cba105a5099e173826716f10b9e5ba8b8c84c338e413042df9c7238f213bc277185d0b1e13b8c2c801709dc0058c3084f30b1c60a42778b760b7c17782e704f209dc5ef45bb858e30622d3c2c7182d098671d8260872738bc1c942cf9c3e0b3a2d2ce1d059d146e70d851a8b47386428d425d9bea0972285cdf304b913166f884c489bf37bc26242f59bda0bd2179cd9305e50bc66c882f08797363c1e584df1b350f2e1e58da6853f338414f42eb99be0baa172ccdd05c90b8e66d82e2852732c414942d5995e0b52165ccad05950b2665582c88a0b31c4281cc5d09ff313427dcc3705d3308c170c16d181d0b4e5da827a82db133c0b682e905c22f5c5d982d282db05b460144cf973e0bde5ba8b8884d72c341354281961609aa130c2f70502098472242818502393217bc2f7099e098472144cf8502392a12ec25d1c12133c6ff425d84ba384a262c4c51c0e133c6fe44c584ba384217ac2f51c0a133c6fd42f584ba383a179c2f309be367a179c3cb1b550bc617884df1b390bc61e58da885db0bb426f8d9885db0f2c6d2429f85da0bc414f8cec85e313fc67c42ed89f63412175c2eb05da0a7c67542ed89fe33da175c4fb1a050b9617282eb053e33a2175c4ff19e90b9627d8d0085c70b8c172829f19cd0b9627f8cf285c713ec67f429385260b8c2858cbc85c7140c66442d585ea0b542858cba85ab140c66342cb85e60b2c2858cb88597140c66242c985e20b242858cb68593140c66142c7858e0bb413c8bdb05c90b1e0b68c0684f709ec17582e305aa2f6213dc16d180909ae16584c504f60b2413582c70a09136e26d803913fd0de61bc8a0b11dd168670084191c0514a647885e90d46154a1a9c8df06a6280217dca0f08ee0bea291ca0f08fa0bea091c24302de04f409144f79ad235ac25084f689f300043d1877b0ea912ee11f85290a4512e650186790975017e11f806100bd0d9e5058477097109d600082748253090c1b38129024501e611f809d00f2017a259c9dd1409))) (q (ReplayFast.packedGroup 6 0xbac68742f19b060bc2344ca0708b21a3434484f692b302ec4ac497d940a1cd416e48878176221a42dc09f10b50fbe1f78a0c92e71cec502436d86da2832359c6a10a5e14fa0b0c1610d6513e641584f88cab23ac32a43bd941611e41de494b8086252a3a2c8370e89132626984c892db1a6c29385410a7d192e415864a858b01b4162427f8eda27dc13f450189f61402472c69b11c90dd61ba83770459259626a87c692c30dcc505495f8f4e22cc456495d9b020bc24acc6630bda246a45fc5e90aa5157e45f855e91cb14bc472494d8ed61d1a077ca0101de28c407845a78b4e18224a5c09f02c621624a4c8e1006a033a4a3c45d14152516170888f084e208460f49439166281a446cd6f079722346bf83ca907f25946ee467d8cfa20fa039c6a70d4a08ba010c021003e006423380728203008400f8bb1175e043c08089ff0b6628024a0c4990b5118ce6938a711a510bb631982ec927f28041a7804901e124be4188a06886b1e8421a4929941e110453b8446924f2364492c4f50ff5248e4ef8a04920b280446c849e91fb03fc2e489fe91ef1b7455286da91eb31bc28a88f398ee322a1daca0b082e0ed453683b68d7327fc5c386b891df137c3c2c88b0f0921464288a0680e70c140394467844a119a2c6ca030bea262428b8aad0b19239e4198837045d239641b854f0a7d238e6418c850a221bf450d4509992214246378c768c3b20e437d823a8993187426441cd866a0d120e4c1c9039a28622acc07b0ab1238604e809f0459237e6b98de31b02374c17888dd9116370a1dbca0b082e0eda1e7c3cf12ae282a46dc06d0c71234e0748a4501d5233609a891691930c5c53583148f031df43c048c78e621b5a462c07f062d09ce38e85370ad101b603682729183192400182309173246c550892090fb227c331887380060cc411843b1827e0ec22c4c77d0b110ffe46883fe8367280c0d88a310365081612082048cdf1e7c337424984920812035c06b060920d604080f086af27fc26c835683e306f42cd41cf8f9203d40f8823a838f30cc61a81c7039e08c22d5c34f00fe0c4224cc5ab093101a60c58069031901ae102806b04111e1e27a82cc8edf03ec07e8a188d73098c167885f1735188631084f10d711686127823a89ff2774502428185023754309887d0edd0ba62d08c1f13fe20d45c384ff1406109c43582e88c7b0a0431e88731a663504696878684f316846108a03181a208413c8c2918791eb614087ac8c0f0a043b745a78c7a181a176c8730c7a0bb217ac28105e90f2e31e83ca89f716842d342c98f560b22172c7ab05c909ae2d0826b09f63272175c7ab05d517563d585d4858f168416348b58b4209e20b6c26b0b4205b213bc5a104ed14362d0826b0a19133e2d0826b099d22be13585a109fd228e13585a109f63262447c5a104d60ba2170c5a104d60b82167c5a104d60b3a131c5a104d6098a24bc5a104d6125c63c45bd801616f22ddc00b0b75142e140850a84bb0a0412e45a585021692262c2810989137e14084de8c1721cc305460990e61822178c63d05e10bce31e8d8705e522364398db2911721cc6da476d8eda281a444c1410ab90a5614a83108083062c0208190910f280405f84e909350d76505823b0cc61dd40db41a18d4a1a9c501872f141617fc0d0822f0de60354137429985320d72442c32b012e08c2440ca0d083e05c41ed4851916e214243fc4f513121fda199cc8304723212195c32b066628621d6ca0f08fa0eb22d9cbb10b662eba43ecde31bca11746e68dd090eb376c3248ddc819b01b423440c993fe032451b80cc8997138c2658268844f0194113820c8f331b6455786d684cf1cc4353826687a31e643ce822e85df255c1e88a0a80171684177800b1042307a005c2c7001521ce5068dad06f236ba2d0cbd3026a2f52140c5a1141909ae135883513fe137414047ab8f56281a438c54b0a7d21ae2908c0c90d3282c14b84150761219e01a840710cb04cc0c54863940e14d444f84a68c9325bc4b6823a896306e432443279402151425886d709e20c9a430c0810aa20c5242fcbb101fe2eba0f5c1eb0ad5217602188d9140107d63b387c903ea245a3d4c7a9140d026e459809a90b7011442cc0350061215e063849e90ab08ec33a876703ea1f223a6c9ff0b5a13543a68a970acd16be2d785b114351d363a689fe90a728042d585450a75214629b8468909f280411d84eb0935151e50085ab0a8a151a2dbc7c70f9213744bc818a8b3f152c2cf41ed8f8607b43e041eb83d615b22dac5b70b6a286a423c40707e91e2618f878904751e5e18f87968f0f34fc6a98d610f0d210e18f823b0ece1f223cac7950f9120fe33c823a8eb31d642c4483999061bdc64244218a42308427e427b863e12d421042678a961b5a131c26704c609ea41ac281007209aa412cd0b1a351a4e61986931869208e6ed896f1bb9208661981c11869207e6b483371ad52066118863f006e1c1a40bcdbf1ba10a0e503876d13ee0a0a40ac2df04c10376501826f0bfe0372409cc330d1e30d23fccc5b18c51e063c0831a8fdf280c2f986df0306162a12dc147047505460a886f106be096c50d46fb99061bec64247e1804e062a22ccd6908b235aa3ecc7b108d11ef6204814f08d1026e3b680f480e701cc04d47bb8ff62ae43fe47b789d6) (q (ReplayFast.packedGroup 6 0x29ae3b584a694cb1a9c532484f9552213a534c23b0cc605f42554a4d983e29345014a6791b222b2073c0e7061d29962a7899294bf091416e4a4d915e293251cc5371471292e0568a4a94bb207c1188a539ad20cc46b54a5183ba27f2527c7ef098e07ac12d86d6949b109c4358944909f02fc0618a228a8f151c4274a4b8152062a524c7bd063d21ce6b48d6b103e21cc22c4a4781760304511459f8a5a167a50bc769142d28d650186870b191a3e343868f04750dde0938376846b320c11a8c849447282c331857707ce1dd42fb823a9443320c64549fd824e15722fac6630bea06da4ddc5f707cd1d6e3ad84d505a11fee27887fa87c317f41f0403b946a08ea019c0330075269646c842a90bb35a41968d6a90a313442b4481183d206da3b0c85d11591b463b088508d9f1ba4373878f102208ea2b6c6d10d9e15b22d1c2f904e90f0e2d183c28e4f14dc3938a3b03151eb651089fc8bbb269451185dc8c27288c309428194460bac14087ad1375097651189a504b926fe5108b73137d25165108b7312890a4e4d28a230525291651182808c7b2694511863c85d32dcc51082e88c0f288c3034619934a1862135cb73144209aa2efc9a50bbd0f364d283cc82db2dcc0b6450d96e6288428644cf96e6288426748af96e622ba451cb731442228a447cb731442223a170cb7305c1098e5b98262884f2884213449794422dcc24b45bd944216f2005ca210016315c636439394460e4a1e1ca230785290e4d28d3e9483288462a4a3f9442314a51ec9a51a8128ee46184dd0ad128e64618748946f04cc22d839a946b1dd433d8a930ff912a627887f6864712a4191835e807700ec0184a338932163a126c24d04411d8e3738762879f08ac6374247879e091c3244a31941e09c40ee82f8945f001c50c4a2b991a316c28244e389c6133229ec53d059528a646c851a871711841c5876b12411e1e50088d90f0d289e1a68008944b1dac45446338c66345a511ca23141638a44e28e2a944738a42408e2a8b77288462a85ba860f31f42844239861e2a3c1834235847208d41184a219892312c355c6ab1409287e1bc86ec93cf279c2e849ed941e27b421f4a1d809a08c2323c8c30c8d229645588a508111e9646e8dd28f471e8c3d2822e942f254c49046e382d61b8a30ac6150591285631182ec942726243ba87a509e61ff245cc953117128463ba87fc9413031c3fe49fd96e6071c080894493f7318c47949f98482089a4fbc18b026a246a4facb7314022e7442f82e093e725e41fb49f18256048a35ccb7314022e6c2d982e0859f2dcc16786b8937b319463b89bc9007236440145578d1a347a169ca07118614dc25342c5858a0b4c2ab49ef80fa0c424f6ca7f088927ae34f86a1045d27a61b485d093cf1aac5024561940e129c5628560859f0b3c13185b31739279626887a111761f1a454ca0711661022323c4d10f8d127e454849e8763282c32382970761278e0db8abd0ad5278609a813312311d0e39e87428b430cc444c85a0932300e43e348bd89e61bfa3d5c2cb1916326a16ac6ef0ab503264ff80c9019e22f406642cb8f560b2a149c7ab0b8e31f41498c8f0baa327c2ed82d5079a1a342f28d1f0b4e34c43068d411322181a164c7ab0591275e3d582d48ba71eac2e949d58f560a4a4e9c17b0a2d16862d082308c27372c50582eb1ba6184c303845d1bc527462ae89cf85f20d0a4e6c831140d10f63d0843c80a70c6c029831093972b1c45643c791b20f1a3c2c9ff118613642b445dd9a16348426085d71a8217746a885e51ac2169c6b9860d12ba1e14303405f83be0b6403d805e9097144c6ac47f9991e142428a87f886df11dc1b74849829e212c42481ce879f0f3c177823086f30de450649c989de1bfa4e3ca030bea1a0c2c5484d909a2b2440a469598661a5461a49bf98c6319462d853705d126f61158c8a937736e46df406585de0192426c84d1096245a4dac7a509e61fda40ac84d1096246239dca0b0ada2b242c2451b91661e6c45642f58d2e2814397873a84bb1eac6e58a0b0a06322c64d82cb1a16346c6968d3f1a9a35746b783cb05d6374c30985050c2a0b2430b86190c460bb46e08dd11bca137c12e8393102a0f0c28d82f51bbe11723c5ca0d0f16295c20848c1916626c2032c3cf118100860328020936323441ea42298452088c50c49ad8bfa154a3d5cca9048a329a13bc7ab04ee269c614427784ee31024d3cc33186a308452e8c1e934b34ec69c8831140d268e2f7876b1113245c56489188ddb1bb450245b98b7216fc11d437783ae0ddc44449a1807209040c94339941611e419c49998f4213323c5c3730f15265e0b5885a923f246c55a891e880b10145074995837e06ec50c49938a5a14fa4c8cd511bc635846e98d7312ba23724c5cc0d0a0230f461f8821183e13f234ec9bb0d3a044c3b186de8df3280c27a86f8930f0f2c4c1cd6f1ae2144c6ac86229303117c2c3488b8ebe1d1a37cca030e7a09ba305cc83046a32122e8ca0f08b624a22e3c5d10b8e320c6428c7b14ca31ba0a5c567029615a20fdc91903f62472304c66d06420c7c0da85f70dbe24dc499835882a31be40a842f385e6182a172c2f30c110b2e16582e4858f0b1c62047ab84ee310a305c88b0c150bae4458dc4853f0bac3d5829f1a2925fe1758d108d1b) (ReplayFast.packedGroup 6 0x37741ce8adb00c92d362038a369697282c3d0852d0ce214cc3cf87a1116610f45058a030bfe1cbc29686f3045e26b406e85e30cc608ec53881b69023178c408823a96931eb42828104918b11f44624b47845e19c42f48918968b14b433f4b4388c2267c4944b41937a2af259fc6f3045e13cc397826e967b1a5c3b186ca967711b43474201992e2b7a0fec20103fa062a59cca0b04e212042ff873a949f282c50182710dea1204397826f0bfe0374279867100e6293a594cb290c292cde230899f08810b7e2ff81ea84c30b7c1304b35941617fc58f484f9416213c56e4b3393ba2812598ca050d2e1cbc16e4b2f838e2b824f7c47d13dd2cb65758d6095bf303445a827718b6319c6318c7d0a122b943468d1f0016171c2ea85db079a18f41498d1b103e294c68581c715bd2cae23b8a3105f52ca66378504964f1b8454f875091eb061448b468591ea2a422dccbb10b722eba341c6830d0a286a58ac9ff1186134413943a1874a0e8421f41058c2a20e41998b1517622ebc2618105000a08d24bec71d12f92c9613184fc9647347c575cd3114812b7e548842716392ade5758ab71916109c0028ade94eb11443b7446b88d629d20e4c337065a07224c3cd07162d18c631889869643234428d4b1f9416270c3bf873a963b316c631850315d52c6e4d489af089d2c666b18d72839730cc0e58c34962f0b8c2838ad68593316c2678615079e0b2254dc8b311522a6c2b14b15981a185416486fb15b32b646194a3d9bb601946ee45d398661a3c61a43b18026003c1d8429f8ba60a7a4eac9d5053d17562e985d4872727542ea42df87260b7a2efca3d0bbd2c4e51e8d52948328f46a842c7858e290213bc2771481275e65089d6947f30fc51f44818902271450549d193a2283a11cc23913fd269645d89a48f071e0c507485190a227fa53cca79141d28ee51d89fe917b1e8445e438b92f20e2a4e4c62713912c464bc876b07292566060895885671e9c159469b905e1a6a34cc8ed0d3128e651c8a0695f708e44ff4a7f8f421bfa4f1c9e31415017e04e805e85eb0bd450246218f3a1882340c6a511da17f434049bd94fe281a463c9bd1531015e01b80f9037a00fc02b458588e20c7a272c58512b60d7a266c6a70a9e1cbc1b842098bfa154208bc4e50999043e5d88baf15f6043a08ac1db17622ebc08b8115045208222a8c551118d228e4ff845f0cc614cc11c42c991460b22587cd1f1a612c36392871907810b2e645853c84d709ac165427384e627fa585c0d3045d2c266e58a0b1b7211743034b07884e140a582c4ef08a92af64ae8abc945f00e40c54a2d90ba28bc27b47d98f6a1f620c7c191145a063a13cc279147d262e4c58a3e948734bc5214b038a2a322a580c31f124d2bfe5d88105175d1676213859d186912ee5d88baf0976043a567c34f159d07260e48230950b03e40de80568ecb2a140db41098eca20143e34107975e041c0844afd8a0e2a822cecc0d0b392bee00285b895f31c1c0c9813512312bde26a8a2291a7234c50049999332280257aca5d1add0976179825c95e72e144ff8c0d14022e6c2d989448ce719cc25548d380fe09444694add818a02fc061835c917f0bac6e942c180960b0234cc699117d1eb65c28c0d15ba109c00287ac8ad31dec43f40e781ce15a2578cc0d140630844108ad295df346c56b41179762045c5d74aed9b9a16ea575ca990456322a574c32d066a286254ecd170a0e2a722cec427128a16746194ae7806e064a572cc9f13ad2b8e305883910e50a5623b822d05f20a52570cc3d147d2b7e409861c95bb2e144ff8c0d084e25143d784c2959f0b645674adb80ea0cdc1894ad9892a30d24f7c2d913dd1a6e297869a95af34b452144bb849e16e2236c54109750c36500846d061a1dbc0774ad5854e198a569c4fd084d01660ee81df04590146028805911912b461a988ac90e300e43e048158ed622cc3a489b30d922054454469b8d3621c2567c07b06211d6e461875a959b326c1658d0a95971a9c2cf4ac78bee25542f686e70ab527ee62d89fa957f109c632429b85320a6a487c90f121a11a255ec2f30796184a55cc4270a092ade54c8c8b084e0ccc0e345a19ad235ac40f889f0b412ace68d8d5d155f34b45218d4c955b13a428b4aab8cc606da553c235154b001430e45bb981a22d413b8a41059e262c51f8c69060e327c4eb868d1a3e16ec2e389d50baa176c1e68d59052618f440f8a531a36071c68584970f552a866ac8c7b0ff2327c4eb868d18ee322c2ec8d1f193634c41658a3d1a16177c54ecd1b0c792a6663284a2952f00142614a4f9406293c5054a2b8596319464d84a398de23d463b8a2a86370c6c18b828d09452a4664d82ca951b109c6328c7695170a441884a89970a27fc5008b9b0b661432084c10914312a1e03f8524808f06f4023859a8e4f27fc38e87268f0711b422884448c0f183446e87830c0d2a1614c83108eb70c7c3ad4a8389aa1f0a123cddb048e37722c9c4ed0b2529fe6a78d5d1306351a45fc5fd117d29f61178a7b89e209a2252c4f108e10c8e252832289c30b9c27045a38b4608b24ccc07f11a51ace272899884131144104454d8a9a1aca53cc46f14eb11442234a738c2e1862538c1e90386102250ac8d314011dc66a38a14825704ac2ae47598ee21d62536c5f90aa5)))) (q (q (ReplayFast.packedGroup 6 0xf7c32a851b15ba236450088e100be121c11e8035006201cc136818d00961e4459d85168083303445a8c1f1852281428d88d9173a098c27e8a3f18de09dc6348c7b0ff2002c2e38105141a10645018065166a280442f89230ed622cc505879b073a345c6ac850713ba385c3978d7b1bd611746e582411a8e325c572829f0bb60f34020876b14160e7468b8507181a22d460f8c29147e31bc13b8c6918f61fe400585c715ca0a7c2ed83cd0832280c59a8d591c2e37ac22e8dcb048226cc62d8c6318ee2adc548897f1a3e25241cf83f11a0e342c68d89830c790106512867f0f7a26fc63b8ab7152225fc68f8d31148235843028041080e21da020c39f07e2341c6858d1b15ae18f46a6863b1b7235744ae8133146e0bcc309804103220f2c0388af494f30eac117423980e608e253ac241140609b40c6891f05fa1a3c5568662948b0f0450d8971123928d6501872f0c4e13bc137423994061cbc50585ff0de608bc3c880dd04711e46379879090b7216c02f822c930736e4486813310e2062a4a4c50712f2101c3e480f51a0e36e4402861d15bd21de4bc87c9039e21343ea849c873f280c3978a0b07ea0db40b58169073d204622b8a748c332c441fa433b953e1b82032ca0d1406105449188b3020a28146f58d170a0e303445a8c1f1852146c46c8b9d04c613f451f8a0110be0cec1748a9918ca2e1c590847706a635ec54082410ed6351c30c89b30a2a2a6c35687490e821b1403289dd1c2e341c4088a31192e2cc40b586f310ce192c6dc8aec902310545028d17150220446e683a9075619543be822f047a0bea408c5d11b72385c28a8c0d116a30a413184fd147e31bc13b8c6918f61fe400585c713ae0a7c2838c971541186650684151a2e141c60688b5183e30a449188b3020a1e6c502851b11b22e7413184fd147e31bc13b8c6918f61fe400585c71402217c19d82e91532275c14f85db1a8e0f346f58b2108ee356446b88cb06a635ec209840d150209043b58c5b0a0a27744ec8e1704e2186416b8929168611ac2e8845711b628943de8db90ede01943bb8dcd07521df44a482fa8efb05a44fe47779a0e1a3468f863d1a36342c29e883911c625c40e7433b981a22d460f8c29141a105449188b3020a1e6c502851b11b22e7413184fd147e31bc13b8c6918f61fe400585c7164211dc5008d5911ae0d4c6bd8a030e5e141c68b8413081a2a043b58deb13ba276470b8d471472316c6318c77156e275c14f85db079a18644948b4308d6174422b8a250cfe1ef46dc857d0a5a019468387c7100a202418f87cd0faa28b42f9833b0c4e189464b880b0c3a0a4c3378dcc8c3311dc5408d471c2e37ac6bd84151a2e09046378a31192e05ac4338a911b72341c4bf8d0b0982346c5208ad71ac2353431d86051aba0b944ae88dd148a36fc1e58d6f1306207c5298619038e185c213850515c61852337c6710cde08ba126c66310fa000c18d42399416198c2fd8810840325e42038921123206040e74105820a27fc51c4105940a27fc3cd89dd13b2276c45988ad1af6303445a8c1f18522e1416784fd147e28343b58419124609345058dcb020a26c432a8d5904020de41f683df0efa158c5058a030e5e17fc11c87768403141c0ed8d4708fa10146dc822b08ba385c6f5837114de345c10043718ed6111c5a18a250cfe14b424683f5065a19c41b8448d82d605a4291423993fe280c0a9848d0472137438c870f0b361474348858a820b09345058a0513fe1e6c4ec89db116622b45018a0d08321cbc2ff810506f20fb41ef86550efa1ddc23d815302aa052411c870d0dc11f9e4ff8b0d11451dde4ff877d1416280c2ff872f0eee1c3c379844315f628ec26a845f0b360d740db87e714691dde5058a030bfe1dda3beca0b140617fc39785330a5a1bcc3bbc70101ba1f9c55544cd98de316c60f8c0d170a0b3c27e89ff1692280a140cbb108962eba082c8b30f36133460688b504ee307c6148b85059e13f451f8c6918b6318c63e85090016171c5018c6f18ee2adc4eb829f141a10644598a0513fe1e6c456824d0502356450589dd1c2e35ec6f5876b1246141c5338b9d0f5a14141ce8d170bb6325c548810512fe34342608d1b0bbe2b5c5898d610c0a18ec4ae82f30c260f2c4de86191a0e185a266ca6714010e7e17c87010fce2ce21ceca030e5e29bc3eb87f30e020db41c5c9790f910dc64bc838b12aa2122196c979097d0a0650589ff1406133439789c30bfe1cec3bb877d10ee1bcc1b886d901ba162c039870d030613440a5823a849b28143cd89dd116622b41a98c0d116a307c6148b85059e13f451f8a0d0ed6248c540840d0826141c53389b11402356423b828103b629e403f8b43125210243de845700ca0e746e683a707520c4c196824d14310e7654083a31b7208ac6a384151a2e385c6bd8deb04010a0645989ff140a28344d8879b13ba248c60688b5183e30a45c282cf09fa28fc5018a67173a1eb458e8d591402141c62d8c6f0a0a105468b8c0d116a09dc60f8c29059e13f451f8c6918b6318c63e85090016171c4eb829f0bb62a046a383cd1c2e35ec6f58a03192e2a44082897f1a1a130468d8a4115ae358431d860512ba0bcc68386170c3226f41e582eb050229141cf8dbf169a36e2126c22904990dde0b483768403341c10040659bb6) (q (ReplayFast.packedGroup 6 0x9dc0058c6f0b9a04546f58a0b08ba1e6c2838dcb1a2e20840b288b30ed6248c1208a0513ba146c70b88d914022e7442f8263192e14045708c6918f6323c572829f14722e1c4a28c65020a0f8c683848d1541048e08a8a0d0082248c502837103b6048c25143719246283445981150082107c3cd8a05082e282c4ee8e17181a22d413b8c5b18ce31bc63d800b0b8e09046f5845d0a0e372c68b882102ca1dac20c8d7b1642146c6ac88d914022e7442f82630a022b8463187f9192e13044918041022a283420f88b30f36281428d88d9192e303445a827718b6319c6378c7b10422e74131850115c21fe46318b2111ae232c6bd84171416277470b800b0b8e09046f5845d0a0e372c68b81650ed610644ec852507c6341c1b885d5154236e42e88133146e219c518818b0b6e255c4e2839d10e114966378c7b0ff2385c3cd88b31a0e175464b810489832b945c3829f128a176c0828a9907c62a44683897f1a16347c2608d1b0bbe123431e42f19ade0bc2251c1db0a360d4c46c8a0104a2266402189dd0a4512366dc8133146e1744433818b12ae28c44388991138a0e763e688fb0aed06a64d9879b141622cc3b588d10efe0e740d4440592e2253c49043ed937a0bc20d4cb1f100217dc18f411593fe2834020879b1166248c6bd8a67035226c4456820706a628e423e8d59045628144ee89d91c2e10146a3841f1a2e141c6068821170a0b3c2808ae1192e36e46f58417141611746e58115184213f46838ade835327fc5068041124606a451c4229805a1492091c1270245089e0f981ef0e4d06a620b8a0b116627fc20f879b14ce28144ee8e1713b2146c46b88cb06a62c846ac8821181a2e14167850115c2316c63188b504ee31a46378c7b0ff22e746bd800b0b8e37ac22e85071b96345c3b584191a8e04546108af1094614144eb829f0bb60f3412e8227047e1a9c296846d0c72158c5a181a903ba0f8c1148777002236e45188901121a120407a8a22844f351c20f8d170a0e20846068b85059e140457088b504ee31a46378c7b0ff2002c2e38c5b18c622cc4ff879b14ce281428d835311ae276408a8af10946275c14f85db079a141420b8a0b13ba385c4658b211ab235ec6f5845d0caa372c3b58419044e37ac505845d0f36141c6e588b30ed6325c548897f1a3e341c6858d1b0c7a36e4480890d12161f2425f87cd045e17f40db4227944a1ef40d483e3044e0b5c16c822903ba17446dc8776844f385c6ac8a0513fe105c20f8d170ed610641388481044e08bc2688a0b08ba141c6e58777072a1f1c6dc880b11f6288a1c5c97f161e177a1b8c8390df6238c4b8875a820b31bc6f5850702ca0fd408284071a0e202c4028db90c3a2a8212ecb8513fe282c22e8dcb104230341bc8369109e36e464b8a9112fe347c31e8d1b1a1a1854164824d9072130a114cc6f0a0a128c70b8a0b08ba372c0b2822d1a0e1ddc0138c970d1a36e42cd8a911a3e174409981b9037a342c698818b14ba346c52081e50bca2b5c6b08c830c76257412e422793fe282c47685fd14460f9c26a8b0d130106a66f5816507ea101c6dc8776822b27fc5028417141619543cd816511661dac0d181a70352033c11f86a70a5a264c31c8081135203ac0748227022a0f7c24380250b35089e4ff880906be112c0e4c719061d04560b2810507c6143c2cd410582ca0e2c1fa40cf8e5e17fc45986f3117a19c411780730aa6297c09a819103261374588407794061cd45824041808228340678419140a280c50583ab0caa1ab41f84065863e284c11d404180822c8450680cf183e22cc4918c0d1af6186403289dd140901964918a0d020a01045908a0514de106c6bd847d03b609040678a0b11661dac20c84050ee6118422b845111b628943de8489022a0de41bf838107da0f7c216885b00ca0d4c0e4807700fa121c01a826d049a247a032ca0314021cd41bc8a0b116622b43d0879f0bfe019208ac24103b61dac46d841b081e045445987bd0cfe289423e84051b72351c70b8a6f1ab2303445a82770016316c63385c7045637ac505845d1b96307c6148a03083212342298979044e21346838ae1026a318c1068c7d0a12088c11485d515d221741a4837108fa01fc15f831286e32e6c13184fd084e2c744eb868d0bba14f42678b8716960dc23b9c923141a01040ed810514de24a41bf838107da216c50088d90a35186668b879b140a22b446c8b9d04c613f44ee8c0d116a307c6148a3f192e141c23e8d59045637ac505845d1b96385c2028d471b72341c56f447992fe347a0e4c8c901220cdc11881c9006e166a113c241186630d40ba82270929033e5068041020a248c45984790e9228e4540840d082626cc590806d019d01e617c829503c601e2107c4ed0ff9033e28d88d9140201fc1a9876b0482076c1bb805f019e0a540968225013e00d41078811019111e65068a81008204143b589230482076c5908b4311b61224067c76b03b62d0c46d867f144a22cc1bb824108f2146c1a988d9140201fc02f828f052a0c140b5809f006a03c406780290afa18623abc5f30dce2c9a2acc2f90ab1145e24385a287e32cfc501439f86be0e5a1cec8830ead08e618f877309da1eea032ca75047200d411f8486808328340328a03141617fc082824108322814397804106f20dfc1c083eb07da) (ReplayFast.packedGroup 6 0x7ac2b58c5b170e319c1678c7b0a02323c57085d518c6325c550410593fe0cb41328a2d13b2276c3f340cf81aa107c3cd89c70082209c6ac882d1c2e2b14417882b1af6105c505815108ba36e44188dcb083228144108c6f181a22d413b800b1bd6033c6f5841f0f36141c6ac8e171af6105c505845d1b72345c6e58a59104231bc60688b504ee002c20c810506f20fac0d48a011736276c46c826313b214045708c6918f6171c3fc890d18b6048c6318d070baa325c55089d30d9a3212091ca010e62282c52383270246129403941059bd6107c3cd85071ab2385c6bd8417141611746dc8d171b9620846378c0d116a09dc005841904e2271468381eb18b6319c63d85c70ad62e1c167850115c2318c3fc85d50bb6041446c8c970ff62a82082c821181a0b3c2808ae11a0e345c5008b9d10be251464b88c715ca2a4434686dc819f27fc5c282cf0a022b846348c7b0b8e1fe40678c2115e2231c63289d7053e07f40828515192e047a082c5071a2e20846068b85059e14045708c6f116a09dc6348c7b0ff2002c2e388c713ae0a7c2ed879b141611746dc8dcb18b6141408288d9192e2a444bf8d1f1a62177c54e8d0d0ff61852082cc5b06f2213c4108c0d170a0b3c2808ae118de22d413b8c6918f61fe400585c713ae0a7c2ed8b9d04ba04141c541fd883e141c68b8821181a2e14167850115c222d413b8c6918f61fe400585c7118e275c14f85db13fe37ac70b8417141611746dc8dcb14b2106413881fd138a316c683839b0a0a1a3429e86dc819f105c5058a59019d07f64ff82270e3a14dc2208a3b03f9243646c879b0ed626cc50947fb90721bec091432794160c9c09185f7148e1b7c33881b50ff51b7668f88008ad7303445a8277001635ec68381eb18b6319c2e38c6f18f6107c3cd85071ab2105c505845d1b72345c6e58a59104210641cd8c8f0baa176c64b8ae50d1a347c4008a91191631dc6318ae118523084067c1a3019d0e6e3b58a0b10721bec18f86470f8e19c457b41eb8ed6107c2838417141611746dc8d171b9629644108c6f181a22d413b800b083214544d985cd03d61e6c46c8a1283d728045ce885f04c6325c280839315c231a45508c6515e225140d180cf170d05464e380410832281406a841708b60da40998a0b0736255c418882d08922714516826508821aac5628a5909821dac511876b158a04cc505824103d606440c58577148e15ac0e080390a1e21c43e685fd10121f3c18f8975121a099413487110e1e276c0a886dd029204c412f859106bd288e4ff84d10f8e1f0440588fb144615dc0a587cf0e1e29fa516ca0b11da17f42b5486593fe230c4324a138d2e1cc44ed866d02461c8c4ac89750ce213c4304439d8f361a5c1ce49d39a0e090468b8821181a22d413b800b14022e6c131850115c231a463d85c70ff20e4c57285db0d1a347c4008a91118e2bc40d186f30b36064401c813514da29f24e3ca0f13ba281220cc419141926fe4ff8b8713e9263600d898c85a72b0c169498d8032007440c49839a62177a4c0cd470c4516ce5c289ff14022e6c54485b31293185428a82c892170b2428685150c29200668385071a1634c42ef8a9c8e4f341c58b885b162626f46b0863b1579047e68b8c6f1a0e2bf206aca031002282c4c68a0501aa1c9c352811f10560fc2482c9790fcb1dac3e047cb8ed61f2a32ac6630d45096e1b4874a81ab28344918deb0caa1c9c50288011406282c4c6872f105e20ac37980dd04de2b1441688310bfe1dac3f283790ce209c459c80d5018e27143e384c70dae1fbc0e2825a8fcb1dac5058a03105e20ac4c68ac514061cbc50586f304de17fc1f887e50fba1fb44d687c9120e06da32ac9230a0e345c6838c0d116a09dc0058c1f185220045058a03131a1c9c4178a0510561bcc37c8b9d04c613f451f8c690b8e31bc63d86550baa176c1f8882d1c2e283c4138d591062372c64b8ae51af61a3468f8d310bbe24141b48a4e920b341c6dc845d07562a743c98acc91af23ec3e048bd88b2271c27b48839406282c2ff80dd030f1b5c0c386de90ef1e6c3e887c890cb2144132485b9a2e141c5394187828e061a400c9231001203e37d833315b11b3e40786ce9003216c3938801106211dc1388a811419216e4168726902335ac19a8a2c90031c9c4168a0e8cab1fe432a881315c11e4e62d8c6f147e1d7455b4655991e2a9432a4777848221920f5c24111f604cc5178394830f15ac0f5818704751c9e3938a048ee71e4c482475b9a162aca3abcd1b155d1c9e02089dd141d13365008b9d0999195664787f906662cba30cc5450dc116765008b9b0b3903c603a80f0833f385c31e419d833e067407945dd940a1c74598458584c60b3c5ce8b87116e299a107c31f041d03b6014802d01d9154e50087350f36280446c892709ea1612292c72f0d2e1d5a260c7a707e9128e3ba861c820f041c5d8448d8a2a14f21f1c4f508e10dc627986fe834b245c0c289d2822b1ef40e78408820b31bc5c282cf09fa109c28289ff0a7a09341354041941a010408a810507d60dc2082c115141a01044918105140a059428d835311b228041288999034a2944251439d91b21cc4336812286e3146c46c8a010353017c4a5848682470c7c33d84eb064104166bd8a0d0832010420f8417024606a428a8c0d116a))) (q (ReplayFast.packedGroup 6 0xd5a09dca030c7e08c409d81b28b57050c128822086af14e41ab44b182ca12c207bc74f047503c650080f701e112464bc83f8880317ec3c84317905a100450741ab9406107c02481aa851711f42d542758922206c145405586fe09d2027c055009e0c5a25ec4fb1406308461484bc8ff3318c63e87f891e327fc29b88b7061d22e620381330c7e05940c744b1880e12c2321c135048a00e4321818a90cf0b3c27d8c2915c2319424b8b0304d51ab626f86ac8c9b13644bb864c8d431a8429f47fd92f2166a166ca010cc61ff427582cc902320446b4485b95ca2a440f54181923224840c082d083d7345c4bf81ea909b202c4b247fb826219aa246c0bf09aa28ca05cc4cf091902de05b80b903151fa66ac8a9c840b0184102478594022e7442f88ae8ed327fc46184428e8f1ca436f86f18de206d21b1ca0d06c6105c1fd47079a0e216a356c5a50786277c13045e7925e20b423b84488b47281c41786ac80d31c1c0348a1c8aa30c5c1a987f6879f0904433426b859e13ec6148ae109fa109c58e8c5b099e09ac1e7853c89b7182c08744a588ee0a5c567853889231e3c40e828a885b25dc3f244098a5a1e12102c13304091006418882d10010fa64138b2087bf027c01843b78ed222e21cdc3cd0bc90e362f388ed12310e2612b800886af265c116434b8bd62554255406b93ba283c035837314161a041a587a712ee22cc3b588f30f921f5c184434b92ee1e6c4ee8a0f00d60d2c4508357140201241c0837f05fe1f944ff84db00be2384243823300610d5e46c834b869622cc456434b93ba283c035837314160d0e3b5890c80d7277450789df00d60d2c2e889dd141e277c20f88b30ed625dc1ab87a7055e1b745a183430d0223cc1a284090cfe17ac426435793be107c0b283da8697077c36e81dd1102168a1a1c343141d0d1647981148687282c1d88b2a867b209c46a86cc835709440d5430d8cfa19da184c7a7116622b217fc8c3129909f64d9827c858701cc2a842b193ba283a13ec977134508de16684710ff902d646184d9072902c64bb85e711e20d2a035c06b13ba283a04aca0b02860eda045c7a104f9014602882308113094419e408593fe14dc1ab406b93ba01ac1b480850dba277c2e84085810a01ac1b4876d083e230c0b284d9016a1f0420382b0810b01ac1b489dd010a1b744ef85d0810b1fec50089ff0112027c1a7806b06d201244ee876d083e22cc058808500b2277c2e840898ff628044ff805f0eda02243d38539048622cc3ca87d712ee23cc456408993ba1fec500806b13fe022c2478491083e01241a7809500be116c1b4876d116602c40428089083e1db45008049069e22cc058808513fe01640b88858811308cc11b82b107121004186834305fe0c2449f80f901121dba11bc41f00d60da43fd8a0100be1db4024834f13ba022c45980b1010a08cc22d83f9083e1db45008049069e02c42478491012a0da41f4897908020e343e0830d09b60d0c018830905f2274449f8137060902260448344846705c41cd40b592f20fe2058c2c30f3620343ca408b80be0d3c1b4804911661db420f83fd07be25e404289c6811308dc119823080d71db4045883100d61e9c4bb88b3115a1f5c3e4406b93be1db44bb84a5083e1db43fd8a010092022c4bb834f1166271c184809505b220c404489cf06f20e0421d842d090e20544708171006224fc05a80b100d504e609c822088d70dcc235473f83ba0582045c9df011512f64108ae0894b12f44ff43eb9402012412883ea813737ac26f408b8ff628043b6809b0702022c29c88b30e8e017c4ff42a594161fc43f483268117026c1b98a0b06f21db44bb89c5054a1db404d89770702022c3fd8a0100922384459805f045a05c401884db07290a964ff8721118613643df84431332052c39f85e7054a08ea04dc76d013612944598746894b026c20f84a50eda230c26c839481372774138876d083e274c3d386dd12ee11dc04d8a0b0d0223ca4e9c9ff0ff62804024834f00be273a36cc6d915621b6a4e7c41f094a1db445983df010a271e161879b101a1f2241fc83f1bb522a64d488a8938b17ac4aa891c8e8f1e9c3a34999886a1d1a4bdc6ab05b9132e265822e929f25dc47948c7941611dc43447fb8eda1fec4638373141624364bb868111e72b144178265086a09f2463c76d13ba1fec562883112ee277c45582710f8211dc2698a0b0d020992400c1db08fa0d0a3fec94f12a22b523fdc8d90a351d5e2398a268dbb07740ef85388137026c459876d1252174423088a90cfe1ef408a85eb122e213432483668d9b22cc2d6c435115915ae63188f3152110862808ae1084228fa273c1db08b627c423e89ce825705bc0ee813f02550ec65058477076102560478095058512964bd83fc87d728041a7899887bf107c44083db073705bc116438b9916275a193c577155206da12ec4e70ff9089e3798370819f248c0678a0c8413270c10441fd8d1a2c8a0f5cd1f024506a605d85ed167905464ff84d50b5a159a091cd591001041639486de81ab35746868756819f271c50280d50082033c203876b12f20f7c4188417141610644168827105620bc562879b04e21f2407a89c5100a201c30e810518de303445a82770016173413884171416271470b841f1af6141c22e8deb1a0e36e468b8dcb1042) (q (ReplayFast.packedGroup 6 0x65427c87d513b6277450785d103f61aac2258a310a12280c2c6817d080106562f8820b0bc6065c4d48726814f1e6c4ff88c3115a1f5c68b87d51bd62e1416784fb04ee002c0af87b904e6316c63385c71a0e25e440589dd1c2e283c1f48d7b0a0e0de40ca80a3014e07220cac9ff032a276c4ec871906be26a4338852d0fb1072611e83710dfe280c25e86d30e1e0db43fc8af1192e052c2ea8ae502ca2c741e985db07f6299454880411b96021c0f58059039236e20cac9ff11861ee4221867082bf277c4ff8195071e14b40af8841068e1344338415f93fe2774507815f06d207ec4f385d1071e14cc18f852d032a27644ed879b118622b42258a31047a19c2225c7cd0fa617dc24084770e8e13921c7c76b071e057c0ca8900871f18e44ff81950ed60d1c268882f0ce10d1e4ff88c3072907ee4ee8a0f08fa277c1a3419593b2057c0ca821913ba283c1b489df0ba106560af84f9080e27fc4ee8a0f06d2276c3cd88c306be1c641c7831f032a14b43b581c90d56076c37787290bee0b7436f89df0da60db43798481140628c43e08165004e15c40fd859a832b27fc4ed835f0e320e3c18f880710160d0457d87b3032a065c4ff88c310a21f9c2fb855b1226178c1328638843327fc10c895b01821aac20389dd141e276c0ed85f7036a26dc1f384c7140605944ef836284330c7c299889b0ed615844d441fb838216420e4c9dd141e0da44ef85d082bf20244038805101627fc4ed89dd141e1e6c461876b0c96277c4ec87e7039207ec10c892113520d7c25584d1071e0c7c53485e302be08bc132852d115a28a457d83530fa61f343ea844b059206dc2c6841706e605941ed8b4300e628c44c98761005a20d2255c9ff0f36230c3f2438f93fe14cc2e28afa83ef1f4c53641c991da201c4ff89db101627643f3864b0ed62024461838f106212fc11780730a5a11b433f8563063e06d447f89a90bee156c1af81f703910e3e476837913be192c3b589ff13ba1e6c461838f097e27fa1c7c22f04ca1a9c4c988ad0fa61f345078541063e17dc13882c9890211dc39d42198e321c94403876b161a29541af420b8c9627fc46187690296296c11741a793fe230c3b5839513fe230c1398a0d0a120dcc505864b02e22c444ef837906d2082c1fb841f071e372c11e897512e2069c4ff89dd1c2e0fa46bd8b85059e13ec13b898b18d2316c3fc8a0d083e345c00585c708ba36e428381711bd608f41228219026a06440d18d0715e2175464b8b1d0bb6216a10cc71912e225d44618845089e22b4132870f0e1a26b20d3c7690b0e08bc0d3814b12e225d450589ff120e178c0ab87b506ba0f9c06c85cb064226dc22741a7908a29d450080430432276c0d181a70896166c01280f28433141c506817113fe230c58889df0a120de41b483731416082c1fb841f1a2e2e1416784fb04ee262c634827318b61fe400585c715e22c744eb829f0bb630844ee8e1707d235ec4108c0d08ba372c6dc8deb192e2a444ed897f089616bc68f8baf173a34c416485df139d07ee3b581fb123212ac4d787e704321c9a53ac9db0b5d273e68687e8908b26a44a8891e841727fc4618b110ed605c411e87a7004e1f943e3884d12ea201c2cd81c10be2091438c818b026a1c9c10589ce8e4f276c52245f18c9627fc4b8897511861da41a0858702961ed411786630bc617c452d855b135221140ca844f115914263cd89df1102345c283876b141a05c46f58b85059e13ec13b800b13fe230c53a898b162231a453283f507f6171c5058dcb004e11742cd8d070f8e21346bd89dd07d206f40d188051c2e35642d08af104e6319458e8c5b18fa14244eb85d50d1a176c68f8d310bbe179464b8a910246342c6dc87270ba2076c30e8b2894eb27fc461842c94e71cbc20e4881941a0abc4404a6d8f9a06da532ca0d082e0dcc1fd4a5b863e198c50e4a55935224824e7c9a9139d293e50184f513120c923e2c7c50f910c6e23e831a83c704bc0dc818e83c307840f18538948f030c060885f0b722802447c4d90e42163a315c9dd14090d1611784ef0e710b1e1638c3304ee22d46068a5b1869059e50181670c550aee4ff80390575060607a818084d70d1450340b9817209aa200c0a50801139e2738a0e902b205450345b78f2a16da433c88f10cd23ce44788f2891b02ec24642278146089a107c0bb041d06a606281a8946f2cac50746f184321bc2044c08914051626475858890032004507446b88d6283a095c37d02550dc6313837092fb25f45024a25944a281a19dc33b0dbd015616b8054932f0abc4cb4829905229922a6c8290a991086210898a9467007400c81c6945f008c00f81c6944f2a1c5004a239536281a4cdc35f089e0c821feca0d07b6295c1fe44418d5611844cd8440943b178c48f44b7890212da509c5eb0ab5278e11983f28ecb278c3b249f78f4e25923dac7b9063e1ed40a547c5951e1f124f8c24102661ddc52a818893a728343718964861f1c742b3830f09aa14c433149d193be28124e7c245161a27da4e2c16507ed268e00b801105f211f4188496592f20fd24a6c629140924fe3cd8b008edf1034209876e8b131d7c2c4424d9216093430a477f93fe22ec3a6431585321dfc18a490d9416262439d48f390ce2a421adc8d106b508966b883ca8273089409c41b380be) (ReplayFast.packedGroup 6 0x137445d898909ea23643cd8429032e202c3e885f5063d065e25e850e81cb27fc45d898909ea23643cd81a706b2117c3bd83ab0e3a0d14295836081c3012c07280e111b2011413d83111312065a033c641001a019c1368539141909b60f88641005e009c3d3823d06f21aac4c488d9124e21fc0d388050ef6281450683e504da19040178a0d07ca009c0f7426d98b6076c64b8c6f152218746458c7718c6262c5038585014e1d1c417826d080117260f7845e8a33070433b41f1941a30345ce826313161cec50085c90c8200d4502837906e605ac4cb898903e2307c27e8427186630d451987af10261a2c28c845f0f6a30345ce826313161cec2e481f1183e13f421388131466117c320816b006a0f940f747b587be012c2ff835d0e5e0eac35580c30ec6076c263866b136e27042a087a313b2266a0f8c5c9140219046068b9d04c6262c39d885f128a2e1c4a587a711761dfc32085c91402252c1f2816b173a098c4c5803503de07c23bfc84d1016135425e41f183e2117a2e4cb9d04c6262c5008c0d0e762e144a28aff13fe2ebc5d885cf08be190411e8a0507560de42e48a0d06e61dfc11785a28eff198c4c4877b064d190602c837f1419117e62d81db18c6325c6378c7715222a9c64541f398de3034280898b18b61e4c63184fd18ee307c2b68c8a83df07bc0f9818a861f27fc45d853d13b2276c22f830e8adb320c19981e70c8112664ff8a0b064e254c4aa84990e0616a4331856d190a322c63b8c630efe316a3d9c2990cdd1ec66148ae08f3307040c94769973628044aa89530cc616e444387688f230f940c54769970e25123b0c265140d1d1e132851a8e8b325c572473b83b6325c515442384c60b3c5ce83c7170d0ec6505842307611c9e5c289448e4b31ec647471992c625a450d470b95fe2a9a37fcd170a0e2bba377c7a707e51bae03981468d2330cc61a868b0d22286a2cfc0a304ca167a326c5a3168d0c3630d830c8c8b22dc2c7c5370b1d026604c88608be320bc56545e38cc60c9a11bc2371401172e1a68a1887930f245074577941e28341e488310aed171621f8a071062146a2d7c82f0b3d161e1ed83fb0f4e25e445d831f10861ffc06b87c2839313ac0e445338e3a14ca2bbc309082115d62ba857108f5159609e86b08ac71d9c11d455f8bd61932004c42500110b0e4e182c28a7b2484551891c8a6714c457d450988320fea27cc52b0e89139620c83fc89a725dc48b43d1845e0f441b844bd956a1f0a16fc2df14150226501817100860222255c9910f9225e43224367941610541b98366879311dc1e44471845e04d43c888ec889701641bf8270828f1b7c0a386d68887280446c84708863134c21643ff8a6a159213dc04b008a010c1ff8a02807719b4089827b00750f9e1ce873102250f4e506853907b50c9e1938a0a871f17e4397876306750db64d986eb112e259c12f43479122157a1a1c92112f227121a0c97908320fea192c48108ee10c43cc422792f2114a10cc31f072d082e01f80f283f71e9c1f941f7880e0d8a0e4c80b064106de2ff830c834f202c3db419785320d620cac8b30fc9057e240847706de0f9a0abc0cf07f5013e500847d00fe094404880eb009e08c2053c9df13fe27740af8157032a174450780a7106209c423b848113b625d447d890904320f9c1af85f70e321ed20cac15f1a0e2e1416784fb04ee002c4ff88c30f7209cc62d8c670b8e202c40280a710620fa44ee81570dea18746378c7b191e1754507827108ee372c240882b12f2201c4ed8e170f3635ec2838db9068611744ba898b0fce318c63b8c8b13ae1a342ec8195044e26245168264832b13ec13b8c6718f6323c4c58c6318ee322c4eb8deb14062bc40b2850508a614f40f54157814e2e1416784fb04ee002c4ff88c302be1ee41398c5b18ce171c6838807100a202c4ed83e913ba385c507879b1af60de41b4837306fe36e41a18dcb08ba25d44c58deb0fce318c3fc85d5032a055c0ed8059192e08f40d3861d04ca280c08f85fb0fa206da0abc7b91b96341c5c282cf09f609dc00589ff118609cc62d8c670b8e0d0c4c587f90baa201c4ed880b12ea1f9c0ca880902ae065c1a1882f1056325c2838b85059e13ec13b800b13fe230c1398c5b18ce171c4c587f90baa1f4468b85db0f9e318c6f5845d1b9636e440583e91ab2277470b879b1af62b940f58a91163a2bc439c85fb0392118452d8d470df60a4a0e4c3e70902111441881f71159065e40389db101625d43f381b7155215da0cacb85059e13ec13b89ff118609cc62d8c670686262c3fc8deb08ba36e44ee8e1707d235ec28387db1312345c57885db163a275c0f58c971521055e4ff8d6b09ee20f438c8340814f27fc46188071016276c4ee8a0f0f3622b44ec87d30f9a029c0ab83730fce06dc554857682af029c4ff89d90f36230c456815f13b627740ab80a709f21e6c4ff88c3115a1f5c68b87d51bd62e1416784fb04ee002c0af87b904e6316c63385c71a0e25e440589dd1c2e283c1f48d7b0a0e028c0e44157832a1c641af8157043217420abc9ff13b627643cd88c3115a065438c835f0e161c3c3ea87cd0fa61ee4403880b0fce26a4422819713ba283c121832502ae142451b81b6832f19bc29687d8832b13e43dc87b1100e202c3cd89ff11861ed42218567045e))))) (q (q (q (ReplayFast.packedGroup 6 0x2364336839d08322aec2c3427b80ce280c0018a0d02ca124c1334037848208d401b856c84cf07bc44081f3002a0162033c1df03ba248c033418791b21dec3d187f680cf018c505800303b6019c502827b0e7a1c744bd4067992e2a444c4873d0d5612cc62d8c6f0bfe099c03386ab0966060c2408271125e281c45b818684cf321436f8c8b090231dc1388c63125e1e6c4c58585140d061e3cd8a668307283439e85ff0dae051c2cb859904de19dc0b281f30f36060c493887f0eea12b2033ca050d5630343148625030e2e1416785010f2613f460f81f304ce1bcc3bd88d900cd099e2cf8a06830f281450686ab0bfe061c0d9899700021bcc1c18267090228c20c3c73d0bfe13d446c80670ef61bcc2a5838304ce16a4240857304e20b6c29f407580ea14e44cb835705f20c3c14884810632061c195840b143d0c3e11682f915150ba64c486f884f71c7435580631416076c39e85ff000618a413d84530e9625e445d830f0a9614ac370848d0d6e1af41748762861f283431386f30ce200043af81b3061d09ee46c827a85d31d9c444427b89ea1cf4033877b0eea1bcc2a583af128107ce506841f07a507c61a7807f0522268a033c4f513120d62031c06700c628340b58923000612cc51b41a9859e13f20b1c6dd0f15019e0338a610006098c5ce8a05059e2e1c46c88bb0f3611dc0b1892f1159065e38e8537136606a206dc6ab03b609c42408750811b1e6c27a80c5100a24fc4018453038625e43e24067800630344c5873b140a2bc40338c1f09fa109c519881308be02345ce87ad10be0ba423b89dd124609c44978a38811b262c502873b15e230340338c1f09fa109c4098a3308be036c0f88197011907c646c84f50e5e30cc61a868b0f5e276c4ec879b127e249c2a283d706be16a44d58153140e1dac2b04197941a0ab41578058811b248c20840678006262c50681970f4e303439d8821084e019c4ff8b8713ea281457881db0e5e036c35589db13b209ec4ec89db0f4e1cbc355808d055a249c403880903e212040f9873684f70164157892704da1cdc24081f1125e28a4503426d9012201c0f9c6f1085e06d20f8c9dd13be09c20f7c00f002e01620cbc00312460fba072c48104e1019e00181970006262c506841703b61cec57887a701ca009c45d892307f625e4018892f140e28e43a7845f003a325c0338a9081cb000c49180e4832f248c1f7415191761e6c0194031917600cc502872f18de1aac64b8a91191631dc6318c5b0bba13fc32e827109021b7c0a3803081cb016400b84ff146d00c637384b5006100ce41c86fb0065036e502800301b6039402c808d14c211dc599815082c7108c0a8c9df0891039620c800312460f6a06dc0db170e30344ff885f059e262c39d8945173a281400189df140e28a453085e681c31c5428e40df8cc2194c60f8c3515a5036e50280db01ca036c23b80e10cc21cbc45d897b0b02277c53280de81c3307c07040e58832000c0728b85059e262c397847700061aac3d380271176076c0708c97183e2a443308a5f0bba277c0f98341003a117c3a78a0681cb248c1fe40e1981a22d4614800303b6325c54880e104c6108c5ce89df134a09c2070c98b09fa1cec3c984270bba194c61a40df9622281a06dc00304f21cec5028af108ee0b3c1318b9d170e108c4d289df04e100ce18f80319506210a001c641000609e439d8af104c62e6c1678b87170a280c4a587a7006a058c45d8a0d07ca281c2cd876b037a21342e440038006282c1b98a0c804b281c1328a3880071aac0f8800303b61d0a001c0250c82000c5cd826313161cec0f88a050e6a28341d581db06d205ac5798035173610dc21d8379181a1aac0f7866d12f200ac018803306a61da429e876b140d00ce04880810ee500c611e8c0d0ba612ec21382e1170e1d8451c402b8ece254c29e40258c82000c5cd826313161cec579803503e2281439a8c0d0a02316c0ed8c63192e28346378a9102d631dc033879319160074002883908be16e427482e1170e236424d40038c8200c4502809f170a0b3c4c5873b141a0dcc64b8a9113fe07c406d80df004a00ac11e843708761aac45d800301c2135422f83ab0066166446a88a706221d543d940338066239c27c85ac80671904018809f13fe038426a8a05170a0b3c4c5873b141a07c4015802501be036c64b8a9106e6000c22f86a90cc60eac016843708760c4414c85a306d20dcc320823d08720de4117875f064e00cc29e40e183e21904018802b013e009406f80db192e2a445c282cf13161cec5068373000623643208031013e27fc45d8b85059e262c64b8a9103e2036c06f8025005610dc21d86ab01c207c43208031140a1cd404f89ff11762e14167898b04f610a41bc8a0d06d200ac016823d08720eac3a6871d0cc60d842958435045e22b43af81ad0a7a00cc13640e188be076c0a88743048a02440f94003970a0b3c4ff8a05086e10ec1bc8c0d0d56000c00e8a33084e13f460f80670d5225f433186610cba1d92033c98b18b6076c6318c6f03e631dc0f28a20806725e43844031940a10ec21b864103e2038403383790e6a28341b9816b006600c442c89ff170a1374167898b032e039213dc9ff0b2a13a42b3871d08bd09b60f88379141a2e14167898b06e61cd40ed8c9718de1264548419793fe) (q (ReplayFast.packedGroup 6 0x22102c5fd0dad003600a800d00b208121b5c9a11622063a1b0c1c113410d663ca84aa86971ccc08241b793121cbc0db4345940626241f84303905a0c0a174c2e9140504de4d98a6a824b049409b83810ab90d0646a88ac864b02fc059872f0bfe0c32187c1eb13be281211cc79b0471052e4ff84d902950b6e34b87310cd90b264108a0284f71d4c08a42698bfe2432129cad7148618cc30b406384a6018a12fca330d2a2a9a124ca010a961dca122c16b004e1e420f7c7670ade226450341e7863e0c844c484ed0cf504ee506816514c90416136810506bd008e4aa8a1c803f23641ea401b82ca008c00f801b082e04ea0f2c38113f90746120848883970dac3a541c3828a17fc0dac961118d06b6505837510d106462f486a2830f25dc1a541859ad222546b54183803a341c346417788b62002029c053181a1c8450240bd8cc619c40af40558f422722029c053078e283a029c18508420b3c5c285810b0622d40bb8279017a307c6148ae100a613d446c879b00aa1cf4381405589ea1ebc2e9831f0a3e070c3e34053986a30cc0e881cb145e28cc05e8a0d059e2e142bc826317360d3c4cb8053059e2e145068263173616043d38a6f055a017c3718923141a265c02f848707f625e40ca8a0680a713d446c8183002a005c16b837f0522015439e87030b522b640408053052a0c642398a0b110a0ba4247840b0dd9060e5068183059e2e141318b9b070206ca0c1c923059e2e141318b9b0b0215fc506899700be06cc02c86e3048625940c184831251060e230867f140e20bc21a8194817b283405e837f05ae005c0088001140a1e6c39a84f5059e2e142bc88d90b52098c5cd805f0b02160c533811d133a248c387870d0e7228dc37a8271141612041b7898903061b7a05ec2cf170a098c5cd8a0500be28340b28583030e0b3c5c282631736281438e805f141a05942c085830afe09144cb81b300b2121c12181270efa066c0c88193017a0924230867f140e20bc21a8904830f1e6c533818713121cd427a857911b216a42c08583048a299c43f811d035a1c3c386873904d2090c2fd822d0cee11c401a8798830f27344ce8923141611dc1b98270830b06144138a06830b235421082cf170a160c3cd88ac82ef1c8450241759406307c29087b081bf1fe457240db890a28641fd80a1031d02662f18a0a811b281c51c8b430ed620ac25f864c80eb066c4d04067949a1412031c4250ead00de00b8011141e0dec17d403386fa1cfa018c45b06ca111a00ec5d70bb218cc68f4003981a00cc5008b9b04c6262c280873b140a2bc45798735003a000c506401d98b6076c6318c9718de31dc5488793191613f441c860b183e043c4a28b87141a059401b801d08be0234443400380662e6c131898b0e762bc45028003181a018c491803080c7307c27e859d084e2e1c61a80db0c52189406f864f140a248c3d78a010e6a30d4031809908a6019c27f88bb00ea05d424f854b086905d62e98767186605d40bb85b704e2071416440db940a1c7459840998aa62812046c8d91401019e50086ab0ca225f2031ca010d56214c328897c806305940018267006628045cd82631316281439d8af10e6a1e1c3b98af3000630340318a01140a1cd43b9854511b21e1c0b288870af610ac0188419082e023449f8a0b0be6076c34e80da80c72e1c4a28baf0b8616fc2e089430a8a23643cd80630f3605945028667131e0d0432b884313b2019a031c063125e22b2033c6e70bda1c642ad40638a8a152c04088d909ea1e6c50287350d56249c49f8359100a12d440485f3053212ec031811313b6019c33b871f030a266c4db803b14c612cc18a84490662118412f4067940a044c59840639416105c23b8099077100ce0198b9d04c6262c606873b00ce208421389bf141a05940318c5b03b6318c64b8c6f18ee2a446458c8310721bec0f381e5030e303400e8aff006e1c9a0c3c45f141a05943cd88bb063e13542db87c31569018e0198b9d04c6262c606873b00ce208421389bf140a2bc40318a0b07561e6c1b8802480eb24bc51c4031941a059449183fb12f21e6c0ed803080cf00cc5ce826313161cec5788063141626245028c1f181a13f421388131466117c1d58a070c96168c1f8403380662e1c167898b0e762bc4502873513fe018c50580030d56076c50680670d56018c0198b87059e262c39d8af103b6325c54881df140a1cd40f789ff0006248c5058af10e8628341ab829105ae14e41a785ff181a140427283fd083e103c20d8c1f09fa109c3c98c33186a204c0e5866d092a01d4029826f0b2e0c92033c989124606d42a589dd022625ec174816505b6061c4978066836b1aac0ed85ff0e6a0e1436b848104e224bc03341878d6a09c424084c6822713d44c48625030e1bca033ca29140d00ce0338a0300660594506403384f6019c13c873b15e20b3c5c28a0300c6282c019827b00ce09e439d8af11406018c5058c971522076c63787a7140a276c46c82cf170a1cc400186ab1176272c53389df13b224bc13884810226316c6318c771916321437d8037036a007419084eb08bd00ce4a581ef05f2000c5028c97152222ec50681db18de1cc43558923078a25943cd844b0902044c01989fa85b7325c54881db18de236462d8c6318ee322c01b801d08be1e6c0d341138226) (ReplayFast.packedGroup 6 0x1f5418f87d3093e05cc02689dd0ba1013612788b30f7a06944bc896507f60104043827f050e0a140ea82b50566009c016802901da166c0748083009a1a3c0e941a5893a06920e9c0a103a512a6501861b0f2a127e40284ae82ef05dc507449b845a1b8c1e7448d891a283a131cc1f14060b44457826281ff03fc322447b8a422afc23d449191be1ab223dc521192e0bd422f447184561eaa22fcc5b0251072e1a9851a8027144c6ac8d5c801f2834009800f02d2072a0f1c40703c5111e1a988d2838f0b445018abf04c604040e34425941a107c1fe43199a161092057c71d0b1d02ae05580a50ce202ba15bc31314ee0c62150ca0104b2281415b82a0887f23ac48d42e39a1a0b8a21dc831105a10fa20ec3f11572040456c417382e62534501425d84ba281220acc9715c90ea66ed896b1bb90cbe6ac89bc8653260c14a843a82eb05540ba8c0c85a3307c23842c595d6117c14ac6331a3509d621a8759045d098e55f886b059d083e416892f079104ee37486e70f3604ec4bc88bb04ea1f0c3e484d50ac5082e50781db078d081e50080f904150466503826508f500f631f8231007a166a088c119022212520aac26315c228fc4d381a8828718540e38ab882532c1c3d584210456125a090c82115c104764108ab8823712444e340c98c7e0ca419789948147248c03bca0500ee24f449a88eb11d20de40648671047a28345078a370026005c4f180a28193050c4748a0f127a24e4503811d0f36046a03bc077140d028e0518a030de6055203bc0c90f4e248c03b40c9904e230203bc8e9141e11dc1bc8077125e09c203bc8e9141e11dc3b588b300ee050c506893b127a24e449a8379023619c411e8207024207fc064814306f223a45078477127224f408d8671047a28c2064c3c905f600dc16c81690192083c00f8295141a05a4203812907520fea14ac4bf0aaa1c8c16240c986f225e406483fa840f1dac31c81ff94622d0a08dc76b11660de408d8111115a11ec31c820703fe26bc5a188f903b61f240828a0480ef050c50688e9141e23b41bc8923140e0a543b582d1140e283414a876b11660ab43d3892300ee050c04088e9141e23b41bc80a3082a281c41388c0882b076423b834f052e1b8c1888227125e1f243eb86cc85a319c413281110c721b745a142959246283420a837907f90976390841c83b311dc14b8ace80ef280403b86710a96050a03bc92314022364500825d141a24d4476893b052a0de400b80130f4201dc06586e3044e06545034077926a23b449d829506f223a400b8a0f127a281450681d907fa004c03b82330dba15dc503429581461e8c254425d91d20de411e8a36829314d40a488b3026d083e18f8a09063e09743c441d9882e105450188d91369060e572818282ff031c0ca41439246083c1bc83fd0286280450388d902fe24bc4af417f91d2283c23b837904e1050e5028923028505c603f83770529050e1078379028623a40b88a0f08ee00c20a1c3fd06f223a40b88a0d079224bc5078477088e118433f8a25029e281c3b585c5114223641a982d9006e1e6c107893d12722b2437183fb12f21d3c3e482d1122e1f540bf817d0db2163403f8143045207620e8c37703a20bec18280ec82ab13cc3978454829b05340aa8560856f012415b44998d9e1d8a1d2c76b11661f221d0c76b129d05c61d089390d5624f41d286d70e661b6c50188e906f2281c4918a0d141e11dc518817114ca1bbc4bc876b1166276413687c8874b23a40ed8a0e87431aac4748a0f127a24e40ed8494841f248c5068415082e280c1d288e9141e24ec49a837909320e842238a0708c21dac418803705b21e6c459820f0f7a032442187c9115a1f540188889093a1cbc50240c991d20e941bc844708c2283c1d08a07106219fc459876b141a10544e988fb12ee010413f8285056a0acc11e8027005a19c429689ff003e11ac22b824114021dbc0644499941a105c50188e9141e24f449c86ab140a076c24a423991a208e224bcc6f1571125639786d68927136445d87c2891f244448a8394891b01641e34317905a283c22d831689070eac012421b84362b8451f89a7164911c61c28c29147e05d46068b2485a70b4c50342c9859e2afc606852105910b4e3b589b305a628e206fc5bd01bd0ebe20784110b8e0df41d740bd815602f20b6c38502d9117e6998a40889734cc589443b9a66177a217cd31162500764bf801c885325fc69044278d1a0072212c68d1a41108e64689d68843323454842c7858e319a20dc2c718d1002e163800a84ef09dc633441184ee31a2207c277001510064a2850287e3251428242cf928a3192131c2cf0a01087e16784fa8437098c28041b78c3606da10bc21b042e087c1af879b0f29072e0e58a0c87af1a9c35283f0871f1a7c1c740b990ce02e2057c0af080104de09b8a06824b05bc092402391da008a134c269141507960b481e484b7096c50640318062283a1eac53313fd0f1e4f48a0e841f02cc107401b8036280a0ebc1d70ac90dc63ce8370878b28045ce885f092d0ee63cf88330b11037e2e380de875f2b944ea40df81be27521c2c26309f50e0e34d88b704ca1e8c533437d98de1454392437b94022e7442f816c86eb36e4488436f940618945018735149d0d1e2d8834686ab133c4a44257826a2222004c25706aa))) (q (ReplayFast.packedGroup 6 0x28340b28a65015e02a43e4819f8faa1d1a025ca0d080e36e46bd8d590a0e1e6c5008deb13fe012c459876b01521d3c43887c9011e20343ea8665150a1d1c1238529033d071e2868c970c2907062a185270d41053607d848482631ba430c410f92ba385c30340e38a5e1b2a070c9b3167a166c29a81c1158e08ea04ec48707020274030855881af28bc087407b941a281c03d80e301ae1dac459879b0f8d01ee50389ff00f6012c07083690606146c514844681c32e1c10f840f140e04c4505864b13fe01ec0e985a303a23084614882115c210442e38deb0a0e11746e5804b1b7209f460681a9157e0c1c6bd81c70c961dac4d98a2909e2099432689eb13b2276c2f482b712e2198c29a814d0ac2038436541c794022e741f588d3078a217c68b8353038e325c28d829f11e620b42ed8e17061d074e1f48a0682bf05943b589b3044e1c8c0b288b30ed60c0c3cd8227022901ee503807b01c6035c459876b0f361f1a03dc1311416281c32585a31bd62e1c10f81d1184230a46a389ff045201ec68b89dd1c2e141c2078c6f0a2a173422e8dcb10422b84208837d1af6074c32589dd14520b6c27882631062198c117867102be27b20e9ca01173a1e1442f81d3082a325c14f86850bb611e41e6827506d2174213acdb904fa1fa4606828e84c7192c16d84f10d36198c1178671032101ee3cd8a0b11661dac0b287f50fba1fb42d187c70f92031c113867106fe0e0403d809884530fa4503407b8d2e1dac4d9814905b60534500866b06ae238403d82a082cf05943cd822703290576473827e8263283450388b30ed605943cd80af041e146c3ea87c881a7209c1a040c58e2a1ca43728590815f25e453240a9818e22cc48240a18c9219d2047c74f0f820b0427082ba809b00ec5038a0d02ca29944bc804d0ed626cc19688890bd20092026c407141900ee4ef803b13ba283a01dca0b0152013416d84f1140e230c0508383015e1e6c054804d09e2281c1c188c3152610ac50582db011e1a5c5068165014214dc38e8369053a101c284867b007603142f084b7167902be33182b6809b02a434b8a071186028429b8a0b011e1c744d9864b009a030c3748b3d0cd617a42a08b0b05b9013650380af1366282c13e869711860284047871d05ba034c32f804d053502be04780a90d2e283450388c30142282c0ae80c10186098c37482290cd604c420380af09ba27c20aeca07011e1a5c506816506d2230c0508a0b0e3a101c284815d011e1a5c3cd8a070e3a0b74069861f0c6e1d1c3ea849282bb0b74069865f05820b9c316816711da05740cb835c82b3099413a40a993be02a44ee8a0e8153283450388c3014214dc505871d13ba02a42788a930e8e1a7c10582b70ed626cc2f482b081531a5c50082c5141a281c461879b0096234c1a988ad105e20ac38e808f0a6e2774128820b141607444d9876b04fa27644ed80a101520b743a3867102b20a1c0a686ca858b281c46189dd141a0284505820b162a276c38e89d91146009415bc8ed03210ac6365814d0cc50a7612d82b08537197c14388ed02cd0a3e4858d0c850f034c160866305ce247c31685e902cd098e34b826284ff25b41174273828e08ea131c6e90ff60f52127cb0708e108a63b1823b0cd614c4098888e8443094c6a641f9985204820eac78f0675074e4108abe83a313cc53c41c78a2a0e2a047c697011d069656b844a81b3342c06c4171957e2c1a079c47706ca112206cc429058902be46180ae815b1834248408f8f361cc450388b70a6e023c4538748811f277450789d913b6277c50388b704b2012c04789df141a059420383631416281c45b80a1015a22dc29b871d09a204244d9848f167902b638887470d31023e05488ad13662774507871113b2277c29b871d04ca17a4365808f02e102a63b589b3140228340b288b70a6e1c742688b15065a036453280f3141602b4054827d031604d436583230f8d05c634c8a0a81ff28341b4884681d324bc45640d9916e1c7407f82728143036406b80ae812f17b448f408f8e6604ea026c2c105ee18ba017c08f012e0ada013ca0f03b60fa42e8830312521184512867f029e01b43b58db91a8e28a4500807f08fa2e7428d83531166141c3d38e171af608ac5068deb0142280c60f804d141e076c1f485d1060624a42308a250cfe053c22b86f505ae0b64514851b1166280c4c480270a46090c017861b140e1dac3cd89770f2a09ac3ea84b8805f28343b5851b0f4e1b8c0748979044e0fec159802f008103a644487c9039e05f43ea858c809b282c6e6828f02e20abc01680291a0e345c07482590952013464b8c0d034a1f1c59289ff170a21342b881c710ea2ec42dd417186a628045078a0b141a1bd416c81708143283c37a82d705b2280403f847d03b624a4114866904a2148c02d808383f20882017c2b5050a09fa013ca03141a1dac500807f06a622cc3d381db06060abc017802d005203b401380e90106096412a84a9009a1f244bc83fb0b360104050827f15d20a1c15b829d011e0e9c14d41a59bd6283c5008c970dea0b5c6a3805f10be01fc23e8b9d06a61dac28387a71c2e36e41158a0b1b9a0a3c0e8817106ee069450683730fae14e44e987c8834b14dc114802d0052345c5c38c1f04c603c451e85ba809b23641a9830311662d0c3de88050fae) (q (ReplayFast.packedGroup 6 0x11dc20b88b30ed6271c252813f07620eec03b89570a79012e4918a0d005605940fb403f907e0ea4227403b86a20e22015ca07116600ac3cd803b11b203a403a8a0b141e012c23e89230ed626cc138837912b200fc190831f0a6a236439885450b52054c09b402b924601d43b589b3141628340b2841f00561e9c3cf87a113e61932015ca0d083e012c459892300ea1dac4d9803b1416059400c89db13b201341bc8405005601d45058a0d1246012c507804d070214e415e82b913dd00ae4f9802b06861f9444486e90a8a254409a85b507fe14741b080c4809b107c50783fd03c2057a025c92300ea1dac4d9803b141628340b28a0f05b61cc434d80e100761a6c49180750ed626cc5058a0d02ca107c02587a70f3e1e844f98b468097283420f803b0d361cc434b8a0b05b622cc49180750ed626cc0b28a0f003200ac15789db13b2023422983790702121c4ac82f9057a236418f82b90f8e0274026804a813b1c4c1888437016e0de40c8809d059902de3a380cb09c602da070c8d90f36276c4ec808d01c214241bc8959063e0c84026804a81c3276c3cd88d90e621a5c3b589b3073a069c4ac82630c1102de16e86430ca9023634b88b30ed626cc4bc8905074a1c8c3a78855047619c440e881b01960b7438a8a1b136e0db2015c76b136627cc015872301ed01d65038a0d02ca101c50783690076282c03a8a0d02ca283c491825a80eb28a449789230a1205dc34b83e7090209c201fc04d009500ee50389230a2a35ec60688b5081e2e7410d84110032280442f8dcb1416385c64b8d591a0e22cc03a8d170a0e00fc6dc845d0c9637ac4ed89d9011a308439785ff131202dc50583ab1312192c3cd803b032e1dfc1b883d1038e09944b640b7970e012c1678d470b460a4c047c6f301ae19da046ca0b08ba36e468b8c0d116a103c10d84110b8e341c1c985070bb614546e588211c2e283c6ac8b25157e0c1c08f8ae508fa094403f8557061e023c4798b871a8e065c149813910e500fe03a8923141a0594507801906d2101c6f583fb007e30840d18133031d00fe4918a0d02ca101c68b8c97181a22d42078b9d043610442e38d070726141c2ed8d7b0032280442f88211c2e35645928abf060e2b942ab8983007e04cc0c780b71496067201fcb8711e602346858275130e00fa046c90b041631ba03ac923181a2e7410d8a011042283c00c8c97141a0fac070808d0d0a2afc5928075184102366f58db9192e303445a840f173a086c20885c71a0e0e4c00c83eb06fa2b942138c6f140228344cb841f141e248c6bd8a0b02ca208470b8d0b08520ca413a85a7161225741338987011a308403ac997083e059402f848707a6059c528812700e9023642f8a0f12162e1c02f848707a6089c0ee808c81c328344918165053902164d98a170cc619ca01fc2670e0e2d0200cc019010a281a00cc69701c227744ef8a0b141e28344ff837308ee0a3c64b80e101ce36e44ee89df13fe27644ed801906e21774312802480330a1c6e68a0b10422e146068155184206a455f8a0d003627fc45d8a0f02ca02bc3cd810b1af6141c10f840f0822171c68383931bd6385c20b85150276091c00c81af007e06f412c82510362047c0a28a07147a052437042479a0e345c70b8d5914ba091c6a38292851f28044d28270850f282c5078a0d06e622041d88a3681cf28340b280e11416277c0fb40e181c2277450740e181c2021450340e1941a05944ff871d1176281c478853701ce0a1c1b484071246142450689ff0e3a281c47888bb0a6e039c143840702ca0d8c4ff871d140e23c445d853701ce0384143c9ff140e14dc45d8287026e054c33140e1941a101c4ff8a070e3a14dc51d88bb01ce2c540b28a070e3a00942f488ed109e0382143c9ff140e28e429b82b710c909fe4978a3884cf356431d82671ac109d66ac86031ac2351c06c4267885e0a5422540d78942061406b41eb9762173c5d741d19a2e342c68d84270aae0f346dc8d590a0e18f2056cdb9048e02b20e3c31f142208ea091cbb1175e2bfc2e785a081af1a0c34440ad8b4202b203dcd1708f201ea064c3150aa102c663b82cf01ae2afa054c31b0656032204ccc850dee320a03dc50715d5012e02589dd141d012e03d81db0095023e6dc827d0006048a015c3db13e60f741bc802a8097281c0258a9309e213ac50681650d36023c0258a0d13ba22cc1b9879b152611dc0748270811f282c4ee82db0c9619c41178681017a023c459826301d20da4203838702ad023e3ef87e30131012e03d81db00f627fc0258a0d02ca28044cb8a0d04ce0dfc02c404b8096281c3cd88b30ed602a43b58a0d02ca29941b981d108ee1e5420380b10faa023c28d40a994161a043ca83a10faa146a047c83104e1012e50383e9140e35ec68b807b173a2e1c4ff821f06f60484208837d0e8a000c23c840f0b8e0a7c00e850713061e6c6ac8a0d02ca2084606851518de280442f8deb1166012c22e89dd1c2e023c6e58d0703d6342c6dc8d1b06d2101c56b83fb0896033c6b083910c0a18ec0c7895d03460bcc6108613038e02a2114c7070c4502a61e58707065d023e3b589b3141a059453280af03a2101c2f4888880971dac459879b141a059403d80031a2e282c6e68a65015e341c0548d0b011e346c32f804a83a70cbc1e541d18ed6) (ReplayFast.packedGroup 6 0x342c0d882671a9a376c6ee882312ba3574177887303e90a6e5058a031312281c32583d713fe230c3cd877f13b20b045068d59183e2e1405a8c0d0352087c62d827702ea1fe40a98d070baa345c28385db141e318c6bd89db014e0e944b882eb18de31dc05c855713060b342838b85043e316c13b81750ff2054c68385d51a2e176c50189ff140e02d460f8c0d0352318c1758c6f18ee02e42ab89830f36282c1608a0d014e0e946bd864b118611746e58deb06e2189437982650a5a325c14d81b11b72243a166c2cd06f20da44278db90c3a0b9a166c8c30efe282c22e8a031312372c6f58a0d0e5e1dac50782cd14be22f416b82d91a8e1b8c02685b7021e04cc6dc42eb93fe281c1608a0d0f36282c0538a031312249c6bd845d1b9637ac60f8b85016a30340d4821f18b609dc0ba87f902a6341c2ea8d170a0e176c63182c51b72351c1e68c9715ca0ac40d842e78a0e2e1410f8c5b04ee05d43fc81531a0e175468b85db140627fc50380b5183e30340d48c6318de31dc05c85571306276450585ff08ba372c1608deb0e5e356417482ab173a035c06085e50596012c685826705ca18340a482610276137c6f187a507da1c1c64b84cc832f06746df8149032e378c0e8424d98b62e140ba8c6318de31dc60f8a03049a27fa16dcc5b170a05d46318c77043e09dc3fc89ff0716108c0f58066859b280c3978a0b0e0213cc4c480dd0bfe2ce416687750ef624dc03982738fde09ca166ca030e5e282c38084f313120b3459c42cf84ca11b2166c2710ef612040398882858b283c0ed89df078d0b064ee8a048247356460f8a031a9a3574091888d0577035c61a42b786de0d12158cb9d140204a41278bb1175e040447e8ad884fb012c6a6424d84c622bc3d581eb83d61c2a091cb9d14022e144ff8225111a188c383812306a902fe12680bf04f90a864118875063e1dfc26a89f70f7d02d63b58977016903065c289ff05422ae205cc38b06660ac204ecc5b170a05d46318c7713fe02e406080c30df6027205ccc5b02ea318c63b8c1f0352280c56c841d01710276261809c817302e438582ca85630e2c21186fb15b22ae2151cdb902ed0a863d783f1083a030c261428f9b82065a127c263051e093c43580e6853b0644308845d1b990a6e62d8b8502ea318c6378c77183e280c4ff82630f5606a40a8897718190a5e26183f0852b240c46b42938732251a147c47104c50a1e57f823484fb316c30a870b06a9098e6378c770f56203c0944175843e05d20dfcd47009906ee22c878c8373233c1a340a9837a06e40df81bb015107d63d28601111a169c6df86111ba237940fa425991b2151a123c2a7047508766dc881683cb051c0f241d58f4a11740ea41b188f2342c13a8d1b0b4e2b5c30682670361085e283898283ab18340ea41ff940e0fa400c41fd9bc605240e8c9df1bd607420fbc8210f6107d60a481d083cb04ec13040cb9042032a087c5e50f1a169c08741d58292378c0e8c1d104c106c60a4895d036209820e8c4df027506c6477813a82ef36fc0bb41af9a2e141c2ed41a78c6a37820cec2eb0c1d065e1758dd483232374307417791ba37520b6cd631ae9059e6b0860282bf35846ba415b8b7a17320a9c40f0b8d002e00585c68293385c28541479c2e169209dce170785036e4ee8a0e8193036c50640bd91920322052c0a5017904de4cf81fe824b278c506412194e6281208fc16503ed03ce0798a0e8217087410b40f783ba0492073c0e10801038e0ee81e481c3055416740cb82da2b82062c3cd0c01012e683804a812f202c04b40b78d2e0752056c86d10de1252004c475001102864b887c8812f198c04b831e813b0fc4165409592f20fea013c027140d02361c8818e810b1dd440282a28033277400c404d9a0e345c28381fc803300645034027906228a200cc027141a013400c879b141e22cc1b984770e36021400c8a0d009a248c50783730745021613e85ef136610b44bb876b012a07d426b872d167a14d43cb4019924614546378a0d004e385c00c8c971a0e02346bd8a071a8e0bd4459892f00d6308428d800b158223642e68b9d07260e14614812108220df45728085141e0234506804d05b20b5c119892303ed021613e89b312ee1dac3a78dcd0e82045443a80851bd61a140e8408d92462834507804d06e611dc13840858d26065c55f8077970e1e1203ac785023901365038a0d02ca009c505827d080e248c5078369098222cc4ed89d90d2e1c6c2f7897713661a04325874f08620e94117849901c5012e68586fe8057277c5324027940e248c5068a0f00560dcc0b2804b004e0fca025ca0700962364507802b141a059449181fb06e611dc45980e904e1012e503804b0a0e325c6838c0d116a103c63785150b9a0e4c68b85db173a086c208837d15ca155c4c18d59009a00ac5078a0d02ca248c0fd80af140222cc3a780190ed61f2440680570b4217946dc8e1713b201d46e68deb1af6351c2d38b2d015901d63b5869700ee021429e892d126225441a58146809b00ac5068165124607da025ca07141a00ac491804b009a28043988a0f02ca02bc1b9879b0d2e11dc459816713661dac3a7869b00ea21a41b381450e5a04c408a8649039e028448b813702b61afc06582dc80eb0b6c03b8084809b283c0b280af140e0d3c024829706e6)))) (q (q (ReplayFast.packedGroup 6 0x87c62d829b1a0e325c1c982a91bd628345058a0504ee00f41e38a071a8e0744606815518c61fe45728427079a013c41080a108be06a461080d3140a282c50682a9000a00f450381d1181a2e1462d815518c6325c6f58009078e351c0278821043e09dc3fc8ae50536341c1c98427079a028422f81a9184227fc35c80270f36029c27a898905160a6440140d38f3623640538989124902863b58db91ab2282c22e8dcb13fe22ec6bd8d0701b2043c6b5801f0f36029c325882f10761dfc4f2822f00461162027ca0b13fe280c02a836f11b21d1a01ec3e9140d0026503876b1a8e2e74500800504562e1410f8c5b0536341c64b8393055237ac5068a0b08ba372c4ff88bb1af6281413b81971ab20f1c23e807f1b72074460681550ff22b9421383cd00121eac06980e704a204e45d8810115fe2974118810f009a0d3c024828d009e0c4c49783310f36029c2ba87c6801328145058a0703a228341548197078e36e40028a0100fe11f46a38b9d192e37ac6bd8c5b170a02841288139140209440b2807f1ab2087c14d8d070726282c22e8dcb04ee30340aa87f915ca109c06c83cd0362043c1a78009009235a46b5881f14a6217452e80eb066a040c01e40a19a0e342c6ac89ff13b21dac5c2821f18b60a6c64b8393141611746e588bb1af609dc5018c1f02ea052c3fc8c0d15ca109c06c8429079a059c08785a71ad235ac40f84a10172227c56c895d04ce2c5c4ed879b014e0d54050828083a31dac4ff88bb0469065e1f48a0681a7325c62d8b851406307c0ba814b18c630340d482b0800b2e1410f8c5b0536341c64b8393055237ac5068a0b1b9627fc45d8d7b140a09dc637800503a220840b281ed184207dc63187f918ee2b942138a071a8e1dac06983cd1ab20f1c6dc8209103e065c52987ab0c7e06c4035879b014e1f2428787fc837325c40dc4209970a087c62d829b1a0e0e4c2138a0b08ba372c6bd89ff079a043c06c81290f5606a4606897702a1034e45d80d310520cf421e820883db2814002873118de2e1410f8c5b0536341c64b8393055237ac5068a0b13fe22ec13b85ff0296015460681ed02aa318c3fc83c718ee2b946dc8427140e351c1e6826301b21eac4c4879b09ea029c401877f0945098e4ec8d59141611746e588bb1af6043c4ed801f131213d432580d7105e1bcc33b41d198de2e1410f8c5b0536341c64b8393141611746e58d7b04ee27fc5018c1f02ea17fc0a580550ff230340e88ae50352342c2138429065207b46ac8275078e36e42d380b912ba099c5038d47162e03640a1810e849b192c1a241ed87720b0a002cc6f192e0aa46f58a0d141627fc45d8a0505460f1c6dc8a071a8e1dac0f68235000907b65ce8a0118de2e1410f8c5b0536341c64b83931af6280c16d824d0296109c68580d9099a0f344c381ec846b1c843408263133100165c2821f18b60a6c6838393046a2b9421383cd02ca1dac6ac8a0b08ba372c4ff88bb1af6303400280d9021e1e6c053881f14a61f24287863f0ff9052e39789ff1176097430d843d1116052a151c3e9140d07b66a682a282971cbc4ff88bb09b225dc12e872102960aac21e807303da1acc11d42ab8cf2157a154c9dd140900f6242803c8547342c2148deb141a0a8c289827504ce0f1c4ae82f31b7202e2151cdeb141a180458c895d05e602e41e38db883eb277c0fa41b9990a238c30e826d03710a8608080e6846b2e745008b85043e316c13b89ff0ff21c9411a80cb01322a5a14bc22f00e617e419d42899aba141c557428799063214288861d0dfa0a2211ac21f18b609dc3fc8725050e032a0f5cc5b173a086c6318c6f18ee2e1410f82770ff228044ff838b084607ac1f8400598b62e7410d8c6318ee28045c282970f561084002823515fe0fc214bc21b18c62e144ff8c770f56108404c8296853709dc0a94263881227fa0fec61505c507d61df8a0e83ab280c22c80d70551065e0cb8a068287316c40f8a53032e050a0e8cc5b02ea318c60f8a03181a06a413140bf98b62e140d48ab9017e27fa0cbc0990c1621ca091c09d140902e65058dcb03a902764ef8a0707d2307c5c289ff140e02d460681a9043e316c13b81750ff2054c68385d51a2e141c2ed88c30582283c6318a031ab228346f5829b08ee0dcc1388d7b13b620c4013879b13b2351c5008b9d0efe0f3404e8b85043e316c13b81750ff2054c68385d51a2e141c2ed82c1141e27fc5038a0d05360dcc23b82711a8e0f3405a82d705b21b8c01389d91062276c6bd8deb183e30340d4876b1186318c50181db058a2d0c6dc87bd192e0a8457282b10aae012c685827504ce048c2d3895d032d02766378c770172155c0268167013a012c685826712ba0bcc0fa8c97024607f43cd89ff11861174053864b033a0e9437981490a5a074448782a31bc507f66e681b1117e36e4308829303f907d64ff8a0d016a283c1b9847704e20b5c16c86e30f36230c41888ad1a8e35ec6f58a030e5e07d446589ff13b21e6c4ed8a030e5e02d43b588c31312028c2ff80a70c960aac1d2850f07ae25e44b8859b14be1a2c2db83c1163604d4099891e83eb03045068a0f0266279c07f8407091a297c3f040c19b9a36e40d8409d9406316c6068c1f170a06a4060817518c631dc1658333013906c60268d071a2e155c6ac85070096) (q (ReplayFast.packedGroup 6 0xda42038a0704ca072c4e880ff07f60104514876d010e00bc5118283050a0ad4159809f006a00a407680f1142a03ec07e830500d20954097824b031e03240378071089a0732005ca0503fe280c04d8a070016192c37985a2801728141408a0703fe280c04d86250c4e09944d9876b116627646dc8d170c36303442f8c1f192e37340128a230f7a2e1c0f5800b013a27444ed80211af628a45ce80e115ca0a7c68380ea804328f419b8020813b2774502409b940e026c50281ff14060eac140826113a2168c21a89b30ed622cc03f847d14062624325822f047a045c2798179013a1d04431892f017902760e38663063e08ec1a78775010a07bc18588c5057e0ae416c848707f9026e5028a0b13ba07d41308a0713a2282c459809b0d56083c13f874881370a041308a0713a2026c16e8a0503fe307c38e8b87001607ac1308a0312e6303438a8db913b627644ee89d105021e6c6e688b310be325c68b809d01d2009c6bd803f173a0384572829f1a0e03aa04eca0513ba274450583730de9026e50581d9013a1e2a00cc0131aba25743d286110292079409d81630032026a140c3e9140d09fe35786c505b9098650281ff0e5e280a03cc07f00f1062652b8188835b059c0d6826084c70364412878d155e25746ae888d04c5099e1728d5d0c1a0bc4133426385e622fc0ce826284eb1834133c7a504c705240b18261827607964e8826081d707946ac8d4701c22b94213855701d604a42d3860d0292098409d81630f4a257412f878d057623ca12fc8250121096e50184590d12164a123c0b5170d08d62da824682bf22cc00f40e78f560a843d581d3046a039a048cd591a8e0a240af40518122014212cc13b02c6026c22e8dcd102d094e26b87ca814f1fcc053424f964a074a126c9890aa508d65238ad881a72e741688c1f14061e14069886b151902c605887af151908c62a6833c82db281c3b588b30876089c0b640cf940223641f1408d92f217cc1b48909012a156c067868701190886506825b0442089c1bc837312b2282a110c7230e5a0d9a10fca03075609320b6c1cf1445004e58c801302d902c65cd821b0162280206acd4701aa281a10ec163013600f440b42178f56097c0e94209876e002411d41fb80e60b3c11741518c9605420fcc6630cfa284a0fbc95d03db1e940b140d58f1a057c0a180d48017002c0f5c197083507960c0841a83a705c4238849708410746637875c83730b8c11041b18d22226c2e941af8a32115208ec507023906b66ef817c8183316c0604019947a006440b4197843e07dc0ba418185a20e140fc41479bca051a04dcde5013505f66f284c482cf378c0a341639bc6026a0a5cdc11ba105266f581488273260c0b34129879a059a091c9830bc903860708306823f094c225411d95ae353a060c0c1049d043e1ac80048207030409440cb84b2280204ec09d1415019e08e80668183012c16440bf853e06ba05cc0df035d029e3f8845480bb281c4d9882b0da1012e06581748033207c4464005800a0fa45034005940e00144ff8a050032280c58a85dd0c4a0092015c2af0a7201740d64005941a281c3b58b85043e316c14d8d07000a052c5078c97072628140ed810304ee1aac4ff879b016a303400181551a161fe43a28429084e085c13a8d7b0182282c32580a71bd60e9432380b90f36281c002814b141e28140608a0b014e0e944bc89ff11761dac2878deb08ba372c6bd8103170a087c62d8277016a30340aa87f90e8a000c683829b192e0e4c2138d0b0852085c13a882102ca166c08f804b04ce2574179860d021e04e40e98de30e0e1e940158db918420da449181a307f502e65018123017e248c2668b1704ce257417980b91b720dd447d890901560a943a3411f8dba107c1fb843907f10306002814b141e058c49189ff000a052c5078a07140a05f40b28d7b170a087c62d829b1a0e325c1c98277016a30340aa87f90e8a109c0018d0b0852085c3cd8103015e0e946a380a71bd6047c06041638246248c0b1417d8dba248c3c540bf8b5e0ada015c9ff140e02d4606879b11761dfc002814b141e28144ec8c9703b631bc62d8b85035216cc55c80bf0c2a2e744ed802a821f22fc308810f02710546501872f1402092415b414b93ba281209cc4df13be0792094c82108bd043e6f18de505260872083c1631419040e1f48a06800b001450289dd141d040603f847f0b5503ae2838aea81a7038463b409d88fe0abc29c814103590016002809d13fe0b4a04eca05141a27744ff80051246006404e8a03141627fc5038b15090502862ff89890ced02761e4827e809f152437488f6800b248c002403d852636e201dc61d1036238a016c17d11e900ae0dc81508013282c4aa89ba800b28140028009141a277401383c88013281c3b58d47141a001450289ff1176277423583731bd62e745008d7b1a0e2e1410f8c5b05360f2423b8037041e2d0c1e3892905b21ef451284691b72115c37183e90012028c6e6803d104200ac019841707de1e6c20181f305f200ec4af82ff0a0e345c0168c97020e0d4c6068a270726038417081eb0bb604a41e681b0807b00145028a07141a0dcc4ee803707920b6437181230f1615dc11387a70fae0e92004c76b00121dac50683730f16089c3d387531091002604e81fb015e0602002c009170a) (ReplayFast.packedGroup 6 0xa62ae82570769005e1a485ca802b00ac62d8b9b03021d74410809c80231aac0904001800a00041f48a068003281c0728a0f0022005424389d1002e0be451b8a0507fa0004014817314b21dac501841913a21bd43978a0b0bfe1154459827109022ce4016806f12a60b7c0e281e9145a23e451288a504ca031c3e3406f8832280c3978a0b0bfe03741eb8272805b282c501872f01ba17fc22a808b01a209ca014c8b301ca283c0058011002a121c4e8801705f209c423984810dea28dc6e58a0b1ab2316c50283fd0832276c4ec8c97000203fc4b283f50ed600a44d48b37088201bc0f98a0310ee2ce2014c9d1002e283c0058011002a121c51b8a0b08ba1dac201840b1b72351c45982f904e211cc37a8c6f1b963564683824118b610644ed89d90002222409a802d03e61e6c0878d17017a2014143850710120dac606815b1022068c45a839304f209dc2ed87f90eba0e6c57287ab009a209412f802881a306840bf80728117282c2ff88b312a607141d981e9145a0e940688119022210d2037c45d0ed6100c2058d47116631bc6838c97140a283c68b85070f360e943a78805050e0414404815b0bfe17dc2fe88110726308411d85db058e07ec1cd872501162b940018d7b04c500b63b588b313a209c424086f51416280c2ff872f167200b4501872f0bfe1dac4448135116622ac4178905074a02f4379806f038a09bc2c580c70dd61a3a016c7bd08d229c408886f301ba162c016823a81cb277450240e1890a063a04dc4210f56026c1f840d3954e15aa067c7d70749032601c819481871144237862b088902f64bb8889071a17ac13540b78a0e2baa038c071140d02c653d822e815b281c4598070813b2e6c5008c5b03a61eac457809b8132136a04bc0990df61e5a046c9771016094a040c225130101e6524879480e31dac13d4047808e015a037c039048206244d040699122224c2e9405d880e1dda027cd0701b1010660680e6801b116c006402f9ab222341128143045100ae0ff8a0480532abc13340259b72208c13a40219b72345c03d878d12ba20945578d5d111a05dc14e814904b20792005ca0d13a228140ff8a0300160bd4010840706d2281c4d9876b0b4622cc397879b043e282c120845b0266179c3a4874104fe1b2435d862903162644438808d063d00864e8800b140a07fc50180250386281c4d9876b0b4622cc3978697004228040988029075610d4015822f04ca19bc3a486c90d7610fc49584c680572814501872f0d2e189c08b8a3505ba198c36086b5123e24cc2634029801628140ff8a03004a070c397869700422804098802914160dcc3c582af005d00860148025140e22cc0108a0503fe280c005872f0d2e265c01583ab00be121c020862705ba09fc35a8749098e24bc07240418b460104503402b940e26cc3b588b314160dcc23b81d90f161e9c156802b0dc6083c11082270e92212451140418ce20994117881500021b8c113402f940e26cc3b584770f16041c51b87a702d208840b6402993ba2812012ca0503fe280c00582f5181a307c2d18025170e06a40ba8a070a2a31bc64b821f14160dcc23b80290f5602c442f80d3004e27744918270805327446a385071a2e28140ff8a0300160bd460688b5192e168c0128b8702ea0ebc2ed80211ab2307c0f5837d15ca01ec0948a07043e282c23b83731b9a36e44d9802913ba2812014c2711af624bc2d3874104fa0062012ca050bba01743794021941a00840058a0503fe280c34b80290c4e18944738a071166239421a8025115900a60058a050d2e07fc501872f00420b7450186b503860cea012c1c310f221ec24a4021940a07fc501800b140a149439780250c4e189401088e7038226c411c89d913b622c44c2865b016d0096468879b140a1494397869705ba1c5438f89db004a2a544c28041004a261454a88d10f36149434b8029022e0cfc02789b910da0e7a014c83711a21e6c34b802911ce201c2fc802e808326c4458878f143626e402788f7067e153c3598028805f02b41cb40298a4a1cbc34b878f14360a5c4dc8779009e0862012c8d10f36149434b82390166030c027838f13720d7c3dd839709e61de40ae402191a21e6c39786970de61de41cb84b50676196c32c835a80172834502869713a2002c259820a8017274450281ff001628040108a07005e0104034847d00de0de40138a051406168c4ed8029114e20ac01240298ed626cc4ac8405140a28041d585a3086a276c4ec88b30e6a288c31c87bd0d9a0d4c0388627022e0b74331802880e328040ac822f0cde08ec14c878109d20c4444e8081054e14ea037ca030756168c21a89b30ed622cc37a892f05b20b5c51187bd0dc6089c11081ce80d3274450581b502820dcc3c582af03c20bea020ca07140a07fc501800b1402008446a882712460c243c58a0b075608c2017c9dd140900a636186bf123d009650283ab13b2280439a86f3045e0b7427786c10d8e08dc48f4021940a2774491820b140a07fc501800b14021cd406784f511b21e6c50389b300420de41b98a0b012e0c82010ca050016280401389dd12461bd2005c00b050228140ff8a030136265c3128627140e22cc13285a30e921bcc03680210ef619ba010c34f141606d40a08078801728140ff8a030136186c31286270c520a0403f847d0016))) (q (q (ReplayFast.packedGroup 6 0x11ec12e89be805f002c62d8019116a09dc64b80111416281401880b91a8e1fe43a2807b0106192c017882f0de61cbc4ed89d91312345c506845d1b9600146ac8d7b1a0e02140b685071b7204cc40f8a53117202ea01bc0111416192c5028019006200bc41786f31156229c6a3800b18b622d413b87f90e8a076c637875d192e02e42ff872f13b627644c48d1708ba372c6ac8d7b09ea249c43f86770eea043406b861d07361eac6838507026500c6502872f043605545ce8b8700a617c4089897a805f0044505802f010a000a017c00b18b6006445a82770ff21d1464b80b91a8e00bc0188a29173900c60058c5b070a09dc64b80b90ff21d1403d80830022282c00282411a2e283422e8dcb1ab235ec5928c1f0062341c0428507026612c440f8a5302ca2062018c07b1b9635ec6dc816c805f351c03d80831a8e01ec6a380111416002c0ed8c6f192e345c22e8dcb1ab235ec28380d512ba0bcc306812f02c622fc00581db18de325c68b8d7b1a0e1d6c01740198022282c0428c0c802327440028d590016316c6bd847701ee28045ce805f070a09dc0088c0d04361fe401b8d17192e283457280b906e6039c49782d7140e351c3718d0700de013428381cb0062076c0ee800318de238424d8019104a097c6dc8dcd155e25742d3845d1aba0644010812f1ad235ac42e816306020cd40bb802f164a307c20b838914ca05340774031806e002c00289d101ee280402f8a05141a0dcc008847701ce0b5c2838c5b173a0e1413b8c0d0436325c05c87f915ca01bc68386e31a8e281c49789db13b235646bd803101da2d0c6dc8457144a169c016803f12e202bc04a8c1f08261034592881103a6008201fc4770016274400280f7006e28341b980e7125e00445038b430cfe03b403480311b721e6c459876b1a8e316c5ce838504ee303410d87f9192e2b9402680b91af602b40ca80f5022a028c2be8875013237345c389bf008205b201bc00501ee280402f89d1007e00dc5038a0d06e61b8c3c58117044e1e9c067403f93a2041a008c011140e0212008c00b18b603dc5ce838504ee0014500847713a235646bd8dcd141a029c1b98d1701ce281464b892f05ae27644ed8a071a8e04040ee801111c21c5c3908b8700961fe405c8ae51a0e01bc3b588b30a0e1e6c28d831d0216025c01f84f7012604ca080c9d108ee28341b98a0513b2276c01880ed140e2d0c50380e7125e1dac45981190f3625dc03480790f2a232c3ea87a90bd61f4c269871902f61cac18640a788ee27445068373036a039c0a2892f140e281430d806b0e5e029c28d40f793a211dc506837301ce24bc0af8a06806700cc02440c188aa06bc0b2818c81270014500885f00962e740058c5b01821eac0e881db14020dcc002841704a20404049820708cd016e002805f132e012424381dd01ee1ac402d813114b9046e4598005132e017c243804903ba1ac402d819b06d501260b2841f000a017c024834f132e14e41ab8517090e0a443b6811a80ff0e6c03f4139800a07c40d940138026281a094ca0d00d60fa40374125984206046068a0318422084127408b9842022a01ec6110079024e19c809307790116500804514290216264879b1166281409285ff0c961dac4bb8681074a021408581fb100a201c0e789db13b210cc0fc40858f36192c4bb80850d020e940fd819f036d04964c48148823b080c530820c818b356452e878c816708bc0398204810704a442580c480a705540298b8681033564383811d1aba020203fc5a70f1a25740ad404383b6236450082510272010c02f807f090e020a00ccd17104a04f400c40259af6351c03d8d1704be25746dc8d590252169c13e80191b9a11740c881250e0e18c200cc07b1a2e097c4ae8db91ab204a42d38025003202cc22c8507004104966dc817702c604920b3c95d05ca056e6e58a0b1b7211740b3414b9ab2345c03d825f0252056a05dc1d50176096a09ec507155d04e61a988d911a5020e23e80ed01d20be40b7813d01061572098c241037a2b9a01ec14b027204c401e81a702f905b668b8d0700de097c0adc5a702b5059e30681668187059412081db01d603a4061846106f226542cd897915f1056e306815a82cf07b4097415d81321bec0e340b7834a02dc4128d4900d6345a0adc1f7025d04ee0ce8163025d04c6098813a824b049409d412f825e04ea058c7a3016103761b480dd09cd056647683e08207040c06040e18bce03820a7c7eb0fda11520a4c4ed0649051e3fc80df030505062f5896f09a5030660f8a03115e030209dc13b03c900ae6108a030056316c163413b81ba04ea012c0dd004904e606e81ac8033037400c402181ba0082099c0dd04c504c606e8146825f03740a4412581ba059a079c0dd01e5048606e820a806f037401b403181ba00c208cc0dd0b89045e06e8576822303741e4410f81ba0f1a082c0dd167103f606e8a3681f703743c140f181ba28c2076c0dd125103ae06e83ac81d3037437a40e781ba09c2072c0dd0a4503864168a0e81bb2774502402f911a144c01740d194021cd43c3400b80160012063c7a70249012e5008b9d10be012a05ec349069a02764ca80e08117065c123827880df141c68b8d071ab2155c09c81be80d3118433f814f144900b6034802d112e1a4200bc45708a2005a016c0690361) (ReplayFast.packedGroup 6 0x215c2218b87002a31bc074847d0e0a1b541bc82091415004603d80830b4e22cc3cd808d0c42056c338895d030e06ea007c00b000a017c0018c971736316c092802b184206043fc8ae50172077c16c8a0d0222282c22e8dcb000e36e46bd8d471a0e052a003ca07000a000c6108011173a001c6068b250016316c5018821141a05941e780dd18de2ae40f18241131a2974459805d00721dac01581810ff2325c57280df024a00746838319140235ec283879b07d20e544c8829502123564484880b0c3a048c30a82e3023e1e344ae82f3001e00cc3e887db064d003e6ac82931af61c1c040819d025e058c1478770800f28341b480111402000c501879b1166001c18b80dd15a2027c51340078006280c015800b18b6325c6108011173a06045028a0d00d602e43fc8ae5025235ec05a800d1402217c5c381031a2e341c1f485070aae02dc12f895d05e620946ac879b1166023404b836908b631bc03a86150e0e0204003800f0256274407980fd01c2027c6a381cb0c460bb46b485a1060203e40774011941a116c1b488d9140a005c35581db03be07744918a29105620bc0708a0b0022188436981590e8d00461b480031406126c0b28407002203fa00bc923021d00460438156800f372c003400f851e00f46e6845d0275003603b89fe8007281c1f48002800f22fc308821d025d000e0068a0d000600c44e880070016281c23e81db000a090402f899702721b8c243813713fa049c18182130cfe01b408e40079402003c0018011141628340e1800d140e27440908a0513b2276c00f8d6b103e12840038135025a005a003c00513a200445058a0d0046000c00681db003228144ec89db140e007c42e80eb08ae03ec23e8705001e0484003817302ca0ba2003c76b080a13dc003802d00c60272016ca0b02a1007e4e880111416283401180030062003400c8a05140e11f43828b9b0e7a003c00f802d001a274400c801114162834503847d0e0a04840078135123e25544a8876b13c225d417e840513b608d4068402d992e00b40b9816505d100b60058c5b181a22d413b821b0ff22b9406f80e9070203ac22b81db01f604846dc8d4708fa00141208d591af6341c213839b0b4e056c4ae878d01b2074c5928c1f026200b401a822d00c201f4244820d044602f4028402d80c6281c3b580eb08ae001412080c303260d24054401f8022282c506800b001a281c3b588b313a204840ed8005140a27644ed802d094e289445383d90ba62b6417e813513f10066497815f140d005e3b58d69030a035c439887d05aa2912007c01114162834005800d140e274409081db000600c4002824106f22b2418180e901da2d0c16c86e308a625e420188b30ed6236c466820d04220854109822301c6005c072801f00890036503800513a200445058a0d0006008c0188a05001a3034459800f083e059400c815504362e1c5ce8b9b0be20154024867104860e040ee843504ca02545a180708033325c0058c5b004630340018a05001e28340b28a07000a1cbc0e18c6f0eba00bc3d58099023628045cd809b170e032c0138018805f27440018023140a341c64b800b18b6303445a827702a60e4c3fc8ae5084e00445058a0d02ca351c5038005006200346dc872f13b627646ac8d7b01b2020c2d3815b12ba046c3c68a0101ae192c27a82490de60282007ca07000a00445058a0d140a00bc1c0800f00be0542017ca07000a27440088a0b141a000c0188a05005e089c371805f02a100be50389d1002228340018a050e5e070c01b892f105620bc07386f3090200ba01bc0030f36281c45983a50fae22b2007ca07000a00445058a0d000600c4502835702a10036005800f001a126a018c2ad000100be0a782688047281c0088085141500660088a0b1312274400c8adc8007000c0088a0b010a281a001c00513a200445058a0d140a09040018989005e11f4503876b006e08f401a816b00462e7446c84f5004e1cd408c87470e0a0de431285fb035e03044bc8af8804700445058a0d006e05ac0028035047a2744502802f0046281c3258241000617fc3978073006220bc18182650de602ac2328135048a0f7a018c00513a200445068a05192e002c017822b0006043c62d8c0d116a09dc10d80b9140e351c3fc8ae500621eac3b589db13b2146c4658043183e2c940b8802d11521a4201bc00b000a27445068a05005e008c02f8a0711661dac23e82410006121c0728137087605a44fe8127019a084c08e40238022282c5068a070ed6192c23e879b13a2000c08789891402093446c8027124e28a408c8705105e0de43a980230de61ee453e402f9a8e325c0058c5b181a22d413b802f173a086c3fc8ae518de1d7405c80051402217c4ed89d90022282c2ff879b13a22834001810f140e22cc01887ab0842320c64280990df614441f886fd04da2e1c01b81e709aa113c4b887ca806f281c3cd80030022282c4c489d100ca0d7433d83790ce2229c5a18b44806336e4505845d1b9635ec683814a805f325c39789db13b2004450585ff18de1e6c0058c5b181a22d413b815313a22834001810f1b7226246ac8d7b11b213d40e4856902ba1c9457280bf00de169c0ad895d140e351c514804d105e023c3c640038006281a00cc77506f20412001c0111416281400c80310e5e1aac01b802f0006)) (q (ReplayFast.packedGroup 5 0x3c6a3800b140a283400086dd00120abc17c81110a72000c6108a0300d630340b28c9718b600ac13c87f915ca22cc06f8d07084e00345cd8b251ab2001c6dc8d7b01b2020c2d3815b12ba1e3400981b905720af40a189ef18dd003e1f9842507ee0de46a380d90106169c0ad895d0f1a35a46b5879b1452227c41d82008013000c6108a0514062834000806b181a059464b800b18b600ac13c87f915ca22cc06f8d07084e00345cd8b25104200141c081dd02c2049c0eb82270f36351c0988c6f009e1d3c5538ab903fa0022006cd59141a001c6dc8003140635ec019805b1a8e013c03f4009800e36e46bd80830122059a000ca0500020024505845d1b96325c0028a0d000600ac501800b18b6022c459879b028e02343fc809708622b9400687ab0d021d743a3804318dd003668b8d070aae141c5028a0d000e36e40018a031af602dc0b64009941a0dcc23b80e7125e28a40078003140628341b9847701ce0b5c0638233125e000464b80090016316c001802b18422e740c087f915ca02e4500800510be283400380891a0e02d463788b3011a2e1c006875d00ce025c10b86150049002617c80f1026e04fc50680070006280c459876b12ee01e40a080288003325c0028d59141a001c6dc80030056280c0058c5b1af609e40b287f901722b94000837308ee105c3cd8d0700de039c04a88b30ed6141c2d380270f92351c5008b9d101a006c092805714ba0082000cc970022282c3258c970016316c001802b04f21fe457280b9141a280c0b280050482003c0038db91af6236400a801700de1e6c0af80270392169c417815b12ba0004004823d0e8e00641f28047091603140268d468033281407480e7090202943988545016500266bd80071b72000c015800b18b6325c13c80b90ff22b94007806f0b4e056c4ae879b141623640e48027002e3564506848701ce120400484590f1a01346a34001800a1dac506800314060594120894b0002121c02c822d12ca0f6c5a18a510192066457c4011973a341c00840179a2e325c0058c5b000600ac13c87f915ca282c6838557140a0de43cd89db13b223b446c845d1b9602e40038db91af6141c0138747039203a42788c6f06421d74404803b0f5620940d2816c802b325c5cd8d070023002c62d8003005609e43fc8ae5024a282c22e8dcb0172001c6dc8d7b0296351a007c00f192e002c62d800300563084002805f173606043fc8ae50172077c5028a0d05b204445058a01047e35640038db91af6351c008823f03be281450682d90222282c32586d300063084002805f1402236464b800714061cc4340822f0f46132c05884f108c6) (ReplayFast.packedGroup 2 0x281406d8a0707d227440028a05141a000c501800b18b6325c000806b02ca09e44598007024a2e6c4cb805f0092121c0d58127044e1e6c63781310e9e034a003c00b18b6000c0158c97140a280c506800100d609e406f87f915ca341c213876b1166059420f8d59000e36e46bd800d1402))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80004200800a000008000000400000000000000049010000420200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80004200800a000008000000400000000000000049010000420200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80004200800a000008000000400000000000000049010000420200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 58, 76, 84, 87, 90, 154, 183, 205, 207, 219, 229, 234, 251] 0x80004200800a000008000000400000000000000049010000420200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
