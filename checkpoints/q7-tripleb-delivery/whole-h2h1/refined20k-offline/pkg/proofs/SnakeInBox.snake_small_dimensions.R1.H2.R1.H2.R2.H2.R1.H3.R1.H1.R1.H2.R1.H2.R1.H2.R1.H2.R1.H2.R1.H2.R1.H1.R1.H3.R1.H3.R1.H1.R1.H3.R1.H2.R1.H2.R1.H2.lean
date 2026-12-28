import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1e61dc3a873) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x1da394668c5)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14c691520))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xe65c5388)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x121892)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x13a2340e80d)) (.fork (leaf 0x1722a453889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x101dfc260)) (leaf 0x1101d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xea1cc2a835) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xbdd742e6)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x14e29451883) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf4de2258)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1de39c6786f)) (.fork (leaf 0x10f18d) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xdbdb024a)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xea1cc2a853)) (.fork (leaf 0x17a2b44682d) (leaf 0x15787e))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x10d613266)) (leaf 0x1f23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 15 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 23 3 (by decide))⟩,(bitC h 39 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1e61ec39853) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xb4d62234)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1b62744d88b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xed5d3254)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1da3945686d)) (.fork (leaf 0x1922a444809) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xd45a1246)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x15a29416825)) (.fork (leaf 0x1762b45582b) (leaf 0x1538f6))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x107607262)) (leaf 0x1be3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d239c728a9)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x11f80e)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x79072)) (.fork (leaf 0x16e2a4538a3) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xfbdf03de)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ee3cc71873)) (.fork (leaf 0x12223c46889) (leaf 0x145e84506))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xe0dba24c)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1be36c4f89b)) (leaf 0x17e2bc5588f)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x111e1c436)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 1 3 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 24 7 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 13 7 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 27 7 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61dc39863) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xb0d5a2b2)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1722644a889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe95cb252)) (leaf 0x38c3986b0ce19031c43046)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1da3ac668ad)) (.fork (leaf 0x18622c41803) (leaf 0x13866927e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xd0d9a244)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x7e0dc0f817)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1518f2))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x103e003fe)) (leaf 0x1ea35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xee1cc33837) (leaf 0x13c848))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x11e80c)) (leaf 0x1ea2f45a895))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x5602c)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xf8dea25a)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x2023c4778d1)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x143856))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x12689c)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17e2c4578a7) (leaf 0x2b9))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x10fe18268)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 16 3 (by decide))⟩,(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 23 7 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 27 3 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13a844))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xb8d6a236)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1498e2))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xf0dda256)) (leaf 0x1ba3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x15a2744688b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0xd7da8248)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x720dc1a833)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1558fa))) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x10a60d418)) (leaf 0x3d86f0d81ae34863056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1d239464869)) (.fork (leaf 0x102a03) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x120810)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x12620c09803)) (.fork (leaf 0x16e2bc53827) (leaf 0x168eca592))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xfedf63ea)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x13625449883) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xb212423809) (leaf 0xe3dc024e)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x17a2ec568ab)) (leaf 0x1de2bc5382f)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x114e22442)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(inc h 11 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(prev h 25 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(prev h 28 6 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2023846f8d1)) (.fork (leaf 0x1e61d439853) (leaf 0x1378be))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c728e3)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13225c4a889) (leaf 0x14d693524))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xe7dc8250)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e23b4758e5)) (.fork (leaf 0x2022043c861) (leaf 0x13766727e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xced96242)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x7a0d40e815)) (.fork (leaf 0x1d22a452889) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x102dfe3fa)) (leaf 0x1ea3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1de3a473867)) (.fork (leaf 0xf21dc39867) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xbfd782ee)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12d8aa)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1101ef)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14267d284))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xdcdb224a)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023c440871)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x10e615266)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(prev h 23 5 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d639c71863)) (.fork (leaf 0x1e61cc29833) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0xb6d66234)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x2023e47b8f5)) (.fork (leaf 0x17627c4d88b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xeedd63aa)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e23bc758af)) (.fork (leaf 0x15623c45883) (leaf 0x13be704de))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xd5da4346)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x620bc1682b)) (.fork (leaf 0x1762bc5588b) (leaf 0x1548f8))) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x10960b414)) (leaf 0x3d86f0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e23a472869)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xc758723e)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x640a813024043084)) (.fork (leaf 0x16e2bc538a3) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x12f82e)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16224446889) (leaf 0x1448d8))) (.fork (.fork (leaf 0x101147) (leaf 0xe2dbe24e)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x17e2dc578a7)) (leaf 0x1de2fc578a7)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x113e2043e)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 17 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 10 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(prev h 25 4 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(inc h 6 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d6394718c3)) (.fork (leaf 0xf61cc31853) (leaf 0x11de34270))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xb2d5e2ba)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1478de))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xeb5cf252)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13224444809) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xd259d338)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762b4558a3) (leaf 0x1528f4))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x105e04262)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x106a0b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xc357f2fc)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x6a054)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xfadee25c)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x10d18f) (leaf 0x144e82502))) (.fork (.fork (leaf 0x10c145) (leaf 0xdfdb824c)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2c45782f) (leaf 0x63e))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x110e1a432)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 24 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 21 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(inc h 13 5 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(finish h)⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(prev h 27 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1ea394628a5)) (.fork (leaf 0xf21d439855) (leaf 0x125643484))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xbbd702de)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x12c828)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xd9dac248)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x20230440841)) (.fork (leaf 0x1da2b4558a5) (leaf 0x15687c))) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0x1338b6)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1021fc3d877) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xcad8e240)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1322240c809)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xffdf83ee)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xd212422809) (leaf 0x128820)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1722dc5a8b3)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1021c436851) (leaf 0x1368bc)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x116a2b)) (.fork (leaf 0x1e61ec3a873) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1be35c678c7)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xde14427847) (leaf 0xe75c7250)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x2022043f871) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xcdd94242)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1622a452889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x1025fd3f8)) (leaf 0x1ba3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xf21d42a835) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x11d88a)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023fc70881)) (.fork (leaf 0x15629c51883) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf5de4258)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1de33c5786f)) (.fork (leaf 0x19e2444788b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x9611421803) (leaf 0xdc5b124a)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xee1cc33863)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0x10de14266)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 15 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(prev h 23 4 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1d639c718c3)) (.fork (leaf 0x1e61cc31853) (leaf 0x1398c2))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xb5d64234)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee35c5b877)) (.fork (leaf 0x17627c4d893) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xee5d5254)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13623445883) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xd55a3246)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xde19c17827)) (.fork (leaf 0x1762bc558a3) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x108e0a264)) (leaf 0x1ee37c6b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e23a4728c9)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0xc658523e)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x610a212422843084)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xfcdf225c)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1e638c59873)) (.fork (leaf 0x16224447889) (leaf 0x146685508))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x12789e)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1da394568a5)) (leaf 0x1de2bc5582f)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x11361f26a)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 17 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 10 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 25 3 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(inc h 6 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 28 3 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ce39471863)) (.fork (leaf 0x1e61dc39853) (leaf 0x138840))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0xb1d5c2b6)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1b22e44c889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xea5cd252)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1e23b4728cd)) (.fork (leaf 0x18624c41803) (leaf 0x140850))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xd1d9c244)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x4207c0e81b)) (.fork (leaf 0x15e2b45588b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1318b2)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfe1dc33837) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xc2d7e23c)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x5b036)) (.fork (leaf 0x16a2b4548a5) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12e82c)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023c4748d1)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x144681286))) (.fork (.fork (leaf 0x103145) (leaf 0xdf5b724c)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1de33c5788f)) (.fork (leaf 0x17e2c45788f) (leaf 0x2bd))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x110619430)) (leaf 0x3786e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 5 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 27 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x124e42274))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xb9d6c236)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x10ea1b)) (.fork (leaf 0x17a2744681d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xf1ddc256)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1de3ac7386f)) (.fork (leaf 0x19a2744888d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x10ca17) (leaf 0xd8daa248)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xf61cc1d833)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xda1ac2582b) (leaf 0x10ae0e41a)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1de3b47586b)) (.fork (leaf 0x1021f43d83d) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xc9d8c240)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xff5f73ec)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16a2644a893) (leaf 0x14968b514))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe45c124e)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x17e2ec578ab)) (leaf 0x1de2fc5782f)) (.fork (.fork (leaf 0x108a0f) (leaf 0x115623444)) (leaf 0x1c237c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(conC h 6 (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 18 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 21] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(prev h 28 7 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d639c728e3)) (.fork (leaf 0xf61dc39833) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ea3cc728e3)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b22644b889) (leaf 0x1468dc))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x129822)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1da3ac728cd)) (.fork (leaf 0x12622c41803) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x122814)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x13a2540e815)) (.fork (leaf 0x1d22e454889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1035ff3fc)) (leaf 0x1ba35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee3a473867)) (.fork (leaf 0xfe1dc39867) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xc0d7a2f2)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xf7de825a)) (leaf 0x1de37c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1161ef)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xdd5b324a)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023f44087d)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2b5))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x134838)) (leaf 0x3e86f0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 23 6 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [99, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1e639c718a3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0xb7d68236)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12b8a6)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e23bc678af)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13d673282))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x124818)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1622b41882d)) (.fork (leaf 0x1d62bc5588b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x109e0c416)) (leaf 0x3d86f0d81ae3484b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f23a4728a9)) (.fork (leaf 0xfe1ec3583b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xc7d8830e)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xfe5f525e)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1a22c448889) (leaf 0x148689510))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe35bf24e)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ee39c5b8a7)) (leaf 0x1de2bc5388f)) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x114621440)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 25 5 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(prev h 6 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d639471863)) (.fork (leaf 0x1e61ec39863) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x11a804)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1b62744d893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x12a8a4)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19224444809) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x123816)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x14227c1081f)) (.fork (leaf 0x1762b45588b) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x106605262)) (leaf 0x1be3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021e434859) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xc4581300)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x72064)) (.fork (leaf 0x1ca2b452825) (leaf 0x14c868))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xfb5ef3dc)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x11218f) (leaf 0x145683504))) (.fork (.fork (leaf 0xce12423843) (leaf 0xe05b924c)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ba36c4e89b)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x11161b434)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 24 5 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 13 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 27 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1d439855) (leaf 0x126645274))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xbcd722e2)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf3de0258)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe3bc738af)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x12589a)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xde1ac2784b)) (.fork (leaf 0x15a2944682d) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x10ce12266)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1021fc3d83f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xcbd9031e)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x19222424809)) (.fork (leaf 0x1131a7) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x130830)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16e2644b893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe5dc4250)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x17e2ec5b8b3)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x1021c434831) (leaf 0x11762726c)) (leaf 0x1be36c6b85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(inc h 29 4 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1be35c6785f)) (.fork (leaf 0xf61d439853) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3946a8c5)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xe6dc6250)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x2022043f879) (leaf 0x13666527e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xcd593242)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1d22a453889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x1025fd260)) (leaf 0x1ba3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ea1d439835) (leaf 0x13b846))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x11d80a)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c629451883) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf55e3258)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x15e2444788b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xdbdb035e)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x20238440861)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x10d613424)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 23 4 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1e61ec39833) (leaf 0x139842))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xb5563234)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x148860))) (.fork (.fork (leaf 0xc214427811) (leaf 0xeddd4254)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x11e23445883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xd4da2246)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d62b45588b) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x1328b4)) (leaf 0x1ee3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d239c72869)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x11f88e)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2102202402803004)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xfc5f13e0)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ee3cc59873)) (.fork (leaf 0x14224447889) (leaf 0x146685286))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xe0dba372)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x17a2d4568a5)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x13583a)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 13 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ce394718a3)) (.fork (leaf 0xee1cc29833) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0xb155b2b4)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1b22644a889) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xe9dcc252)) (leaf 0x1111c7)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1da3ac6686d)) (.fork (leaf 0x14624c41803) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xd159b244)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762bc568ab) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x131832)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x11e88c)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x5702e)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf95eb25a)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x2023c4778b1)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1438d6))) (.fork (.fork (leaf 0x102145) (leaf 0xdedb624c)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1da3345688d)) (.fork (leaf 0x1de2c4578a7) (leaf 0x2bb))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x110619268)) (leaf 0x3e86f0dc1b63484d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 16 4 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 27 4 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e63ac71863)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xb956b236)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xf15db256)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1de3ac738af)) (.fork (leaf 0x19a2b44688b) (leaf 0x13e675282))) (.fork (.fork (leaf 0x10813f) (leaf 0xd85a9248)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xea1cc1a833)) (.fork (leaf 0x1d62ec5588b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x10ae0e264)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1d239454869)) (.fork (leaf 0x104a07) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x120890)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xff5f725e)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14968b288))) (.fork (.fork (leaf 0xd212423809) (leaf 0xe3dc037e)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1da3ac568ab)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x11562326a)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 18 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(inc h 28 7 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023846e8d9)) (.fork (leaf 0xf61dc39853) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1da3ac728e3)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1722644b889) (leaf 0x14685c))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xe7dc838e)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e23b4758cd)) (.fork (leaf 0x20220438861) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xcf597242)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xba1540e815)) (.fork (leaf 0x1722c454889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1035ff260)) (leaf 0x1ea3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xf21dc39837) (leaf 0x12964b276))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xc05792f0)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x85)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14b866))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xf75e725a)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x114a27)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xdcdb2362)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023e440879)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2b3))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x10e615428)) (leaf 0x1be3746d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 23 6 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 4 5 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(prev h 26 7 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1e639c718c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12263d272))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x11b806)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12b826)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e23bc738af)) (.fork (leaf 0x15626c45883) (leaf 0x1418d2))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xd65a5348)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xde1ac1782b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x109e0c264)) (leaf 0x3d86c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1f23a4728c9)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xc758730c)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x12f8ae)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1a224446889) (leaf 0x148689288))) (.fork (.fork (leaf 0x104147) (leaf 0xe2dbe37a)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1de39c578a7)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x11462126a)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 10 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 25 5 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(prev h 6 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d6394718a3)) (.fork (leaf 0xf61cc31833) (leaf 0x11e635270))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xb355f2bc)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1762744d893) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x12a824)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15224444809) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xd2d9e33a)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1422741081d)) (.fork (leaf 0x1d62b4558a3) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x105e04406)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021e43b839) (leaf 0x12d653278))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xc3d802fe)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x6b056)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xfb5ef25c)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ee3d479873)) (.fork (leaf 0x11018f) (leaf 0x145683286))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xdfdb836e)) (leaf 0x1141bf))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x17a2ec4e89b)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x11161b268)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 24 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 13 5 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 27 6 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xf21d439835) (leaf 0x125e44274))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xbc5712e0)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x2023f46e8bd)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14a864))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x12c8a8)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1de3ac678af)) (.fork (leaf 0x19a2b44680d) (leaf 0x142854))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x12581a)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0xde19c27847)) (.fork (leaf 0x17a2b45288d) (leaf 0x1568fc))) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0x10c611266)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d638c5586b)) (.fork (leaf 0x1021fc3d85f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xcb58f240)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x15222414809)) (.fork (leaf 0x1111a7) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1005f93f0)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14585a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1288a0)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x17a2ec5a8b3)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x116e2626c)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(inc h 29 3 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2023846f8dd)) (.fork (leaf 0x1e61d439863) (leaf 0x13783e))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee39c6b8c7)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xe75c738c)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x2022043e879) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0xce595242)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xde13c1780f)) (.fork (leaf 0x1722a452889) (leaf 0x150870))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x102dfe260)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfa1d42a835) (leaf 0x128649276))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xbf57723a)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023fc60881)) (.fork (leaf 0x1c629c51883) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12d82a)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x19e27c4888f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xdc5b1360)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xf61cc35863)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x10de14426)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 23 5 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1d639c718a3)) (.fork (leaf 0x1e61cc31833) (leaf 0x12163b272))) (.fork (.fork (leaf 0x720dc13817) (leaf 0xb6565234)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x112a23)) (.fork (leaf 0x1b627c4d893) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xe214427811) (leaf 0xee5d53a8)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e23bc758cf)) (.fork (leaf 0x13623c45883) (leaf 0x13be70280))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xd5da4246)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0xee19c1b827)) (.fork (leaf 0x1d62bc558a3) (leaf 0x154878))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x10960b264)) (leaf 0x1be35c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e23a4728a9)) (.fork (leaf 0xfa1ec3583b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x104139) (leaf 0xc6d8623e)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x2402803004003004)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xfcdf23e2)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1a224447889) (leaf 0x144858))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xe25bd24e)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3945a8a5)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x113e2026a)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 10 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 25 4 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(inc h 6 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 14 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1e61dc39833) (leaf 0x1388c0))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xb255d2b8)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17627c4e89b) (leaf 0x14785e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xeadce252)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e23b4728ad)) (.fork (leaf 0x18628c41803) (leaf 0x1408d0))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xd1d9c336)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x152874))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x105603262)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12c651278))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xc357f23c)) (leaf 0x1722dc59897))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x6704e)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x12e8ac)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023c4688b1)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x144e82286))) (.fork (.fork (leaf 0x105145) (leaf 0xdf5b736c)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ea3545a895)) (.fork (leaf 0x1de2fc588af) (leaf 0x2bf))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x110e1a268)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 24 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 5 4 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 27 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d2394628a5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x125643274))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0xba56d236)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x110a1f)) (.fork (leaf 0x1ba2744681d) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xf25dd256)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x19a2b44888d) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xd95ab248)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1722dc1c837)) (.fork (leaf 0x15a2ac5288d) (leaf 0x185703604))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x133836)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1de3ac7186b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xca58d240)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x12222408809)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xffdf825e)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1aa2644a893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xb212422809) (leaf 0xe45c1380)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1de3ac578ab)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x1021c436869) (leaf 0x13683c)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(conC h 7 (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 18 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1de3ac738e3)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1422644a889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1298a2)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14622c41803) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x122894)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xea1541a815)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x151872))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x103e00260)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfe1dc39837) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xc157b2f4)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x87)) (.fork (leaf 0x16a2b4528a3) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xf85e925a)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x2023c4778e9)) (.fork (leaf 0x19e2bc4780f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xdd5b3364)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023fc4087f)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2b7))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x1348b8)) (leaf 0x3e86e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 23 7 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12363f272))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xb8569236)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1b62ec4d893) (leaf 0x149862))) (.fork (.fork (leaf 0xe615429813) (leaf 0xf05d9256)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x19a2444688b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x124898)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d62bc5582b) (leaf 0x15587a))) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x10a60d264)) (leaf 0x3786c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1f23a472869)) (.fork (leaf 0xf61cc3583b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xc8589310)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xfedf625e)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x12e25449883) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xa212423809) (leaf 0xe35bf37c)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1622bc568ab)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x114e2226a)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(inc h 25 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 14 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e6394718c3)) (.fork (leaf 0xf61cc29833) (leaf 0x11f637270))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xb4561234)) (leaf 0x3603c0600b115c2a048030))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1762744d88b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe214427849) (leaf 0xecdd2254)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1da394668ad)) (.fork (leaf 0x19226444809) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x123896)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x7a0d416825)) (.fork (leaf 0x1d62ec568ab) (leaf 0x153876))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x106e06262)) (leaf 0x1ee37c6c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021e42c839) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xc4d82302)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x73066)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xfbdf025c)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x11518f) (leaf 0x145e84286))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xe05b9370)) (leaf 0x2023045e8b9))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x17e2ec4f89b)) (leaf 0x1de2c45782f)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x111e1c268)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 1 2 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 24 6 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 21 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 13 6 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 27 7 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfa1d439835) (leaf 0x126e46274))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xbd5732e4)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023fc778bf)) (.fork (leaf 0x14227c4e821) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf45e1258)) (leaf 0x1be344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1de39c678af)) (.fork (leaf 0x10e18d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xdb5af24a)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1a233c2884f)) (.fork (leaf 0x1da2f45688d) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x10ce12422)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x121812)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622a453889) (leaf 0x14f86e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1308b0)) (leaf 0x3a03c0700d119c32048050)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ae2644b893) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe65c5250)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ee3cc5b8b3)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11762744c)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 19 4 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 29 4 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10d44d9842a883f1bec4ae417792a2171c0bb85c487fb24541fe44138c561522208c95307ca0daa203c6050c1225b2201c75d13aa1d6a1fec70b0f510fee6d382631b510fe61ee895e87ef1914321820087eb165c44343f182ca17120e3c1c712a50ad615a895e87cf25442e289ef0b850f86487891312d90f2e38187548773052c1ef81c8876f1be447e883c876b167c35643b18fee1f5a1d7c957062e26ec1894317862e255a1d5c63b12c10ea61318460870b15744ae4383885e25821bbc95302960f7c13e41918f5206443d6436f82960e2a1b6c59106710dae0e0895286d323ec451893c86cf021c14280d286af20ac4168200869f1fcc3fc896c86931ed41a4434d8fc21f6c4b643498f72082a19dc451011e08ea19cc56b105a152219ac1010206081a186c245134e0902183c91912b50c163ac895685ff0cbc19681fa85fb37246ec4293852630ba17dc29318590be61498c2a85ef0a4c61442f58526309a133c26716890bce1338b4285e3099c5a042ef84ce2cfa176c267167905460a88b3685d7054459a42e982a22cca173c15116610b660a88b2e84d709ac58c42d784d62c5a16ac26b16290b4e1358b1285a309ac58842cb80162c22164c29b156d0b1e14d8ab4858b0a6c55942c385362ac215fc14f152909fe13f8a84857b09fc5414287850e29da158c28714e909c653382b104e2296215dc2b114a90ae64a584bc856f310c62282b58e1e256a149cc230002309213ec1bd12a509e6028895684e701f403a426d905e20c4100426b961a085c587415196562cb40a6c14d0ae605444af414d92a60532134cb1b13422c72133cb39046e2cea075cafb15f2266c56840dd81ba2b92005c00b15ea2b94133800b04ee0a6c57a80eb154e2adc564800b0536053c57a80eb15ee2b7456f8ad1158a2ad415a8aa484cf2aec4cc40eb95ca2a744c98a9e80170adc075829b157209dc5558293153609fc545826b04d209b4139827904ce002c6eb8dd51435002e0058a2884cf099c51b427984f22902139c273149d09b61368a5e84d309a4537426b84fa29f2075c29b04ee053c13f8287159a2b3c55d8ab7154e2aa454e8a97150a29dc075827104d6295c52c8a53148e054c52240eb94ce03ac53042b7853609dc0a78ae115c62b441598ac9156e2aa415aca95151a263454742b395a22aec4cb42b18562290c1068a44856309ac523429b955a08d45574277829e0a4c54c414f85360ac413b827104d629a45358a6314ae29645298a47029e2912158c28714f10a6e13f8a8685270a4c143827d14f50a4e13f8a88850f29c40018a7284ff29fc1088a8084fb09a413b8a6c84d309b41348a5c84db09cc1368a4c84e709e41398a3e84f309e413e8dd51ba6286213ec00b144d09e61338a3484ef09a41388a5a84d309b41348a4a84db09cc1368a3c84e709cc13b8dd31ba2285a13bc00b144909ce1338a3284e309a41358a4884d309b41348a3a84db09b41388dd11b9e2852138c00b144509b61338a3084d709a451c826b04da37346e58a1084db002c50f426b84ce28b2134c26904d6373c6e68a1284d7002c5104269945e099e4a68a2a8017252450e40098012273c00542658012273400542638012272c00542598012272400542558012270c0054007801226e40054005800a25f40034237800a25ec0034235800a25e40034003800a25dc0034001800225d40014217800225cc0014211800225c4001420d800225bc001420b929e252c4b44207929a25244b342019296253c4b241fb929225344b141f98016251400441e9925a002a0f2c92b00150766468800a83ab202400541b78e4e001a0d2c725000d068e391800683431c84003419f8e3e001a0c9c71b000d064638c800683171c5c00341878e2a001a0c1c6dd001505fe2c4800682ef1614003416b8afe001a0b4c5470005059e2a2800282cb150400141638a26001a0b0c511000d057e287800682bb1434003415b89e2000a0acc4ed000d055e275800682ab12ac0014153894a000a0a7c4a3000504f600384a1000904ee003849f000904de003849b000904d60038499000904ce0018497000104c600184950001049e00184930001048e001849100010486001848f0001047e001848d00010476004848b0015046e23f8008823311e4004411588be0022089c45b001104361fd800881e70db400440ef86ce0022076c2ff0009039e17e800481cb0bec00240e385f20012070c2f70009032617a800481870bcc00240c185e2001205fc2ef000902a61768004814f0b2c00040a5858a0002051c2c30001028615d8008813f0ae4004409d82d2001204dc167000902660b28004812f058c002409582c20012049c15f000901e60ae800480e7056c002407182b20012037c157000901b608d800080d702a40024067814e0012032c0a50009018e051800480c30284002405f813e001202ec09d0009016e04d800480b3025c002405780e20002020c067000900f6031800480770184002403980be0012016c05d000900ae02d8004805301640024027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xbc415b8c4e85e3138462e42ef98be31a2174c2e905de0adc62642ef89c2316a174cc5f18cd0b9e17382e9056e312a174c4e118b10b9e62f8c6485a70b4c17382b718910b9e2708c5685a7317c631429385260b4c2728c1285a7138c61042c385f60b0c2728c108587138c60f42bd85f20af42728c0e857b138c60e42bb85ee0aec2728c0c8577138c60d42b185620bc41438b2305d10ac626b8b4e8383070417782e705a62c820e0c4d71699014e16181c109b20af415882bb00a5159641085530c6614a21b2c36512ae200c4ad40558422023c02a456380021c143734075842201ec03a455d842202b404780748ab32544447855d0b950886125812d044212d223ac21708e912fe25f8960893b04fc24e4555922a257c48d836e87ff09dc36c43d992c223fc40f88e88673085c19c436d842e0db212cc3d904b20e6418f83fe836327843eb41af92a206bc4cf81b082cf059c4a8446188c203f20c8c19112b5100e2018956815708d4055443388662582215c42b12c10e2e1c5895e800f001c371454d8b9a254219fc33f12b1152600086e68a8f20fc4ae454590ae257a23bc26508ed150e3cb89588a831ec44ad42cd80020b3229ec75712ad049610b8124867b0cf44ac4341868225621a1c34312b10d1e1a38958868b0d144ac453b842201d2017c20d005d070e0e18952872b0e544af43938726257a1c8c39112bd14de12c83fe837f06fc4a941b5836a254229ac1af12a101a60018068835706ac4a8452b829a253c2bb4529842e1522160c00705810c4618889568a4f21044ae45259086257228fc5c912a1146e2e189508a33172c4a845178b8a254228ac84512b9144e132893c86330c644ab430f861e255a288c7ad12b5143e3d4895a8a1b23b44b040098012250a285c8e712c1142641d895c8a0f23bc4b0450591d6258225dc8e912c110b621689608903002424042d587320e7c4b542c592ba227c221849e806f00dc25d8950850f0b541438b0315f6042457c42878a0e0b14282828715ae2afc16181c109b20af41588053057629444c08a528a0f0b145688ad5050e141655d80b289ff07bc151828089fb339c2438ce8835b06b44a844f786020c0c0fd414592a606040a2827c89eb2df43058b7e876f0edc4ae44f3801211b424043b9808200ac1dc405380a6299226ec4dd1b3913c626e8d9a858b0b1457744d989b22a420e0c1c1154113be6bf8d8109d60fb44af44ed8df21e62275cd7f116a3602274cbcd0cf22f3a273cce70f7633a2272cc0904ee301a214cbdb17ba2f345e78bc1136e2ee21c7cc950ed2325a1c2c0cf132a033218ac14b07250b2e447887e838b07144a942c784ee1b2c4a983eb00a209f215fc8fb11ee25b2159c3e502e60f32157c4b30e690a6e2cd85a3040109de15786d512a509ae214896084d30374248426786a61eec4ac4151862a255a0a7c5b10b660802097c38f12bd0376097838512a1036e446881d099d02f664a832b192d002e13484e504ce054413f8b2904d60b1c15f800b029e09dc14d8b0915f22c2c55d82b301b62aec57c80bd1519036e54a8aa901ba2aec57c80db1539037655b8aa5156a2b2c56e80dd15e10afe15f8ac5059603ac56c42c7859603ac1638add15e6002c58544e589ae2d4a134cb6716ca13945aa826916ad139613f8b2505d60bcc16bc4d716a109fe16b84e5058a2bcc13f82c715bd139658382c515da2b945828afb133a2be2162c27f15b62b64159828784e22b0213fc271057e2b1a138c2c509ca139c13f828700a609c2273c4d9152513960e08aa280a729840298a6289c730540038c1689c331440028c52891334642448d1689bf35dc4498d7889bb25746cc84431b2d136e6dc82651b750b266e080091b850b1e15f8acb0592070413b8aa6857f0b1c26d84d9057d136e0e08aa489b32a340448a8e89af2d1c2da8b48856f256c26b8c4518860adc172895e89af255c621870d1889070654e8091153d06f60ef820680e3254c0de80710381064e25f8960830f25740c98187107513560a680910cc208ea269c1ed12d5134603580630439133e43f89f711091336221895c886310c44b044cb92c2245441188e6898f206440d8200898b171c4a844c3809a0c3a221c9010886258225fc8fd101e23ba25ec70b0f6108864c78220836725440b98951025a072c0d944b5849604b411144b1888a093c10f40b78a720a5c069405583e601d2029c05500a6254a05ac0b5016e07ea257c38106fe07ea256c3cf07a225aa255c957062a261418c44a98ee61df410544a792b21be43ef88fd094112964ac879514061e5a251c95f00e602741c844a18f26256224fc83d12b912761258242893708ec1208073093309341034497810e033a24acd5d10c6357a249c88d10fd124610e89890441123e1ca89a5071d015602a84cf12ad123630c861d12d9122e48a895f06ed12263fe895a890f1f243e1820a890b268c0e144838f56256a23fc827104a0802189c31312ad11f65c18b9884a32f341288bce88f71e644ac43f18f6227643d7416782ce0fc223cc59908eb15442a444739b0e09646c444718e0e213a235c2a901fd11864c880f888bf32dc666445d9a460954692445b9176221a21acda30869116615380f888972704219443992ae0f9418943fb87f636b221ac3fb1b5510be131896c8853)) (q (ReplayFast.packedGroup 6 0x135e277805309ad0bb6277805305d90b66277805305b103ae277805301d513ae005858488e713ac23942fb89d60bea2dfc6310b7d16f631885bc85ef150417b42f98a82342417c46bf8c6234d235ec6311a6d1ae6081803501ad1ac60a481248d5f19044ad46ab92be063e0a58242831b06340c781fa8d5309445ed46a781aa25fc06946a581c2081a262c9510a9a2794262469d837e26ac0e34695979a09845e7468f9166257a346c9610c76246428545018a02120a29fcafb0a7e2be2345c05309de0bb423e84d709ea2daa344c8170a0d1a1e14880ce81a303444c480d48d0b020412682228d0732246358c728c332df432a861912a119fe1fd8489086a19fa340c863074e257a33ec3e507e60bce4468884801713bc179868116d2199c33e800a8d030ac400546678caa2d52318cd2f06fa34c2277cb1b01ba2c72275c4ef12ae13ac4af8d810c62199a33fcdb7059119f6143827e879b0f741e6467b89ea2d5a33cc3dd0715010e0218031005d19de4398871041519d61ad835d12d5042657d810915f119ce377849e82b7056c0a982008ce30134336466f902e23c2336c033005d19ae1ef83cc8cd322344ae46679176254a332c89107e9198e4a8889f0ab60f9a330c2e1059918f631e873c8cbb0c8410342718c06082a0e0cb7d03be2dfa075c27101d6070217ec0370972033a029c2fd006e014a32dcc73191119665be861716fd195e6ae88731abd00b6069802d019d19565be81d316fd19464af812f13760e4a327cd3f1aa118465be861116fd19365d18baa8943224443f416388f6058c250464b92ba205c37c888d02fd0fbe1f789528a7b0234055430592ae14f450283048c1b2df43068b7e8c9301140df46479862107c6194641922a115c4af45419a16176c686415d8a820574287463f8ac2152e2a585288c7b274c39d46358a520802319ccdf19e501de03b853a85c70b8c166426784ce081a318cd7f07de3602314c7030dde20642a4462797562f02201c72b0805189644f895089f713ec3cd417f893e05fc28a4621911a187e37c81578e6a055c39e4615888210b2300c6f30ac517fe11f89a3048116a62d485a5040117f615082808bf716742cc82008bf300cc1bc437d906625841be882912bd17de09585f5828e049227cc95909f2243429245f38b3211d2292c9590df217320d0c5250342127a2f8c811102608022f7c6ef0a9100f601c803d01a912164a9848506d5110e22084430975125e2cf888f110d0de61488496835b0dec1bc81fa835706ac4d481ac8bdb072c0e782068bd7021c19f45e185420a240b78280891f123c4af444388862572165c59f059517764b088fd102e12ea2edc35f0fe225622ecc9d1006e1fa43ef80cf0bab021c4ac45d3903e208410045cf903e1c0c2a445cd92b21f7c25043698b261adc35642658fca099436283688b97035c4c580d08b93020c06945c79a7a353a178cd331a1e0bc22c1cceb19f916066608cdc8aff330466b457d993632ba2bdcc6f1909138e6378c8a89c3138c270457997a62f9a2bbcbd317d915d65d38bbc8ae72e9c5e144d789ae2e62168c2d116e915c65ad8b748acf0b445b744e596b62dba17ac2f50b0633b217ac2d30b023362169c2d30afe330a169c2bb0af632c215dc2b70af2327215bc2b709ca321a15bc2b705760b4c17a8c38856f0adc63842bb89be0aec2bb8bfe89bf137c2ba8be889bf13742b98bd489bb13742b88bbe89bb13742b38ba889bb135c26f8b9a89af0bb426b8b8485db0b441768b7084e7084400982ff04e50b4616c82d116b9104e2d28813042e15ac2a9841288f3085c410864308f1136e465857c89b324dc46442eb926e1e02138c27105d507061388ae90382136c58042d984e20b6426c8aea88e711cc26e45c59ab235aa2e1cd5b1ad117066ac8d688b7f34e46a445bd9a72351a2ddcd0705f116e66718cf88b6f339467b45b599c633da2d3ccb7199d168e6488ca68b37324c6534595992632a22c7c2ef18f50a4e5f982928b1b2fd4149458b97962f7a2c4cbc917bd161e5e58be08b0b2e845d9400b80162e42179c00b171d0bae57482d884e30bac1388ac285d72afc56b42c99b620b2216bcdb11b6909fe13f8b78856309fc5bb400b84fe002c5bd428785622d7a13fc58505ae0bcc175828704fe2c9a2c2c2b116c513c61588b60859336cc16443fb9b4a0fea26ecd9509b912266c984f088e735d423942fb9ae20bea17ccd1505f10bde68982f688bb344422e84891a39117622e8d288b0733542c0ccbf0aff32b42bdcc990af3320c272c2b718d90bbe61f82ee85d330f417442e798760b9a270cc3705a50ade17a84e509c230d415b8c4689c3138462a44e598be3182149cc0505250b0e60182c2857b300415e44e397fa0aea17ac57705ea138c5fd84e51815138e2718c188aef2f942bacbd10ae72eec2b8cba50acf2e5c26fcb8109af2db4176c2d116b10b6657f81c085a3136c26b82ed05b22c7c57e82d089af135c5a544db95ce136655f8ad280a7294c02942fd94a2014a164c2fd0592136c6df42c98592371a17ec2fd09b2136c6de44d985923712239c4731b0a137c6be447388e6363217dc2fb1b06137c6bd42fb88e6362a17cc2f90912348217cc45d1a590bde17b84891a3d0bde22e8d2a85e30bc42448d1a85e3117469342ef85de) (ReplayFast.packedGroup 6 0x2f432e483f91fa1b9241ec6430e7520ee2a6883993a61462360c6b50d8225b241bc6050c120d3a419c00504151c8e1d287229053257c33c83dd00f20e52413c3dd072d20761fb86e48f0302043c046798cf2257a032c0650481181e0468606849f257c0a587488493093c124896a902b02343c3480b842608fa404c2970d59201e1258143047d1f364ab8319130a05423cfc95b065a256400087df0fae14c44ae895911fa1f3437c879f08f5201644588a9110d200e64a84a9192d20064ab83eb00a20c3a3fac7f50a511ffe2b685288ffb14bc0a747f18fe2257a3fac14d0ad215b44a9895f07d60e2a3f8c3eb06dd1e2e12680810f151af65fc829717ed09fe35e827f07de2dca13fc27f17150fbe5be8b7f16d626bc5b443ed87de0fb44ab88b112bd1fb62e986348fd7133447e83428143086c050821c8fc71da419089568d6307c41ba86b08fb7021c148821b0fb326c410c45d98e72176439e47d58fbe1fa439580e1067d0b7616e82cc86df257c228836e8c2b2034459888d110d18064b082ff0c2905f60be86008fa71d4c00647d192a605cc13e47cf83a207344b547cd902e0fdc4784085840e126404280ab80be018c02c80aa8f8b1bb42a445fd83de17f23e1ccef19e2139c669857e8c07254430185570a311f0618782b5856a256a3dec0870435162e22384768b0f162c2c38bcd179e2f145dc89b68f6b257447f849e8f670a142dfc1fd050107a624f81e90a4d16f664a877b192d0be617c85be85cf0be42de42bd857a0b9a158c2b117151af613f8b8c8b7f1af42df42ef8d7a3512174c2e90c8e0bbc63e46ab85d231e21f9c2e918ed0bde68282f687df0fb44af88b307e6254a1f6c3ed12ae23141f7453d804214f2344c1030ea60352318c1310c6107ae22881ea8c83246448a86410d5519c634489608c0302bc33845f7902218020b6c16d0bed0c564b088fd101e23a2139c95f08a20c52006c00d04e51e56180879482e3012c0b845f586ea17d234ec69d12a50e364af80bf01ce0e322a7c62b0a9e166429446198c322dfa2b8c4f10ae11ec610b81fa8f5f245428340f7854e03da3d6c6f9111a1cd23d5c9190a091ea61b9837503f51e9e31784ba8f432584257842c8f3323f44b043d587aa255a1f8c3f112b51e5e48a895e8f2b0dcc33047939a060bda3c8c04f005d1e3e40b88fd0a0d157e2a985288a97157c2a5478b83fa0a1410f478981f6260c07e466d898e133a2a0c5410b7905c605781710cd9135e17684d708fa19545b4477d8efa256c27389588f0f03ec4c280fe80b3016402d821e8f0b203445884968d7f33bc22ec6bf19fe11722ffc0210032126404685fe891b2df42468b7e8f072df40f08b7e88b3014422c406380c601ac10f405f80be019410f460780420064151849a84e3181c13846398c7218dc10047818042007c00c84990a791df6673835919d1144e48485128ef332541948c968eeb325c64a83250ee70e3c4ab4771992a26fc64b43298ed20ca44ab45838b060bc23b7c5930d961ab207bc05101ed1db6298852f08fd1dae07282068ecb2f045eb46cf95a21b3a3b1c9dd07611d863eb89dc8ebb09b42a4453d866a14f224cc24b09311d6e1c580c307251d664ae8557093d1d5e100852e820b041408382d5066912fe0f784b085cb245425f42b585ca0ad23aac5cb0ea702b405781fa8ea31af46a146bb8d76226c28945d58fbe1754395474b810e129a3a4c95f07be0e2a3a2c95f07be0e4a1d2c3a510c6257a39dc5310a5e080239bc08701121732399c0f5132a03da397c0910a1d17d60c085f48e571fa43ef83428e531fdc2874727923223c21a3c959068e262c1a0443980a210e220ec41d12b9011e02384608e4b257447e880f08391c8e33b8003040d1c8602382068e3f18bc48188f08deb1bd44a9441d8a8e279428a4147828e0e2a1fcc41d0a62085c297820112ba1bbc31883f912b51c76383854887f3173c38383f912ad1c2647f88f0883b107420787088e37207c2f747138e0e1c4a366c6cd0d5a18ec11fc243132208fa01cc0390df51c6636683688e2f254c0e18983038914ce29981030d4d1c56095829104351c2629882170a5e08044ad895d0ba617bc383870912be05241c547138e120e2a332c8b30cc91c4614b821a8e1f00dc1f344bd8fee12f2386c7070e120e52339c95d0402174c339470184020d5c38385488dff148c299803c8df7148c299810301ad1bd602286f3855209f2374c5fb0d591b9e4ab8151130a0c62372c80f122a23c2371c6cb06d11b862d5895283471cf40ab81a28dbf1be4446873d0c42068e0d1820a83d72584357850483c72df45bf81e303d6081a36ec21b012a087a36cc105020e25aa36ac9510ab6223c28b435f86be1f5a172c70d05ca255a367c10905b11b3613b86cb04851b1e220833e8d8b1fa41b287d68d87254c0a081cb038518c62e985ee8b77107c2a4430592ae22b43b28304850f13bc5b5895312a22d5c32a828716e62e1a2a0c5410b750bc6318854105e111762a0845c89e313bc27844e18c8e1382173c64705cd0ba632382e88b1f191c2c742b189de0ac22c2c4ef050d0b4602984ef05a109fe277827e85a7014c32384ef05a6335a15bc4ef0c8e014c15b44dd89de014c26e42bb80a613bc32382bb195d159e02984ef0acd137e277805309bd))) (q (q (ReplayFast.packedGroup 6 0xfdc36786af0e251e3e3c78960928725ac124828d043d250604b8218901309dc404493187f213da3bdc2a906ed10be29687df06521cf445586310fe61fe43bd842f0649140640d88190e7512a63ef895b0e7a1f5c1b286310e8614042544769831224c218dc30f06361da431e488b80f2026c38b425f8d6e1c42079c88b0db203cc068425b84be096c10343298fbe1f5a0b6c1ff02d90c960288329064a222a49fc5490e7524f60eb869c927715b448b48618102035a2abc5310a5e05e2064c95d0aae218429340a9815203240a840ab810202aa3a1c2b50e860c3a49cc1ff040613da3b2c451029608ea0c7c451031d0af65d58765057917f603885fc926b1f7c45547b388de02c43d9484d926a213249bc4f701ba238a49ac0a901920c6a40ac101102924ce05480c90f9924c60c081fa8f67061415387b290df2234406886e925f277c356492d97ae0b0a495c063040d213e568884e9253328c2b3491f8df21cd23a1c7430e791b5e4ab8c7f071e21e216bc0bd046a200a004c7f9123e1b5c00442c985ae0b22493c77d0b0524960b181a308f5247667782f692371aac6464579806a06ba2aec579100510f6104855c85330a6421e44fb8f7213ea31ac5a90c6923d621f88f482f317c42f78200825705e409549178a6214bc39d85f10de31bc438e454592be24542a24911938a10b2483c0eb09c92406651887291f733442bf48f78882021c10f48f588761b62476cd3b0b8d23ae41f883d0e0e1642465c7f70dc521c61ad86a6908b2e8c5d585731195079e5be81e716fd1f4e5d184dd10a609423aec7df108a275c2a1466f85520cea2c7c9190cdd004e00980150fa511de09181310eb90ba623b82e885270a4c17443fb88ee163a16bc3fb05ad159e438856690eb21c4665487390e23322158c2b110e909fe13f887485872fc4161485f971221ca33bc67712b1214610288508c6f217c4b046318fee255c1b28051062514ce29185328a7b007c29e4591824618c22a5c5910a9515b631b88130ada17ca42ec06b10b923a601a8103039e0114034488b8db2222c4b540478206011a473c4410fb5238e101807b0435237603d855c8db703743b342db99e6334466f42cd85b60b322fec33501f1015603f805487ff1b6c1ff416f82de17f246cc23b00b6090a46bcbd70aed23566688cda91a70fdc41f476792ba223437c849e8ebf1fdc3b044c98ece13243af48d188fa15ca467c7df0fad09d613a827b0475221644288b4850f0a1c4394877994221da442c88d0b6622122bcc237017913862bc84e081eb0aa407a428f839a0a3a466c2ef1aa915e642a8578919709445eb48c98846101410d48c5806607ea442c4c71109230e01a81b491832fbc161476b9aba0e946af404180821daa45ecb8710e522d64408a0b10f922ce64f8876915f139423e48ad83fe080c0fd48ab86ca1f5a454c0370e6908f64d8823c914f08744cf821e914b11f45d6485588fa15d22bec8550af9228e63a8c889143336c44ecc9f10ee331228ac6f90a29226e6a88cc51a7e226666d86be857b2fac15e489788fa2eb45e0489392a2073c01d81ae85e7203417944df89be138233bc6f911fa058a29acd5d0cee357a147c28f0a69222e14f80f8911302c414284fe91070cd43c3487b92ba1be4446890d093d0ade63582b690f315ec2be48598dda1c72426c33508c11af631d876e8d630234103468b8ad214a22cbc9510b2e223c301450192b61ee428044d796d2254c27584d68cff0bec33f464780ce081a277c88d110d135e23e867b05e104ae09586b089131abc228850684bb2f3412e8bce886b08d410542bb80620aea17ac48908690bc642c884d09ad014e655884d10b21af4178864700a613bc17a8cfc8b4f2164426868a8afb32ac2be45679956169a22fccab08bd0b4642682d085a732ac42688590d7a0b4a26ec84d10b21372275c84d0acd137e426885909bd0bb642682ec81d72134075447d90b211f221cc85909d5002e42c800b17422ed21fdc43907f510d621c843490ef32ac659487590b22e7a439c859173921c66558cb488b716ac446881708b521be0a788868a8b1c2c2a242bb807e00ba15bc8591956213415b857d0b5e0aea33fc43908e619fa33bc3a5046a19da420c869108121b6447859f10fd21a647e808712b115de2bb82bc81c7038c19e4867912621fa3d3c96111fe1e9a432c88d102e21fa42fc505141a142a42ec0ed013a081a42dc81705e51dc637c88448b5f31fc3b88c808873256c21c895f1b3e248c6d044399b3e115c6d042618872255a12ec26104ba081a0bac5af02ea254a42ccb9303ee2e52354cbb9178a1aa242bc7511aa921562bd88538af21382428c2a302f60a24058846f0501213e4268ae502120bb2367c5490401091624c824485b3213416c86ce909b2aec059484987e6323228ac95d111a145229fc62b0c5a080216cc2d901d614fc572484592b21f7c23d48438206172a3a4c2bd17ae2faa2c6c099040d0af635e82bc89c31af427042c38d7a0b0a23bc6bd0b190a4e35e8292856f1af415b42bb8d7a0aea21ec43d08ed172e01a85ca8c9b15b40a685690e92254a2fec2830bf913a640d855e88532f6c21484e90c99210626688ff04350e961d28681040d186e5be861b16fd1c8e34087228dc71f7c3eb46238c461b8a05ecc95192e) (ReplayFast.packedGroup 6 0x4a15fc70312b5019e03387df0762256a033c95b084210142994061884210144e3832900c2019c15f895b0a6725641d887e9010e0cfa15fc62f002e00544ab84f70cc2256c4af895d04a723fc372412f857e23c2033c0610c5e0ca44ac800108421014207846308d2271c20f80a3059e257447f80670652021c4ac4067825e1d0c19b80670a6614ba097c635003e14c429180b30e7614bc2a388210aa60cd4353833706b6256c372895f025e094c1ce463592ae257416780a3000223fc31785310e7614bc410855312b620744148679040e053431a848480cf019c4ad876301661a9a299c33712ba23fc051841f0c5e0004298873b0a8e174c2a98533074a04bc40e895a80c30ca44ac8087065210842028423138e229c03088a712b20b3c12686d680c30cfc03086a9002e00544ab84f7059a1b5a242c95302e60f94242474392b61cac1d847258fce1c16148803507091b5e29180b305221b7435c82068d531fa41d8895a8d0f148c05986868a8f2574298873b0a5e174c2a98546825f123c0978953029a18d2194c95b0d5202940518405081e108c2318469138e232c4ab832911d62572194c95f0cf20f7437383951196257c05280a30dae20041b283288daf0294465895707ba24cc000873b021a053441e89530b4a2574297873b0a621fb42b2819304d1094e129853c8ad715ac31a46b585221264055812d09211aa64ae8421138e256c00b8015119623ac4ab895f09ee1982280c50112c11a064a983e500a20512337c6f90cbb223439a461f941e21fa088c08306b60444066442997561aa45e38428868305342b7823a80c301ac03083408a2b14544ae428f851e25422bbc88f10fd082610488dc81eb023c07a454d95ca0424275431798d61b5a188c957062226f418b41e392a2101c2c981e30d8220e20f1c9510b26101c2a641d78e0a17ba0e0cb7d16fe078c4a884f512a607040eb456180de024c38b45138ea61b140288460896f258448a850a890b073c024848482c32b4457281090fa5057e3f08512800f057c0b0800688fb0b642788b73117a139423e8845174613741288576831b0634444402b92be0f74414839506320c3c01580e70155107617d88ed1ac50c8625b84c4834b227c48f407980f214bc29881a512be25742b0895a80f3197403c41a586e20c844ad407980f2253c1f2895f06ca0144298852f0fbe25741db88fd0df2227c2e9861f0e7610743ac863d0e3606941058747056a08d418881b102821a041c840798cba01e2192c325062119764ae895b0ac303244a783650a5a014448b8217055213dc04787328aab040419a81b105be0c4203cc0c9060202cc2968961129e0d944af805107ca052c2308047055209cc228875b02021ccc03c82068a0311441c144a985be0e5203cc08f0ed201e2130c96111fa0982244c0dd0fb109862e984ba813703e404d8334818f031c1d741b18656197205fc7df0361026e05f826080f3026c03c81c889070c4c05fc0bf061d114e320895a885f0ad43a7830e875f02bc017433b827e24f2191c9610976141c0fb8640862b0cd406842e587ee12ea162c45f0b6907764568600819303244b083b712ba23f444f86f907ca256c3ef82af00a207741be8947097507764ae896111fa0b941f281dd056a1c6c39d41dd92be258412785550912141432285d28327126419182488193064c4ad895d0fbe11a44e38463119614b416281dd113e1be415783e5016614bc2f880c90629077615481f500a20f944af836f05c20b7c0a5866f031e1da424c81c9077207741d7836104910b164ad895d1276257428082c4863705cc2f681c8858f05f40fd42c592ba227c0c987df0df20abc4ad852f0166257c02883e5058a0d9419442c58e861f1439d86390bf615442f9849f029a2424231846f08d20f941e4842f058e1ad4356419392ba227c37c87df055e064c1f2895d113e0b141bf83810ea60dc44af837d0df20324296831b0629064e4b088fd03260df425d86450642256a0c9c95b12ba227c3ef86f9055e064c4af83e502962512190c7df12ba1be44a587d68637256c49d42c587ca257437c82c50a5a1f7c44f895b063625744ad893a8637140431080b3064203241a4431592b61f7c37c862106920c82162c95f07ca256c18d895b12ba0b1447e863b0b1d0b164af805112ba14044ae889f0fbe1be415783e5062a0ca41b287430f8a24fc31c85510be60b142b0843308a612a218dc36f03ea0aa40a582e105be0cec0c7876909320ca41dc8630862b02cc3ef889f0df20f94101832906ca0c6c48f82e1006e2554456419392c2257437c8193062a1c94407884b0f8a0fda190c95b055201440fa87d70e7a0d9431887430e6611841908091066a120c229849c92c71adc2ad851892ab1da401747b7920a1edc3b8414585520512227c44f06c61202378c8110de1253e3ef87d68fb30a5c3ec41a38df223f448f81a30966174c3ac454d8d8215324a6c2df040d252e4b0895d076e23f42e986cf0f4a141a055c4990156081a1dbc95d113e154441083b68917122c15447ab92c218ec3d543a392be052c3a2404f8ed207ec027837683af075c1034117822e081a1cec3a3073a25aa4a4c45d114233ba3ecc7d90e21251e32283f7126a174c3a185ee85cb0b944b0494592c223f43ef85dd055e19c440b86430c8a)) (q (ReplayFast.packedGroup 6 0xf9a036c0870071009619a895b0fee0d7c3a981fb01aa034c0128031052e081c02e83590a5e03fc1f882770e061ba201dc00f0846108446e808712b6101401d87d507f20ec4062403b802a148c01d80b30846108446e808700c2103c05f833512a203540698037052e084c11f806d03f600c410388910bfe02a2062c4f7018102fe211840f002a00ec21088dd01660cd429680bf0a5a1b1402340bf893208fc03681fb009a1b1423040a987ce254a01dc95b001e1084043840500760cfc3f483b100c2254405b80c70a5a02a41b287d6816f246431d83ed07ca0f744a9895f0b2615bc23885248153021c2108405015203041fc84f7087902a6059846f00c225442028423066a02a44a986bd0c460a5c0318207008d02a6059805108c100ee237863b018e148c043895b0a5a01844a8840f08c611a44e3841f01c20cdc05f8335015214c4059852f0f96034c05b828d0d7a254c028803b04ee1ab42cc85fb0d9e1c04389870d12be08c407e895d01de227c1ce85268077254c02880e1066a0cdc05980d5083e256c48c863b0f0e024402e850f040e0ad401e803b08220f142d087cd0fea25742e7873a815301844a8895b083e02fc00a840f138e02a406287528153148c06380e1066a11bc030895112b6107c05f8337010e14b400780d3052e1af44a988ab0fae1e2402e80a8818f021c4ad852d001e00542108405068e0d0c3f483b112ae1fa4210842311ba0fe427b81fb0ea601343eb8365109a11841dd80c6818b107c4a8821700da2244157852f0e761c4c36740a992b60ec44ab806112a2108420283f9015213dc21e40a992ae02a4060872081530d944ab841f01520c4c103832b0c7902fe31d83e507ba254c4af85930a4a1a2c29881310e01029625e895a808707ec3b48042807f0cd41fc820703f600fc23040398b2601bc04a86cd052e1adc10f402b8032017424d400f802a00e417e862f010e048c05289570c8619142108405081e108c4e382e3001e02bc181804d0fbe02fc49a86ed0f8a1f5c23082b5085e00ac1dd80c5075d0bf601c86430e750b8e210842311ba07ec1fc40a5814a0fdc298403980721f7c3e287d712b61e9447888fd12b9029602085490f1a0ec44ad40418e06256a015c957087a256c27b8701005500e639d8061076e254200ac06112a2000400a83b70e750056000806112a21084202840f084611bc2318469138e127c46f8015059e028c052895d113e00e4020869b12ba254444f80a3059e000443486910a2e14c4297873b006e1fb43fa814d047e126410986fa8083255c4348743066e1a6c29880b30a5e1cec34887ed0a2e0534326880b05f900e647f8523016614bc2fd88690d5a0a5c36e84b1010a00b437d835b066e00ec4a1874307aa1f3200ac49f11be005c000801500c225442108405084611bc4e384fb09ee1984166895f0072271c00a801709f613dc210866112be0b8c24f88df11b600040308951080a103c211804112be237c2c983390e7501062cf834712a60f9413b895b0a5a0144059873b0a521ffc0a682430d3a205402040398a6214bc39d85fb0ad614a43568953029a0a5c35b808700a20aa436e808500721a72020c4d5012a0104318850e89f713ec4ab45258d1614c43ab44fb8842101427d8087067d127e0308951093e00042108405107a23c44ad891512be1e544ab87f706be17aa253c017002a13dc25344fb8fd20ec44ad44a78cc21e5c4ad449f883e127c44f895c863b0a5c10f406180c22572072c0730e2d0306499834701ca03043e64249863a0922104c0890db9019e043871500e90186033806108421014211820900ce018421084050846129c03380870522108c202871511ee0184210806b0dae256c3ea83b112ae01d4009808e894f256c043872b0e2a0ec44ab80750026023a104c959094e022438a895b0fbe0ec44ab820900e9122e2bc820688ef0a443de406780ce256a1c5c9530bda081c0a08716860b14c4297812e858f156c3da412f86ae158c1004067858e255c033841f00c2108c298812f12a605cc4658959060a2572194c0830d4d0c1629789530c5e14cc2e7848b06521cec02587b0825f04bc23782c712ae14c4033841f0c5e0ec43f287dd0a5e0c142d286ad0d66257429985d30aa60f8444a87b4860b255c20f873b0b9e2572097c2c712ae019c20f83b10fca1f7418286d30d9227d4317812f0aca2572182c73b0b9e2572097c5e702d20c141f0812e858f018421182c712b20ca403a83f8858f271c033895b083e0184210840f0846240c163895f07ba14c4059852f07160184033895b058e257c20f842108ee240c21e808900fa173223bc07502910e2e1c9838b056a11dc03b87df09f6257438d87230a8d11de03a821708ee0802163c9150e3e20b4415873a80eb13dc163406780ea164403a806712ae14ec29245918fbe256229dc7e9084210143ef833f00fa24c2292c06712ae01d43f48061084210143ef833f00fa0fe41634077811601da03ac95d00ce255c292817d00c201d40fd82170e7614bc298862f0a6616444ad87a50fad01d605984210846023c03a45258166019c4ab842108461f5c4ad852500ce255c1818061011e07ec1fc45258a4a14bc298862f042e1cec4ae85910f4a14ca292c4f7002614ec4ac8089120614944ae453391fe174c4784329811e) (q (ReplayFast.packedGroup 6 0x2564043852f0a62003c4a98405084609a405f85d312b900ee0308951001e254c35b89590a5e14c42c9895d0ba6156c01d404180c22544000873b12ba010423c401592b211bc29180b300c2254400789530b261084202840f0846040404185c906860a5c035805d0d7a090400a8269017e09dc47286ac80db232c4ad400f80c22544007895900f2255c465895a808725643ef895d11fa227c3b886770345003e007842100fa10f2020c16902ca004a007c3f9010e0104021846f00c225442028423018e14c406e800f0a5e09b2021c95b081e108c064806d12ae01844a880410a4614b405980390a620aa4202842107ca01c427b80c100a2103c4e381e5066a081c01f83f70e76010c07482b50146129c03f40e9849e0db42a8895c81930aa424e406d808201b4298852f0ba62572036c46f00c2254429180c900e21084202840f0846271c00980dd018e256c15487f707620d7c395833f083e01b43fb88bf0e16245418284c9014a190c2a5848680db257c1278273031e1d94051809d00b601b2064c06112a21014207842308de0f7c0dc81bb12be0324415882d0e75032600980dd018e08ec4ad80910fee0ff2038c06112a201e437189570fee256a020c04100262574410881f0e7501064ae852f0a5a14c406e807100c22544202840f0846118c23489c70aa2156c2e980f90e76021c000871b0ed20104064407180c225441b280710dc62564074883100e103a6009855112b901c639d882f0e7600043b4893512b21b14030895108421014207842308c611a44e38013010e257403880dd0686156c38d895701de087405082b509ee0f9408a86e712b625ac086870c80ff1cbc07f4071880a004c06e8087084601844a8895d0ab6028410e85510842103c2318469138e148c07883650d8a1b8c2978343067e14c4059873b09a2107c09780010e3601fc0fd82b500e2123c07480fb10b903c6009806112a225742a880f1009607ec000873a81e32574296840500260374043842300c225442ad8551081e118c23489c7019203c439d40fb8062034207cc01300c225442a8873b01e303e438d40c9843a14c429780c90e7503963fb83b10e06100c2a440b78fee0f2a054ccf108b9004e043801280ff01042dd4013884610140308951001e097c4ae806112a2070c4a9800f08421014207842308de004c08080a900d6016c395852d016622ac3c440138386254c0078405084601fc0308951007616642ce889f002623fc2978672802714bc202800f084602841fc806112a200ec2ce85a1113e070c4a985230842103c2318469138e17ec000871b0ea6010429680b701f203c407486c5115624d4009834301aa1f540fd811501de00dc018896b0a36081c1eb81e101c902de03880c880ff087403f80b681f301042078423138e0afc15a895707ca0c3c27b801312b608c4389407192a61b14455872b0faa0454077896b07ae0dac03886ff040d032638d82b500021d4c4a980f90192008c0de895f020a123a064c0f90206254c2fe825b07ae1b62020c0510082255a01dc06112a2227c28b84b30076237c32286430ce500ee291806112a2227c28b8037001e1014207842308de24bc35680b304ee032408080d50152016c01d80fa819311bc3568277016624bc03081c312a6148c0078421080a103c211846308d2271c1fc82e304ee14bc4a8889f0a2e12cc01b85190192254c38d82b5042a027404c8073091e1a740eb8278819314bc3f6814d04ee254c21e824b12b6079406483b106be1f5418a42e3843a01fc320895a81530874054807e842b1c6c15a8001037a257c247810501aa1fa428987d712ae1fdc4ad41bd8dde04cc380895a8193254c4ab84f701920f9402880c1037a06fa0f2c3650fee255c27b83e500a2026a0e1c523001e01844a88421080a108c2378593017e10f4126895d113e070c4a8889f0b2618bc35b826506d223fc03f853101661464369852f0ba21fb4377884703ca101c10a87dd0bb207543eb41c38e22092c296851907ce12cc07e83f70d5a14bc2e887ec81fb0fe403089510842101400086ef0e3600fc0fd82b5040e1f5445587d70c7a1cfc3f18957009a0c4201fc01d07f200043a981fb007e00c43628688818f188c38886bc818b0ec406040bf801e1014211821d017e11bc0308951001e108c202821d081e18bc2988719029a14bc2a788db12ba227c33940bf80fe257205bc2a908a502a6012895312b60aa43204095849601b203fc62f0e1101b621e8343067e07ec070820700621a2201dc36506bd00e61548814804b023400ac6b70c5e1af41b482770481003e00a806112a21014207842308de271c4ad800f00de0254049823f12ba18ec39388ff00da254c012806f012a08fc4ae809700da254c3a2856d0c761c9c0498129007614c44ae806f012a08fc04b821100fe00e44a987450e1615b40bc403b83f6012c3b481c307da0f7c18288350a8900964ab80b700a215840df87690b4209dc03f831d0d59003e4ad852d001e0054030895108421014211846f0a46021c0638025077a00ea012c9570fee14c41af833f01c202a431d891907f21d4c0128211002601dc04882070a22143c0018703090e08042fd863e81530cd44ab895b0fee0d7c043806112a21084207842307f223743a981fb01aa034c01b8031052e081c2ff89531122) (ReplayFast.packedGroup 6 0xa202ac0bb00a90f1615183dd06c61154279426786e2099a1dfc3a918d60fca1ddc31f04910ee64a98b6909ea0db21dbc42911810eb644686ef0e690dbe171840f0a1509ce21889c7070505660ac8738807f00fc2ba406d80da254a0ebc5ab0c29030e0eb81648053254c4af827306de030c014437b92b61c2c394416d86f605b21d4c5950b3616bc646439d80a20f94187439185b213921c6c95302961bca1b6cb7311790dae1be887f110e0dc43474369901e12da1acc96b0752218c1ce895e854b02243a5429d853a0a944b541ed83da182c4a843578dfa1bac3674347978a2f6a18ac961040a099a0e5c8fd0c9505c630d8170837f1334434833e831f257447e8514827f2234443406d827e072c0df4029829600a40c7876500b601b2183c95705c22002133c96108a2099a166c2cf0599074e0e9861712a10c1600a820081ef0df41d6886680b3016402f80f685fb087c11184cd0db50b1e4ab8c81017a168a160c9610c8612da144c88d01f903c62af841301e103960728960834f22440d3427b92a21adc331427592ae081c0d882df09550416082839b07421b62137c303079908c62ad831c838f27c428d404b92a6062402582c083330d740cc41a5896606920e2c82510b106fe4a981c5130e071a0ddc1f50921069e2cf80fc82e3196421a81c0816f02dc4ab416f898e125a072c81702dd000e27e800302c901b60dd8141040d00ae3fb88ce802714c4428896104de257c4ad823100d2254c35080b30d4605ec00989570a5e148c3fb835f051225740df81710ba601b425d8087111207bc1b38379060a210425f846708da0394015810501ba04540d386d90fda14dc0a6838c82e305c44b042278ba61e9a009c52d051209d41e0885112c20a2413a852f04f611b423380b3054609bc4af83dd04621a844ae85d30f4e06fc25d806d099a21a40428013114e1d6c113878684eb02cc0bd84fe84df09bc4b0885084df21444ad86a1104612da062c8bb018908c629180b30512040c2e541718ba605be47f84ba818b131c27740a7913e0b1a034c1ef12ba05ec18a895f054205bc03485310a5e029c1a389610d4209842e9850b12b2021c4b0895f02960f7c171895b0c8212ec24c84cd0eb61f541df80c482df02cc2f040a7814e2572034c1cf008a040c01a83b900d1029e1a38961062a257c0a583df0d4202cc31b82e302de09bc29785310a46174c13087a70976256403684cd0462210c05582fd077e029c0b881fb011e0c1c13a416f816605ba1a3c0b308de178218ac34708de02cc0bd82a706290ace27b82b2868f1a8429789610a620d5c25b895a86771f7c48f423d847a08ea163c2c712b90ce622e833791f633c2195c961122210c2194c7610fae02cc3f48304863b25442fd8516862b0a0c2df40ff84ae03fa189c2a900a20722188c451037d0c1619a8329040d0bf64af814b0eb611440df895c85ef05cc335403f85b200fa178c1ef050a1a12172c5a705e22542171c45712be248c4ad42b185622df413f858516ae2d544d68b7e857300dc15c42dd8aaa255a0dfc1bf12c10b4e090856a809f013c4a942c18ef6254a00ac811002905160a28952857f0cec4a9429986ba0a6214fc77112b109e61f688c684cf2584225842a84bf23bc4b0407d865e01f201dc5a5007501de0568076849f1edc4ac424b83e623720bec30302f905960b28ce6848f1ebc4b04241803a00640e0423f8046007c0e04237806e033a118c4cd11fe21a438a4221916221ba10ac75d12b107ae40b806083cb205c3d341ab835625420f0c2f719de33c42738cbd0afd075e11b84fc83872414484896c807f135c01f41bf8d5e07ac506850a837b0b944b041bb838a00a42c641b99ac2363c33f41a392be0e544d3839083330f442c5416992ba205c03f416599d21df4133412f82e6254208ac19b0332033a086c1010b91042e16782dc81ff0a7c08582c0817f02fc4af405d80d601741234029838a00a413e40fd8c3e220207cc9a9037d03c60a6827c819303244b040ef83ee18bc25a40e9902e21b2065c96101931eac506868c818f174c4b0407d80fa10f205fc2df0fe1028e2cf84a0812b15441b6407f899a1104286406d83de0a0c1104061911a133a01fcb6912a625445aa84f5115d00ae1e983db0db10096142844103fa1ef200ac6ef0e39004e19a81050951003e1fc8025002a255c1ee895f0776108c007862f0842237427b864311ca1014291873b000207ec02683af002621644ad401392b2021c00980dd04d2232412680cb0129009600a89570846003c21088dd09ee190c47284050a4614b439d800103f601340158957000207ec02684f7004a0302015c423001e18bc21088dd11ca0054202802512b2021c0098269049a00fa012c9350f821f12007c5310a5e11bc0308951001e254c2c98405081e108c0368019003e0084015824d004900ae01586bd052e02aa015c021003e00643c080ab101200aa029c2d30b06014c038c4e7197901b64ad806112a2148c2968421080a108c46e895d0ba601b4043801301ba15442ad821d0402092c07e406d92ba174c4ac88fd11e20edc3b882010f461c6a020c499040e1244037823e807f092c01f84988077190c19c401592b601b44ac8015010e00ea00ac06d12b2148c3fb835f002a0fe42108405010e01c4020809480e3))))) (q (q (q (ReplayFast.packedGroup 6 0x256c0a680150a7e0aa42cf8095017601e44ac86d5006e039403e8681031212bc27b81fb05fe0b34078873a82d713ec297414d92a21adc2ad831d0b3e025405d807912b20f5c07240bb8b3e256c07286b712ae232c3c2852f025225644af816f0c5613a41b888b7017605ac4ab87850cbe060c295852d029902ee35680bb09e60c520a6c4db07fd026e1b287f7013504a6314820081e3014415f80b307ca1394078814d030a04a44978039040d0626028818906060eba1ebc95f00961a0403e81ad92be06b41eb81fa816f16a42f185e5016d153e09a80c284fb002c13e454b95a215322a3c10915ca153424e44ab8956214a1e8c95d09f2256437c890d0fbe2234263817e85330f4414c45378cb2186c29b44939032124a29dc88d090104f663f8957123614ea09bc023004202f209ac135026e200a09dc13b027a200a2a2c019003602f229dc38f120103964b0862f01c914de41981c086ff1f941bf452587be05cc0e4451f916221ba281c7df08f50dee490850306f5146e4b687dd0fad145646884a08a270fe4662449f96e6127a288c62f12c113565dc84d48a1f0a84140c0b10501094e317825289ff32f448044fd9166115a27dc88d098e21fa279c8ff0b1d13c648d8470889731cc22544d5914a1352277c8a511a112a61a981c088f32eac23c444b889612a2272c8130abd138e3f487d680bb01743c044e18b560312229c49908a50b4e1f683dd05a5135e5dc825109c111c63418470857b094415e44d597821286128874888bb2e8c2504337866e11721afc7f706bd0c86226844912d509c64a8889f0c0609c4190820a89a3040443044cf810e1b1a113c22712c1132606b805b006e247a22cc5b110fd0b4e1f586e110f9049e05884588243049c09085f105a510ee100814f0ffd019613b86cb00ca1e1a208cc7509c50cde208833687fb112421d83fc898702744a044bd90f21f242ae44b78dde173a259c6b1048902f605e877289630b641dc8b5688ef2da423b44ab82e22152254c90108e216bc644446b92ba191434f853104da223443f43ef8aee25721c8c29101462542056c08f00a20cd4056846a871b164c2d0838c85b30b6445e885f07de0e42253c85303822152250c8d10e92094224fc8bd0cce03aa24ec8550cce0f4a1b9c37305c219e20d1c95f07ba068a118c951113e08c224dc2ff090d0c9e4b189508327064c1938498849323041df41938492064a247c95709ee130c0fd431592c211bc18a448788a207d42014231896608c2240c6f90fbe1cf218dc3df063511e65e0892c81d703ac45e885f07de241a23bc25b16e6217c1dc8b57120d0c7e1db88a516ae13d418f8b54852710e414940f1902603c2168c25b05a111c6652887288af329443a4455994a159a1d4c6ab0751112e3558c8e87e70fcc1d442c397b20b0a158c2b1175d10be1588bb080170ac4005427f84fe2eba215c27f00150b96172857287a70b942ba43b785ca2eb216cc2d90ae10e2e16c84f081d703ac2b8435786ae0802169c13305a504960c0812487030f4c4a9436986d225820dfc8fd037d0dfe48586ba814f029c4ae4199852a06620f2c1e512c10d1e1c5895284e709cc4b0423192a21adc11842938b0e0edc14942b3912221fa13ecbb904a2162212dc0eb09e1071e5dc8251068d05561588ba300162ebc2c3412f838e2542086c079025d025641d895080b7176c069403b92ba05544ab842f0856256c01d84f7042e115201dc42f089625744ad883f12b205544ab852d06fe1b94266842b0166115410b803b101e255c008817d111a115c4a8403b85fe07ec16681f512b6257422a821706fe112c41f89590dca21a426682530a5a148c0aa8957085e003c21580b30076256c4ae845508961b9443484cd0a5a20fc129880f02aa255c217842b0166227c2cc80950aa211e44a9827d029a01441f282a90fa2147c28c8037052e1b7437d80aa8077254414886b908ee229c36b80dd04b6040402d8257021a00ec3c3835b12a60ab425682b286ff112c4ae895b107e256437284cd0a5a094c407815512ae10bc21580b3084e0e041bf84af00ce13dc4a8889f08aa115e2cc80950aa2254c13e851f0ed200dc3c844558e761c1c2ab444b8c861cec4ad87070e36257221ec71d0e7510de3cf879484fb255c10b84f712a60f940288529029a0aa401c812904fa0afc10387690f3e030221ac7310fad0e761ce895682ab05544ae4179810e11042184155901e256c38588b1111a221c0aa85b10a5e05e2217c95d12b610bc00a873a886307fc38a442f8b6221944ae442b80fa25644ad853112ba1bc446940f580a203d2211c34d069e1f5a210c09d092110462c087c283bf23f44ae413981620a8c40a412992a6077c09440bb92a60a841028185017503e64a983eb02960f6c154805101f104a64a982a90c910496094813907020492207c7fb0fad1016010801f066a1d52133c26712c10cde65e8581066d0dde2d0859306ed0c7e32a895282ff05fc492431992ae0c7c18c440388820ff6139800f06e210da0c6c46f03190fe645988770b5e15ea1f4c36307d212021edc95300a20fac1c643d792be0b843f843d58262049c39d41c7838e147a1e9c05108210e2e0b98023003e006c1ef838a879b0a4425a43cb810e12c218ec9510246047c44f84b3063902ee4a9895f07be) (ReplayFast.packedGroup 6 0x34a193c17510c9085604b842083d3021c14a8447043d05be42b83ee818b01b44a980c50b562574030849310361cea062c95b12ba03144ac84f90df2085429886f9119e131c43d879d0aa624fa062c06d12a616ac062411f896e1cea062c06d12a614bc29880c502de2572062c0c5023e05f4272895e818b255c297806d12a614c4062895c82df104c182413f91460fe208fc0a700da254c4a88593027e1adc356862b0c5a25442c9895d06fe047c44f855b04020c9c37786090c0a05bc26388b903d210d209fc95d027e01b40eb895287f331ac1fc444f8d0611521f1c46907c6113a09fc95b12ba01b44a986d30d9227d41bf888d095e257c09f806d12a611640be84e4895f256412784f9084612bc40c8804899f14bc298873b098e1bbc2a444af93ea14c434c873b098e13a42f4888688b322344fa8951023e0c9c2eb816f0a5d10d61a7851a827f25744ab806d12a622ec4fa813f1036206439d43ef899e193c1f743e985560fa21f7c45907dd01c6038895a87df077416443d18166148c353431598d613b213dc3a5040b257c32881a302862532041c0830b92035414b870e802f258403e84af040a11bc0c680170c01054e332876c814f029c0a94265913a144c09b83ee82a725744ac87df07a2054c33741e5920e1282053c0a703ca2572053c0a700da0c544a9895d08e22142053c31512a21adc03689530b2618bc4ad895d0ab6227c08f827b0a321474132890f11c220dc21a80a68a3b14cc297451581ba0f9a18ac31500da254c0eb895c862b01b44a9895f062a16ac4ae80610926206c39d45078b561852282c7f70fbe1f5a18ac96106e20c5205dcae508ee2da44a9854d017619ec44b432b92c211040fe832a845f08bc11486788a031c4c38d42a792ae0e3c65e88a1054d13ce1708074895704dc09d825d095513be44e84d584ba214a269c4b10b8a094c26982c885eb352c466895d1a76125417a44d384620bec69d82ee8017002c217c2d9085d0d2e220816d0695128627784a084bb04dc2a2825c876f18cc16684e709a507861db82cd19b60782061c0530afe090430d80c30b0512a622f82c50896339c674877d09521352276c4110a251396095849a89b7196c459889a89a732f444e4373898e0dca22ccd6105f50dce31c8458863f2e8c18f42d987160b641b9449f88ee096c24f42539ace094a0ffcd6703fd0bee6b382fa899f35940ff44b19a823542156c9290559117e22f82ac88af24a42da445588aa16d21fcc3f908ad12761fc8cc6876f22cc66340918122254a18fc31f076d0c0e00c830288bb0c7c22e443d8eda10f20c9c63903250c6e18d895286a30dc41a8437b893a00fa091c37b12b5047e091811e863f02dc18f40bf816e2dac275831f12a6234433380be801322e400441ad92be012c4a98681035901561978054894f11040fa8501090e0d4223ac51d0a4219b222cc45904010a865be8b7f03ce134a0c8c96111e6243c283409183de0a840a58005048a114c048819088e7258440f825e8547006415140b7816e0dca238c81700c1117622e8655081d11662b484748873258421c850a8877258440b850a826b14d43b581350d2a15f221cca0d0a090ce64ac88fd09d902ee05d8bc080e31afc03883388857206c22c43398b020ce2166c8d505990a2e03c8b5681ff073414580fe883b052c150845111b1103e5d18b55017e1d2412843ff8a8a153a1fac90108e204dc2a2825d0e910a8e15181ef003e008430389a709650fbe0e084de87b335041ec41b99aca06e21eccd4d0b8a35446b382530592107411842e59a820b921ebc32108050eee45d8817111e0fd21dbc4a10a2a19ec05f43af85a2171424a8d4c86e70e2c25842f59aca34fc6a881b985a206e2054c0a91a7e35446b38253059208c417d8d6105de249c3b542d985ea0b621a8c37d07dd0d2e17f832a834b069427d434786960d444b5432982961d6c0e042a7997a256435f80a919ce33a43be857f06a6129c18b427784ee0a9c356406d80da257218dc3eb0d850c0e00f8021065105760ae853685eb199c1b640b781d6199c05b42ef8b8e358a172c2ef1aad0b463a885c2859b338467a42ad99be16e214cc4390b110a2621585868017002c2c342539b1e11ca118cd8f05e907fe6c8847283bb364417a40658da201920c9c47f087506260ee89608307133c4ac411f823e08c2092c3bb032503e6231829881eb0dcc4af40e583fe049205fc2e501770b641db40b785a222f204dc45f0b6d01b6036809b00c2206440d873a8137026c0eb806c813702ec04d895f0296014415480b706e202fc18d816a816f258431788ff09760f64410873a813701b44ad89570a6214bc05b80c480db02ec4ad80f5055202ec4ad8173013602ec0b982a912b60394129896100fa03e4242806d02fa1a0427b8075095e0bfc166820702d503e64ad80e5002a255c2978220813725643ef88cb0a5a255c028806d0d02026a07ac0f501f2257c14480150ff903d64ab852f01ea16c42d9812881eb13ec298409b87ca1f5c059836501ea13dc04d416b8a5a02cc40a40e5817605cc4ad895f029603e41ef83470dea255c3fb80e508a20dc43ad8328829b113415683e881e31f7c20740bb92a21adc2ad831d0b3e025405d85df02de14ba05dc9510d6e156c2cf831d02d6254435b855b063a)) (q (ReplayFast.packedGroup 6 0x31ac15388cd09a60eec5b58052805f0aa44af814b07be01b427b805101ea02ac3b481fb00ea072401789510c1600dc1c6889f098a122409740ab92be03d402740a787ee2582039c28500e5024632d81108087121c0214089852204b407784430fb502164ae814d0dbd018614881730366122a00fc019003e0084055402b85ea257a012cae5021202da002c085004a00ac4a984f512a20a0c5bf8b7d0c26184411f808912ae1f7c4ae87ad0df2223401b873d08ea001401287df010a257437c802b12a6018440d88190f5a2dfc5be860f0c26183430888b912b60d2446787f302b60242002c8b50b5a0ae446780b9098213440ea82eb038206c4002877e8123070c3cd4089804a14144ad4085804a00ac4a984f512a218344ae8085111a1be43ef801312490216015895312ba00945bf8b7d0c1e184c3ef890512121f5c1a7895a80bf1fac07081be804b00944ae802b0a0e254a012c95b12ba256402f80b50112205c015895309ea25440cc817b004a07bc053828316fe2df430786130796021412a80910d41022605a802b08e2254a012c0a712be13d44a88b7d02f2009417f819d032a2574067808908e102d602f80a712b2257c015895309ea25445be896102f2009417f819d032a257410680cf0112254c03084c70a5d0226237837104dd017e053895f0056254c27a8951050625640f38b7f16fa07b44ae80db12ba256404380a712be00ac4a984f512a20a0c0f38b7f16fa07b402f81fd088211c40cc83d706b6022202fc95f00be03244ae405f854625740f780a70056254c27a8951050625641e581e716fe2df40f6805f02f602d433a846d111102d6015895316fe2df40f684f512a225644ae81ef014e0a0c1e5805f12be04ac0cc817b0382021c0f3888908da0a841a38345059e02d412588c501b1036e4b0832b03fa11042378465022e0d6c19080db0705045e4ac8441010e02260c1834301c2018c0e0408589ea25441418b7f16fa07b4150829d08da0a0202fc02b03d6254a02cc0e1030500ae32a895112ba256c30d8b7f16fa074c0158089010e25641a487df094900ae036811712c207f44ae895b050a08fc02f8441005604e432a8951010a257444780590b3e03f209cc95703521fdc058875f065e138c0168182805719544a880850056069c02c402b92b600ac4ab405980b2257c16f865512a2045c4b0859f06a21fc202fc65512b625644a88b7f16fa257430e861900be2424482834f119d017e32a895112b6256430d8b7f16fa074c1a4829f12b90166036811712c219544a8895d111e256c1428b7d16fe187430d81d30c3207040b8813902ba25840fe895b050a133402c88cf00da0a144ad81fd00b2017c4ac84e30ec202cc1b3415d82ba0374012895906920a7a0aec1fd12ba223c4ad8187030a110402c815d07e106160c3895d12b625641a486f707e2142423d87f910d60d320aec1b7033e142202cc06d06ca1fec3fb805912ad04e603681fd12ba1074178878b12be0374266880d0341045e32a8951010a257440b80a28123258421c84bb11f20f82042c085050a07bc0c2408588de0f041de8961010a0a14058895b07621d7c3f486a10a6214bc265826d06fe257c1b78328810b02144ab846d08ce19544a8806d16fe2df40ed8783050a0d844b5807912b2021c25f4085878e255c1ce846f12c2257440b82b516fa2dfc32a89510c3a18644ad8191050a04e4142895b12c219544a884f504820b7c0e08171010a116408b80908273257c48a8247010a23e4010834f02b9045e3fd8138810b01b411f82410f1e10ec338895903ee133404241119746072a066c35b0222045c06641a984ba1ecc4a9828d12ae063400088bb0e76206c24b40cf84ba029c3d98953051a009406781a9006e037444f83e70d2d033e067895706be256a067c087050a02c429180ce851b09744a8801312b2255c465895a830b06142874277806e0cea016c343005a018c352425d8d462234215887f10321cea104c44b1202097446b41cb913a12ac18a416992be352c24a803b02dd05360e5895c80b71fbc02d411b92b2157405e87b902c6150c2668208813f1144403409d813e044c08d896a813303ac31388d707a6148c568409784a22ee45d1825b04fe071c210407f871e2402039c29705221152013c02712a61b2c31d84590b5601cc05380c500fd01ce039881712b901ce31d802712a61b2c1da808708b218ec0b486dd098601bc285803b013101be039806f043101fe29883d50d5a09b4329850c804f01b4013807f012d026621384170ca1025e2cf852f0a6209b4159407f80da18ec22c8951025a14c41ea826d00fe1f6a013c3e500a218ec04384790882003c3d980b3095e148c01d895f02820dc40a68401052e0a54146876f004e105c04c8276804f257c1b8814108820f9407a8745012e02741d0839b020a222c248867501a2009c45644018986100432844af8882254409687da8133024c04c849084ef1c5c34e85a104ed11e64ae80cb12b5100620084170db90dd60498374876b0a141da44599232256a22ac76f12a10ed614b8291076a254221ac7e700b51086075847888271d8427180ce86eb026410c40d9820e0d6c06c417f92b21f7c0bf419988ce06620a3c95f07be0dd40a3417f92ba1be40bf43f992a2224c47443ef80f22da21bfc0810202) (q (ReplayFast.packedGroup 6 0xa4401a80870df500b64ae802d12ae2234215895b0c521cea016c02d009a256c08a895912ba2234297853108560c14336873b12be254c00088ad02c5013602c8065026204cc019820d022a256414880870166148c34380d7009a256c4ae86ef02521b140b84065841a1ff429784fb12b9016608a80c50522256422080870dba07d2016c11512b203142208291010e033c000802d06ea1b74096814d115a05d42cf8058805b14c40678001022a019429880cf022a25640628441010e10342058119114e044c4ad8115018a25644ae8131111a19b44a984fb03321bbc263800102661104148808702f2148c2a4852d02520ad43a980510bb200b41ae86c50649019603288ad12b600cc000811512b20314148808702f2148c3a9804d070a035c362835f02e21bbc4ae4065800204c408a8959018a1104148808702f2086c4ae80dd111a13ec26386ef0332149c03282ff0832256c01985490a461c3420283a480cb0454062895912ba04c4446866d12a613ec0cc86ef000204cc2208291010e05e44ad8523002a04a44af875300a2176401687e90d8a22a40324171800203140bc8753026204cc148843d12be257444688850bb20fb416e414d8dba106c20684c300de19a407e8650819f2574446842b0e75021606780850e75045608a895d111a05340b8895b0996257c215811f07b6255a0cdc74911ae2f8c002885483330fb42d5895307ca0fac4af82f312b9065e2e0879319b61afc0b74195893207a44a140ff92ae0c0418340df80da0aa43ed814b032e066c0e440778f2605ba031c06d041e041c089895d133e05cc20f80ff00c601dc06f888d08d212b43e785d5115206ba0c8c291039e230a0aecd3b02dd003e258800f1a760bbc17d407f89fa01fc32d8cbd00f231fa016c02d067d003e007815d04a5034e14b853901a5063e14d837280c301844a8405f81da017c4b0418388ba060a0c4c2ab07c5061e1db895a81130224160418588520a4c124418396d2254c275831e801f003c164415596d6254c036815482ff2dac4a9806d17460ac2007c231001e07720b7c00f02dd05ee22c896082e30c9c4b0411f823e258200bc00f002d058e007834a82bb003c0ff415b801e129a0a6c47112c104f619c89608273003c0c4412f88a6258208bc4b712c1045623589608223003c1334107801e09ca07dc2a512c103be077896081db21a44b040e990822582071c45b12c1038641e896081bf003c3d040db8e36258206cc00f04d503460078432819f20bc4b040c9903e258205cc91312c102de3228960816b23e44b040ab90422582046c00f085902264168960810b20c44b040838c86258201dc03b12b5003e4ae8817001e256447e805d92ba22340bf403b99a2139c44c400f8076254400780e912b900ee062895d007623f440b88e701ba1d9a01dc0c508820174043803b0086257440b8083010a0cd41e84085810e0222041c00f12ba03a44a840678dba24aa01dc00f010e2574238803b12ba003c432885b09c61ff43a6871a8077254c4ab8051001e257442d83ed102e0e4444688650fd2028c4a88523064e1b14059803b0ffa257c1d686ef063600dc39e806585ba035a02ec95b018a003c043844112ba205c291805d12ae0d7c16580b312a217e421882fe80bb256c20a8425001e257440b847112a62194446867d08561ff4267803b0e26052c4af4059806606d2021c059068500360be875300ea22b40064031820e21c2016c6dd0059003e007895f0075009e5aa8b6908fa148c568400f8a5a009c0218959090e0cbc0fa805d07ba11441b8809f001e13dc0a480b300761d6c33c833506160c24230400f8a46003c1b8805d07ba03140fa804312b2121c3cf8441065e019c4a88891004e027c027845107d2021c4ad80b3007601cc018835f06ba0d6c3628047040a081c1cf82df0632250a018c0c503ea010c4ac848708820174197879f009e019c05980730076009c04f8451010e0dc44ad83dd00ca040c068803103f6085c0a4873b0a022572039c78102020934198826901050196102820701da038a013c52d00ba010c4ac8487065e1e7c02783dd08a20dc4013863b018a07d4039803b016623dc1148225045a1d6c441404f92a61a04154804e808702ac02e808512a201e44a9895b08a203140fa87810f7602cc0468065049a0204298852f04da0bf402183b50666237c1fb86ed0a0502ae02e852d08a20dc401d85310a5e02cc13688cf06ca011c4ae827b031d02160628291025601740be80850f3e10240fd88e312ba037447e88170ecd021602e817d09ca04ac12581df12ba07ec21b841f01561fa423d8163010902ae3ef82a5111a22a4343405d92ba01744ab852f0a6213844a9405d92ae11441b8806d07be052c0fa895b12ba232c291811f07622564059803b042e1fa422082a900ba0e8c3ad849b042a0cd407d820680a701b40fb81f503de26c40f881f312c2032c1b48be312be10e40a58311121e244c08482a9047a3344059852f0a4614b429885d304c20c8c4ac84cd10d223e4017895706be014c036852301660aa40a587db07a2045406f852480a7255c1d887dd071e31fc12880cb17722e8c5728ad1016e189c3a48cfb1a9a25445aa848d109e135c4518cbd071609fc05b842911820a4c3138749075204f422f83b70f260be463f895712c2) (ReplayFast.packedGroup 6 0x148c5688017001200b44ad852d1196255c29880b307ba0dc4062800702fa257437c829103ea0624228812b003e016c03d873709ee07ec27984cd0dce0004068873b0c72118c092804104d2048202dc0c5000e00b4095845112b6232c4ab852d031207d429785310a4602cc1ee83710522257435c84b5040e0b7c2d5805b044a08b4114822f0f0e0d044138015101a0c1407383990c7214a437388f5126d016e228802d031203140fa837112b6257404d821f01ba10fc0208015101a0c1431c868a80132ee4128885100c6189c1bd8be30b4624b40cd800910a60244045811910f21e4c19b82f900b6160c668857e80b70b940338d4d00b5019e0eb895c80830f7433c8395046608e40828786803f25740628081049a007c29e84cd0081018e06281f512ba1be43ef8291026e1514033811b09321334040853d00831eec14f401782122b94176854d07de2d5a004c84917460fd41048be300d200fa003c52d005a001c03e80110082005c0048c8112ba14bc29884e080832f8c5aa8ae501d6254427a80c517461284291884e802f005c297895d008214c42704041800e257c020895712be00b4228837112ba085c0a48679056a133a020c02d12ae07d42288403065a044403e84f709361d4c1e482ba802f075c4ae4009819a018c635865b002e32f4020889d19f6256c003802d018a33445d18b550b0a09fc57280eb085201f40088be31182112c023879305120fec1f980e905f204240fa852f12ba254444f859309ea148c56881d712be35341b5853108a2044400484c7031e0ef426e85ef16d2052c3894063805a03140038cd118d6196c00b8cbd0082227466d8cfb12b62e8c5aa858504fe2b94075842900fa00445f188c10896011c3c9828907f60fcc07482f903ea027c0b286bf018a07d40168451080611044ae8951113e148c0eb8d4d0166233403985c50ed60572020c007005a0314043844103ea14bc4ae8951113e164c64b87750ef204dc2a2813b071e12644ab88f703d209a40c482971286180c18e83e704e2033422482d70e5a08d41b883dd0082050c10a809c808f061c1ff8632802f256c465895712a2257444f87df0df20abc0628007088207d42978593005a148c0a98063098e257c059836b09020b4c0ad84510222011c03983c704ea085410240078a5e25744a8889f0b26256c4ac824f0fbe1be415788cf098e18843fc87f3100a1b042cb815f0692108c20381e3094a1b24003855106ae09c2008c18d0022005a038c0870eea1de409b85450329003e24e8070801333ec0628ba30a462b441c5827f0a5a009421488c118d62b94084840f08960b343c989510b2614bc298895b12ba0024263818f100a04cc1ab825110a621e419b857f119a1714007858319ce33a43e387c90f7e1b0413840d798fe255c635838f0cb60452030c9510bda018206acba30942196c09f84d5022903364ae81d712bd030623b828b01d501de2e08076814731ac20884ed093a32f403c8316813b0e5c1c982b508fe15240c9406b96d6127c4a88b5700d50236046895a81232e8c1bd81830cb613bc18a406b92a62dac32a81e480b717140074043806e12e406a403197461284048402d92ba2234215802d0df21f7c0ab833b00d6257c01880430a4614c4297873b098e13ec442866d0f8a028c1f681d912a61d040c589510572255c0ba84c100a21b0c17584d9036209e40fc877e8087257402d89510b3e00b429787df0085026e10c89b30445016e1488101010200b4059805b0a4613444ae80370f59007e0fa801e80d700b403581c512b501ae297806a811b139c16d408b8896026a03ac95b19a2044a035c14f01fa22344ae4067826e151435a4043834a00b2018c53b005900364a8816d001a00c44ae888d07d625440b6806d0522018c059805102fa256c28280ff00ea22b403d86dd09920b74240403192b205f417f400d92ba22344a8816d001a09dc018820300a213cc031893907d60c3c282895a806325440b983eb020e0ff4046844d078e118c1d9895b035e14b446781d106ca18c4059805101e500364a8817307d605b4036829112ba256407c808700861d4c006807502fa00c435c82110406022c09c84030dba0ff447b83c708d20ecc10387cf0a62030412c84e1013a0e02031c365119d010e4ac895100220c043ca810b00d6018c4a8806b025a03743ca841f060225640858001010e2574446820f00ce176c094804307a1019e0438951052222a439e80cd00ce2544454808701f205cc4ae80d905221124226840d05ee12b4059810f01ad036606c8469076606bc14781d10f9e0d541ac852710361cea033c207036223a2031c16307fa11a41d9895900da254414888f7025a021c07c817307f2081c033825700c60d0c08e86748253021c382895080d71e5420f830112b2042c170806d010e254407c895d111a05cc1488191043204a41f5895d12a201ac42e82070bda050425183970712075c1c3871682530d0c2ea835b115206ac0da83b3079e073419080d882333344319407199b601c208ac4fd030d044e22b82ad09ce13fa074ccbd19a2117a067cbb905790196313819a805b00b44ae404d809a104a001c2d70006252202cc1ef0d2e1454074402d805a25442cf888f092610ac39d404392b2110404383430086191a026c3650ff6011a016c959005a)))) (q (q (ReplayFast.packedGroup 6 0xd4007831d012a08040008769009e182c18940498e6608ec18683650622084c05985230d3e1a4c2718413046e037c31285168087086c24880a10bea0a54021808f045603d4017404392be0b7c028895d000e052c01683df12b6014c154873304760d8c1b083110a62049416a8045034601ec1e18150805f1d4c017403d82960f7c154806d09321ad403e84b3048a087c10e82690136023c14b8093063a0114000807b0ed20c4c4ab402b855205aa00ec4db010d006e081804312ae0124296801b08c202ca00dc95d00ee02cc29180ab0a5a010c4ab853112ba14bc02585230166256c00d801d015a040c03b802d00f22564042802b03021da4000873b008a01cc04d844305c600ba015cc6b00863204003852d00ba2f8c0368ba312ae148c5688025019e196c2a2802d00f232f444e895d12b6334400d80191772094414c8ae504b609fc0e383fb058e2304424811309fa007c67d879305f2012405982a907ca01dc1208b55109e135c43c83370d8a00f40e4814b005502ae4a882910d71021614885ca80bb010c4ab810312ba01dc14280b1024e10d4455404392b6257403b807b076214c4297873b0fd2021402280b30206012c4a880d3008617cc44f8166800f00e4052800700b902163f48724800f001c04240a9800e047a053c00701c50166003805880bf001c02f402b800e00aa052c00702f5027e00384d2813b001c239409b800e10e2046c00707b10226003813c810f001c0dc4083800e02a2040c007044d01f6003812e80f7001c08b4077800e03ea03ac00706d101ce003808880e3001c065406f800e0982035c00701dd01a600381bc80cf001c12f4065800e0c8a031c00701d9018600385dc80bb001c285405b800e038202ac00701b5012e00380c6808b001c0534041800e032201dc007017100e600383aa806b001c05b4033800e02d2018c007015500a600387988023001c25d400f800e020a006c511000f2574014800f000e15b44ad80150e75001e4ad800712a6257c00687f712ae0144018400d8a5e14c40598011020208d4014895d113e00344ac808712b6167c26384e30fae0c0c069804302ee145c26285510e760d5c3778159041500c6016800712a60f7c006803312b10046008802d000e254c4af83df001a256401a800712a600344af8959005a03940184035840e0114019c1450063012c24d402992a200a400880c5001a256422081f50d6900a64a88291001a256404380350df500460038953005a00443d98be28023256c296800d12b2021c0078441005a001c4ae807d0022352c6a6848700962484196849b009e085c4ab835f014a0d4c39d85f7067900460068959005a01f4003895d001e00446408c7f035a0054091851e802300340628cd104a2001c0848ba302fe2dac572849f085223041498023003a05944ae80210ed604dc65e8d3b19f6168c16285410b8200443a480bf0a462b42008c00d19a2008c00e816512ba00843b58137197a34ec67d84f10c661e4c0b786bf19b62274635865a801f003465e8959005a34ec003815502fe2dac4a9895d018a2e8c67d8bb9038e256c6688029190200cc4af8d4b092a003c00e8023026e0594291852d15a2152c57282d90a8e005c08480110c4e0b0c48d84f118d62f8c17483bf00ea18cc0488541032d003e296800702aa03140bf81c704a22ee45d18b6b007207040148957005a00ec2428b550b0a0db4313892d05d20efc4a8854512ba00cc4af84951a963204006895919a2256c65e8d3b19f62b94008890718d62f8c00b885509ae00c400784a910f2010201dc0390052255c06281f5001a2564220802d000e254c4ae86b50932081c4a888f70376167c14b85590552014415f40398052255c0038953016614b401c40338052255c0068959005a001c243832f065a013a014c00d12b200b40fa800712a600cc4af837107be121c197832d0ed20aa4014403392b6257400a852f0441003600689571196256a006c95b119634ec67d800712a600b403c828702fe03145d187b317c60614640895b09ce33446358429118221240788ae500d6113c2a089510caa2d5c5b5895d0a460584298852f027e02343c9803b19f632044ad80f115ca001c4a9802d00f203145d187b317c601ac635817f050e10a4460884916ae254432a8b6b0a46058409f808d0f261f7c29785311a7606142738cd1089e15043eb83650522257437c805107ca125437885f105a219743fe800d006e03dc1e180330906018201dc95f1a9a0dc442b83af098e0032007c65b1092334406a801e801b33ec63580c51746001c0bf8953005a01e414384290f662f8c4608849027e02343c9865b12a20a444ae86f90fbe334408683e51a76197401b803300761104043800d02d2003c09b80bd0bda01bc38b403b98d6001c4a9802d00f234ec4ae8cfb1976017427684cd007600340b4400f90f2003a020c3370a8201da019c0b30a46134200fccd1008d005e5d18bb904a20192008c0550021002664a8c97026e15142de80710eee1264131826903c5001e0048959000e00b44ad80cd09ca05f401980af12ae0d7c29183788013005c4af8009005a001c4ad88cb12ae05f4272401783ae2572004c95d0012075c4af4009997603145d1895b0a5a2b9412d827f051231ac01688cb12ae030421483fb02123204273800719f6) (ReplayFast.packedGroup 5 0x339c67487c90d2609c200fcd3b10ae14b40848ae50002254c00a895109ea2d54006803904a22ee45d18b690d7e027c2c186a10afe2f8c15b400792ba001c4ad401d92ba00d4007895b060a14c200ac52d12ba005401487df0fae016c020805500ce1e944ad4015801a0a444ae807700d600045b4803904fa2e8c15881c704a22ee4572849f0c4e24b41748c6b07e6003c0848cfb1a7632f400a8d4d12b6148c0548ad10a96320401f80171092082432d80e90a82334400f879310ae02cc35085c50d722f8c0b2809119b61afc00dc0830c9e15fc09a8086802b00044ae81d712a5001e298807b00890006296895b12ba000403980150e7500064ae82a912b600b44af83df029600bc4ae8001099a00f400084cd12ba00844af8001099a01b42228447003a001c0a5802d07be256c4ae805300da01dc154801b02e60f3409584b30042255c16f8313004a0d8c1b087ce803b25440168079197a257400d802b0ed631ac0038bb91746094414c8ae504b609fc0e383fb16aa025c1f98cd11a9a256c0298d3b055232044248031190204240368ba3004604dc0b28113120233ec2a086330f26026442b801c8063126403e8065013a00c439d403d8042255a017c9590fbe02243dd8781005e00a4010402f92ae014403c810d039225442f6812b05be00941b287d6804b255c02883df05521ccc07f808f091d00864ad807b0a6214bc02580688003001c4af814b005a0f7c4ad895d00a601dc154801b007a00044ab852306be01ec05980210bf21cec007802d0622026c3ad80a506fa1ea411e801100ae017a010c95b0002255c291835f016601b44ae807712be01ec021802101ba001c0a5895b005a257402982a9052e0a44109831d048601141884021846e00b4003801b00a600f409b8cd117722e8c128829918d62b9412d827f038e0fec63f85a315a20094313892d1092044c010876b004605946a68d3b12a22d5444f884f0676005c65e865b01ae22741738cdb123a00ba021c95b005a001c00d895d00da01dc029895f007a04dc6688bb91746094414c8c6b15ca096c13f81c707f6000463f85a312ae148c56880250c4e24b4424811300421dac01181651a9a34ec08487db043625445aa8285109e0f4c5f1801710a601fc32d80d701460c5c1738cdb03c200be42b80870c9e33ec35f400192ba006c016800712b601b403b805312be00f40a5804300a2001c4af814b005a0f7c4ad895d00a601dc15480dd0092257c01680070036256c4ae807700a600f416f814b011e000411580f5028e00ba000c051000e052c01683df12b62574029806d00ee0aa44538243043e2544188829706ee)) (q (ReplayFast.packedGroup 4 0x215c1d7800317c600141428013078a07bc4a88b550012227c13284df10f2016466d857f006e013404140039a762574003800d12ae256c03a8d4d19f631ac640852300022da4296854b15a20b64298852f0102005c32d806f197a04245dc80bb085e071c128892d09e2011c3c9885704fa0fec1df80e90a822b945d1837b0166002c048885319b6003c32780870ed6040c5688d5d1abe195c3b583a705ae000c0428879011a25445aa80c2801f1afc19b8ce7097a33a2005cc6b021232040038d3b12ba00045b480190efa1a54291852d0a6214bc67d8ad115ca152c037800b085e32f4007895d00e2256a007cbb90546071c4ad80bb17c60fec460808100ea1d241df8ba301223534278808b06f60b342a08cd10f26336c42b86bf075e006a006c00712ba01844ac40078a6225740228055006a012c4ad800700521f7c03387a50fad001e29680070072256c640800116d209f40068ba30562071c1288bb9002a25445aa85850772189c49682e912a613d40848ae5004e0ea469d8cbd09e203a467d854119a2001c640800d002a00044a9895109ea14b4084803904a22b940138b6917460ac40e38bb916aa16141dc8627125a13c42918ad109be0c541668cdb006a003c4ae804b06ae00746a6800112a600544a8859319f6148c3c98ad1003e) (q (ReplayFast.packedGroup 2 0xc4af807512b5000e4ae800300e2256a001ccd112ba001c006895712b601d46a6809b007600045b4827d1772002c6358109190234ec4a9802d0166148c29685310a5e33ec5688ae50a9602ec037804b01020b6421781c7197a00445d1801707f61334031803304a2196c49683bf09e203a402385410f26) (ReplayFast.packedGroup 0 0xc4ae8001014e254a001c00712ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800080424000800000008000000000000100440100000a00000a0000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800080424000800000008000000000000100440100000a00000a0000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800080424000800000008000000000000100440100000a00000a0000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 31, 53, 55, 76, 86, 90, 100, 155, 187, 202, 205, 210, 219, 235, 250] 0x4000800080424000800000008000000000000100440100000a00000a0000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j5.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j3.mp hpred)
