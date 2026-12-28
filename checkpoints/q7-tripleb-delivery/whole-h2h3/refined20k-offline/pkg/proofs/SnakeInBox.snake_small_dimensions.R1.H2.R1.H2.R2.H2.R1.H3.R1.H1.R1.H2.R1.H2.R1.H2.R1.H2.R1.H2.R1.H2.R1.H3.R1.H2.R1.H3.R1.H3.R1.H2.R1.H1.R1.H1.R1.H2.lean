import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1e61ec39833) (leaf 0x1338b6))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023e440879)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1422644a889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xdbdb024a)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13623445883) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xbdd742e6)) (leaf 0x17e2f45d8ab))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12c8a8)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e6394718a3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1e62ec59893) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17a2844e88d) (leaf 0x14968b514))) (.fork (.fork (leaf 0x10aa13) (leaf 0xe5dc4250)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d632c5586b)) (.fork (leaf 0x1a22c448889) (leaf 0x133e604be))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x121892)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x1005f93f0)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 12 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 15 3 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 22 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1ea1d439835) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x144e82286))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe05b9370)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d239464869)) (.fork (leaf 0x13e2444788b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x11f80e)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x640a813024043084)) (.fork (leaf 0x1c22844e891) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xfb5ef25c)) (leaf 0x1b235462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x2022043e841) (leaf 0x1388c0))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xb4d62234)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x107163) (leaf 0x12a824)) (leaf 0x3a03c0700d119832048050)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1aa2744a815) (leaf 0x1408d0))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xd45a1246)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1622b41882d)) (.fork (leaf 0x1722c454889) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x105e04406)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 21 4 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(inc h 1 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(bitC h 48 0 3 (by decide)),(pinD h 17 0 (by decide))⟩,(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(prev h 24 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10e615266))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1be35c4f897)) (.fork (leaf 0x1622b454831) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b627c4e89b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12681c)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d239c728a9)) (.fork (leaf 0x13a2444688b) (leaf 0x128649276))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x11e80c)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x5b036)) (.fork (leaf 0x14227c4c821) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xf75e725a)) (leaf 0x1aa34c62895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13783e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xb0d5a2b2)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x17a2744681d) (leaf 0x14c691520))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xe7dc838e)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x16a2744a893) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd0d9a244)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ce2dc53827) (leaf 0x168eca592))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x1035ff260)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 20 3 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 0 2 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 15 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 9 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d639c728e3)) (.fork (leaf 0x10a177) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1e62d459893) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13a26c4a88d) (leaf 0x144858))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xe35bf24e)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1de3ac7186b)) (.fork (leaf 0x12223c46889) (leaf 0x13065927a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x120810)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1322240c809)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x12f8ae)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x18628c41803) (leaf 0x12163b272))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xb8d6a236)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x110a1f)) (.fork (leaf 0x17e27c4b88f) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x12b826)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x2023c4778d1)) (.fork (leaf 0x16e27c4b893) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xd7da8248)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1d62b45588b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x10960b414)) (leaf 0x1f636c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 14 5 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 11 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1be33c4f88f)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f63cc69873)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xdcdb224a)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19623c45883) (leaf 0x126645274))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xbfd782ee)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x4e01c)) (.fork (leaf 0x1822844f89d) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xf55e3258)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d639c71863)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1da3ac728e3)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17a2844e81d) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xe6dc638a)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1a626c49883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xced96242)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x4207c0e81b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x1025fd260)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 12 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 19 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 15 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 23 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2023846c8d1)) (.fork (leaf 0xfe1dc39867) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x104147) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1762d4598a3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12789e)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f63b47586b)) (.fork (leaf 0x19e27c4780f) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xc758723e)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x12620c09803)) (.fork (leaf 0x14e29451883) (leaf 0x14b866))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xfc5f13e0)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x14622c41803) (leaf 0x11f637270))) (.fork (.fork (leaf 0xda14426845) (leaf 0xb6d66234)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f63cc758bb)) (.fork (leaf 0x13e26c4b88f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xeddd4254)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ae2644b893) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x109159) (leaf 0xd5da4346)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xde19c27847)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10760740c)) (leaf 0x1be36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 21 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 17 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(prev h 10 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 24 7 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xf21d439835) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x103145) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1622b448831) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xdf5b736c)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e23a472869)) (.fork (leaf 0x15a2744680d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc357f2fc)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x79072)) (.fork (leaf 0x1822844e899) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xf95eb25a)) (leaf 0x1ba3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1021fc3b85f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb2d5e2ba)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe9dcc252)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x16a2744c895) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xd259d338)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x15a29416825)) (.fork (leaf 0x1722a453889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x131832)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 13 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 5 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 20 7 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 0 6 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 16 4 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 9 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfa1ec3986b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1762dc59833) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x148689510))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xe45c124e)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1f63ac7186b)) (.fork (leaf 0x14224446889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xcad8e240)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0xba1340e80d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0xff5f725e)) (leaf 0x3d86f0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d239c638a7)) (.fork (leaf 0x15226444809) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xbbd702de)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023fc7d8df)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x148860))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xf15db256)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xd9dac248)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0xf61cc2d853)) (.fork (leaf 0x17a2b45288d) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x10a60d418)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 14 7 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 22 5 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 18 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c23746a89d)) (.fork (leaf 0x1e61cc31833) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023fc4087f)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1b22844c889) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xdc5b124a)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13623c45883) (leaf 0x125e44274))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x11d88a)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x7)) (.fork (leaf 0x14227c4e899) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xf45e1258)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d639c718c3)) (.fork (leaf 0x1f61ec3985b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1422744681d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xe65c5388)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13625449883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xcdd94242)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xea1541a815)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x1308b0)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 12 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 19 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 15 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x2023846e8d9)) (.fork (leaf 0xfa1d42a835) (leaf 0x11161b434))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x16e2d459893) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x145683286))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe0dba372)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1de3b47586b)) (.fork (leaf 0x19e27c4888f) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xc658523e)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822844e821) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0xfbdf025c)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da394628a5)) (.fork (leaf 0x2022043c841) (leaf 0x11e635270))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xb5d64234)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1be2844f88f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xecdd2254)) (leaf 0x1101d1)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1de3ac738cf)) (.fork (leaf 0x13e2644b893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xd55a3246)) (leaf 0x10e1c5))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x20230440841)) (.fork (leaf 0x1d22e454889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1021c437851) (leaf 0x106e06262)) (leaf 0x1ba36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 13 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 21 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 17 3 (by decide))⟩,(bitC h 39 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 10 5 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 24 6 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x134838))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822c456831) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b62744d893) (leaf 0x14267d284))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xdedb624c)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e23a4728c9)) (.fork (leaf 0x15a2744688b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xc2d7e23c)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x72064)) (.fork (leaf 0x1822844f821) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xf85e925a)) (leaf 0x1ea35469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xb1d5c2b6)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1298a2)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd1d9c244)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x14227c1081f)) (.fork (leaf 0x1101a7) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x103e00260)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 13 3 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 20 5 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 9 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 23 7 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021e43b859) (leaf 0x114621440))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1be35c678c7)) (.fork (leaf 0x1762dc59893) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ba2744d88d) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xe3dc024e)) (leaf 0x1be33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1de3ac658ab)) (.fork (leaf 0x16224447889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc9d8c240)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x19222424809)) (.fork (leaf 0x16a2a4528a3) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xfedf625e)) (leaf 0x1b235c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1de3a4738c7)) (.fork (leaf 0x15224444809) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb9d6c236)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x2023f4768dd)) (.fork (leaf 0x17e27c4781f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xf05d9256)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x141852))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xd8daa248)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0xba16c2a853)) (.fork (leaf 0x1d62ec5588b) (leaf 0x151872))) (.fork (.fork (leaf 0xee1cc29833) (leaf 0x109e0c416)) (leaf 0x1f636c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 14 6 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 22 4 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 18 3 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 11 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(prev h 25 5 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10de14266))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ba3544e895)) (.fork (leaf 0x1822c4568a9) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13e2744d88b) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdd5b324a)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19626c45883) (leaf 0x13b846))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xc0d7a2f2)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x5602c)) (.fork (leaf 0x14227c4e821) (leaf 0x159eac292))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x12d82a)) (leaf 0x1ba354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1e639c718a3)) (.fork (leaf 0x104a07) (leaf 0x11862926c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1de3ac738e3)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ee35c5b877)) (.fork (leaf 0x13a2544681d) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe75c738c)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x122814)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x102dfe260)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 15 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 23 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x202384688a1)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1422744d895) (leaf 0x146685286))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xe2dbe24e)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1da3ac6586b)) (.fork (leaf 0x10d18f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc7d8830e)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x18620c21803)) (.fork (leaf 0x16629c51883) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xfcdf23e2)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x14624c41803) (leaf 0x139842))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xb7d68236)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x13e26c4781f) (leaf 0x1478de))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xee5d53a8)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x124818)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xba16c2684b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x108e0a264)) (leaf 0x1b634c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 14 4 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 21 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 17 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(inc h 25 3 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1be35c6785f)) (.fork (leaf 0xfa1d439835) (leaf 0x110619430))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x17627c4d893) (leaf 0x143856))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xdfdb836e)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc4581300)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x610a212422843084)) (.fork (leaf 0x1422744c821) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x10a169) (leaf 0x12e8ac)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1021fc2f83f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xa213425845) (leaf 0x11a804)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1468dc))) (.fork (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0xeadce252)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x123816)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x620bc1682b)) (.fork (leaf 0x1622a452889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x105603262)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 13 5 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 5 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(bitC h 51 0 4 (by decide)),(pinD h 21 1 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(inc h 16 6 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1d6394718a3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x115623444))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1e62dc59893) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x17a2844e895) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x128820)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1f63ac6586b)) (.fork (leaf 0x16228448889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xcbd9031e)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xda1341680d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xffdf825e)) (leaf 0x3d86c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1922a444809) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xbcd722e2)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xf25dd256)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ee3d479873)) (.fork (leaf 0x1722644b889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x12589a)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x10210418821) (leaf 0xee1cc33863)) (.fork (leaf 0x1da2b44682d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x10ae0e41a)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 7 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 22 6 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 18 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(prev h 25 7 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1e61cc31853) (leaf 0x10c611266))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023f44087d)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1722844c889) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xdbdb035e)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19623445883) (leaf 0x125643484))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x11d80a)) (leaf 0x17a2ec598ab))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x85)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf3de0258)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf61cc3585b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ba2844e88d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xe65c5250)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x340580a012223846010) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb215422815) (leaf 0xcd593242)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x13a2540e815)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x130830)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 12 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 19 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 15 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2023846f8a1)) (.fork (leaf 0xf21d42a835) (leaf 0x11161b268))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1da3ac568ab)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x144e82502))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xe0dba24c)) (leaf 0x1a233c658c7)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1d239454869)) (.fork (leaf 0x19e2444788b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x11f88e)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14227448821) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0xfb5ef3dc)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x2022043c861) (leaf 0x11de34270))) (.fork (.fork (leaf 0xda13425845) (leaf 0xb5563234)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x14227c4d897) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x10a163) (leaf 0x12a8a4)) (leaf 0x10e1d1)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xd4da2246)) (leaf 0x3883906a0cc19031442044))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xea1cc1a833)) (.fork (leaf 0x1d22c454889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x108a0f) (leaf 0x106605262)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 13 7 (by decide))⟩,(up h 103 [104, 101, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(prev h 21 4 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(pinD h 17 1 (by decide))⟩,(bitC h 39 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 10 4 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 24 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10e615428))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822c456891) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1762744d893) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12689c)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d239c72869)) (.fork (leaf 0x15a2444688b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x11e88c)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x6a054)) (.fork (leaf 0x14227c48821) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xf7de825a)) (leaf 0x1aa34c62855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e63ac71863)) (.fork (leaf 0x1021fc3d877) (leaf 0x1378be))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xb155b2b4)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1ba2744681d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x129822)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1aa2744a893) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd159b244)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1422741081d)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x1035ff3fc)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 20 4 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 0 3 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 9 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 23 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e639c728e3)) (.fork (leaf 0x1021e43b869) (leaf 0x11462126a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1762dc598a3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17a2744d895) (leaf 0x1448d8))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe35bf37c)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1f63bc7586b)) (.fork (leaf 0x14224447889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x120890)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x15222414809)) (.fork (leaf 0x15a2a4528a3) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0xfe5f525e)) (leaf 0x1b235c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13224444809) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xb956b236)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023f47a8dd)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x12b8a6)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xd85a9248)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d62ec558a3) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xf61dc39833) (leaf 0x109e0c264)) (leaf 0x1b632c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 14 5 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 22 3 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 11 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 25] (by decide)),(inc h 25 5 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10d613424))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e638c69873)) (.fork (leaf 0x13e2744d893) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xdcdb2362)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x15626c45883) (leaf 0x126e46274))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xc05792f0)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x4f01e)) (.fork (leaf 0x1c22844f89d) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xf5de4258)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e639c718c3)) (.fork (leaf 0x102a03) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3cc728e3)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x10218428821) (leaf 0xe75c7250)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1a62cc49883) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xcf597242)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x1025fd3f8)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 19 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 15 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 8 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(prev h 23 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x2023846c8a1)) (.fork (leaf 0x1ee1dc39867) (leaf 0x13583a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1762d459893) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x10d19b) (leaf 0x145e84506))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xe25bd24e)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1da3ac658ab)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xc758730c)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x14620c11803)) (.fork (leaf 0x15629c51883) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xfcdf225c)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x18622c41803) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x11b806)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1be27c4d897) (leaf 0x14785e))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xee5d5254)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x16e27c4c897) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xd65a5348)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xa213c2684b)) (.fork (leaf 0x1762b45588b) (leaf 0x150870))) (.fork (.fork (leaf 0xee1d439853) (leaf 0x1328b4)) (leaf 0x1b634c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 14 3 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 21 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 17 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 10 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be35c6789f)) (.fork (leaf 0xfa1d439855) (leaf 0x110619268))) (.fork (.fork (leaf 0x109145) (leaf 0x1da394568a5)) (.fork (leaf 0x1e22c456831) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1762744d81b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdfdb824c)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13c848))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc3d802fe)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2102202402803004)) (.fork (leaf 0x1c22844e899) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x12e82c)) (leaf 0x1ea3746c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1021fc3785f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb355f2bc)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14685c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xea5cd252)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1da3945686d)) (.fork (leaf 0x1aa2744c895) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xd2d9e33a)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xde19c17827)) (.fork (leaf 0x1d22a453889) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x1318b2)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 13 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 5 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 0 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 16 5 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 9 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1d6394718c3)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1be36c678cb)) (.fork (leaf 0x1e62dc598a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1422744a88d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xe45c1380)) (leaf 0x1de33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d638c6586b)) (.fork (leaf 0x16224446889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xcb58f240)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14c868))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xff5f73ec)) (leaf 0x3d86f0d81ae3184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1d239c53867)) (.fork (leaf 0x19226444809) (leaf 0x13a844))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xbc5712e0)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xf1ddc256)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2023c4688b1)) (.fork (leaf 0x1422644b889) (leaf 0x13de74282))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x12581a)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0x20238440861)) (.fork (leaf 0x1da2f45688d) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x10ae0e264)) (leaf 0x1c23746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 14 7 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 22 5 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 18 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(inc h 25 7 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1e61cc29833) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc611421803) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1b22e44c889) (leaf 0x142854))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xdc5b1360)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15623c45883) (leaf 0x125e44486))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xbf57723a)) (leaf 0x1f62f45d8b3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x87)) (.fork (leaf 0x14227c4e891) (leaf 0x149862))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xf4de2258)) (leaf 0x1e635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d639c718a3)) (.fork (leaf 0x1f61ec3585b) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1d239c728e3)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1458da))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xe6dc6250)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16625449883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xce595242)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ca2b452825) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x101dfc260)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 12 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 19 5 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 15 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 23 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x2023846e8d1)) (.fork (leaf 0xf21dc39867) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x101147) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x145683504))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x12781e)) (leaf 0x1a233c6584f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f63b4758cb)) (.fork (leaf 0x19e27c4788b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe214426811) (leaf 0xc6d8623e)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x11620c05803)) (.fork (leaf 0x1c22844e821) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xfbdf03de)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x12622c41803) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb6565234)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f63cc758db)) (.fork (leaf 0x1be2844f81f) (leaf 0x15069928c))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xed5d3254)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1de3ac7386f)) (.fork (leaf 0x16e2644b893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xd5da4246)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xba15426845)) (.fork (leaf 0x1762b4558a3) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1021c434831) (leaf 0x107607262)) (leaf 0x1be36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(prev h 21 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 1 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 17 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 10 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(inc h 24 7 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be36c6789f)) (.fork (leaf 0xf21d439855) (leaf 0x1348b8))) (.fork (.fork (leaf 0x102145) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1e22c456891) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1762744d88b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xdf5b724c)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e23a4728a9)) (.fork (leaf 0x15a2744888d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc357f23c)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x73066)) (.fork (leaf 0x1c22844f821) (leaf 0x14a864))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xf8dea25a)) (leaf 0x1ea35469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d2394718a5)) (.fork (leaf 0x1021fc3b86f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xb255d2b8)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xe95cb252)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1aa25449815) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd1d9c336)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x7a0d416825)) (.fork (leaf 0x1622a453889) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x103e003fe)) (leaf 0x1f23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 13 4 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 5 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 20 6 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 16 3 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 9 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 23 7 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021e42c839) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1de39c678c7)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x13a26c4681d) (leaf 0x148689288))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xe3dc037e)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1a224447889) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xe615429813) (leaf 0xca58d240)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0xfedf63ea)) (leaf 0x1ae34c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x19224444809) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xba56d236)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xee19c23827) (leaf 0xf0dda256)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1418d2))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xd95ab248)) (leaf 0x1ae31c61847))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0xea1cc2a853)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x10a60d264)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 14 6 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(prev h 22 4 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 19] (by decide)),(inc h 18 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(inc h 25 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10de14426))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1e22c4568a9) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17627c4e89b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xdd5b3364)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d239c728c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xc157b2f4)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x5702e)) (.fork (leaf 0x1c22844f899) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x12d8aa)) (leaf 0x1ea3746a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e63ac718c3)) (.fork (leaf 0x10817b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f63cc758e3)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe7dc8250)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1aa2644a893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x122894)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x102dfe3fa)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 15 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(prev h 23 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x108177) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1e62d4598a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1422744d88d) (leaf 0x146685508))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe2dbe37a)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1de3ac718cb)) (.fork (leaf 0x11018f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc8589310)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x12222408809)) (.fork (leaf 0x1c629c51883) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x12f82e)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x18624c41803) (leaf 0x1398c2))) (.fork (.fork (leaf 0xda17426845) (leaf 0xb8569236)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x10ea1b)) (.fork (leaf 0x1be27c4d81f) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xeedd63aa)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x124898)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762b45582b) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x10960b264)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 14 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 17 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 25 4 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xea1cc2a835) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1101b1) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b627c4d893) (leaf 0x144681286))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xe05b924c)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1f23a472869)) (.fork (leaf 0x10f18d) (leaf 0x12be50278))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc4d82302)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x2402803004003004)) (.fork (leaf 0x1822844e891) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xfadee25c)) (leaf 0x1ba3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x138840))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xb4561234)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xeb5cf252)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1aa2d44e895) (leaf 0x140850))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x123896)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1722a452889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x105e04262)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 5 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 21 3 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 16 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 24 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e6394718c3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13683c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f63ac6d8cb)) (.fork (leaf 0x1e62ec598a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1422744a81d) (leaf 0x14968b288))) (.fork (.fork (leaf 0x10915f) (leaf 0x1288a0)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1a228448889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x121812)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xffdf83ee)) (leaf 0x3d86f0d81ae3484b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x11e23445883) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xbd5732e4)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12c828)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f63d479873)) (.fork (leaf 0x1b22644b889) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xdb5af24a)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023c440871)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x133836)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(pinD h 15 1 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 22 6 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 12 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x278c204439d9106265a1cdc603029618021c1c41f081d0df670881f71c250de64fc830886ef190431f81b886e31e141b84375827606e20a2c1450c010dc63c181b88307060c4c74225844a1bf44cb436186c226420b7c16f0399059e0b3899286d71e240dc43698c6e26621b3c5c713290d9627c899086c318dc1b04243848608f40db407d80fa138c4c941658f7205943df43619322250c32d435d8c1a184c17e434f83ae16e42f485b086971f0451c87be869305f44c7434780122584475893912fd0d16425884d03710d0e38e88e50e850cee49f8998866b156c4c442fd8f920bf2191c7fd0ff22692190c31b06060c5615c82bb036d059e0b387ab05fb1f340e642f78abe2622179c0f701f206f2158c7690eda06e2129c4df04a60c6c4c4416793261e9c0b387aa855b0ac415681b685e3092411d42b7856e0ad40db42ed9c66390a11bc23718f10bae11b8c7685d308dc63a42e7846e31ca16dc23718e107ee0fd8b8a859b07ec5c442c983f62e1a161c1fb17090b060fd8b8283ff07fc5be42a783fe2dea14fc1ff16f10a760ff8b76853707fc5ba420184022d7a148c20116b90a361008b5a851308045ac428784022d5a142c00b169d0a0e1188af6850308c457a427b84622bca13ac23115e109c61038ad48447088c562426584462b0a115c22b156d08ce1158ab484072a9c11982031531098e1198a9484c3261c255425f93061272112c985044908564c0821484a7138c26f8238848f1b844ca42418df221f211dc313060508e64c4803b018103ce079898a846f31b40008c6e845b05e44c7421b909e21440dc402d84ee00b413f420d8c0e281c3024205959a2b3c03fc4e100fe264a100cb5303ae2d520ffcb7116e604de4c78137132217444cb41fd96c227645b141fb96fe07945c040e1967e2cf458889d31625002e0058b391651002e11b80e104622be41178aeb045a2b6c1118acb03fe07f41008205041a07ec0058e411c7e296a005c00b14d107ee0fd8a76841b08345404205840a2a3a100c201153d07f60fe8aae83ff086c55e40e1846208bc103822304562c345878afb15fa2bdc5738ae915ba2b5c5628ab701c2080c0ff8a9715322a4c543810d150903865538aa101c2262a11bc231045e081c5918b2516222c4c11a8b0915ee2ba456a8acd13862b3a11acb1316222bec4e68afc846708cc54181cf150908ce0ff8a8684632bb40ef8aee845f081c1168ad8840f08bc1188207040607fc5548aab15462a5c54c8a93150e03b4542423184562ae2117c223158d08b6116822b04362aea116c223159108ae55880031565088e55f81d31581086e0fe8207155907f610081fd15390806102820115190816106820514fd0836106821b1c7e38f452c421b8016299a106c1fb14e9081e0fe8203153507f610081fd15150806102820114f9081610282071c7a38ec52b420780162992102c1fb14e5080e0fe81ff151107f610081fd14f5080610082031c7638e452a42038016298a100c1fb14e107fe0fe8a7903fe080471b8e3514a108060058a5e83ff07ec53641fd83fa07fc71c8e3714a507fe0058a6083fb29bc0fdc98514d5002e4c08a5c80130024502800a83f30024501800a83ef0024500800a83eb00244ff800a83db00244fd800a800f00244f2800a800b00144da800683cb00144d9800683bf00144d88006800700144d78006800300044d6800283af00044d5800283a700044d48002839f00044d38002839b261c4c189a0837b26144c0899e8373260c4c3899c836f26044c2899a836325cc00541ad92ae002a0d5c953001506a64a8800a834723dc005419f91e6002a0c8c8f1001505de416800a82eb20a40054171904a002a0b7c70f000d05b6386800682d71c2c00341698e12001a0b3c707000d0596380800682c71bfc00341618da2000a0afc6cb001505662f1800682af1784003414b8bba001a0a4c5d7000d051e2d58002828b16a400141438a0e001a0a0c501000d04fe27f8006827b13ec003413b8992000a09cc4c5000504b62608006824b12f400341218976001a08fc4b7000d047625a8006823712cc00341198962001a08bc48d00050456243800282271214001410f8906000a086c481000503b623f800281d7001c23e800481d3001c23d800481cf001c23c800481c7001c23b800481bf001c23a800481bb001c239800481b3000c238800081a7000c237800081a3000c2368000816f000c2358000816b000c23480008163000c2338000815f0024232800a815b0024231800a81571164004409d8866002204ac3e70011024e1a48008812308ec002408f846e0012046c2350009022e1198004811308c40024087845e0012042c22d0009020e115800480df081c000406b840a0002033c2010001018e0fc800880c3052c002405f8292001202ec1470009016e0a2800480b3050c00240578282001202ac13f0009014e09e800480a304ec002404f82720012024c0930009010e0488004807f0234002403d810a001201bc057000900b602a80048057014c002402780a20012012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xce46bb42eb875a3612174c2e9067235d2174c3ad1b050b9e17383391ae10b9e1d68d7e85930b24173847519310b9e23f8ca6859311f465a42c385860b2423a8c96859311fc65242c388fa32ca14fc29f058611d464a42c388fe328a14fc47d19610a7614e829f08ea324a14fc47f19410a7623e8cae846f08dc14e832d18b90a762408c6a85130bac144832d18b50a262408c6884eb0ba413a832d18b109d62408c6684cb0b9c132832d18ad09962408c6484c7098c164822b16d20a7a131c477172908ce11982c3053a0a245b3423388ee2e4a102c27508e20814132823304c6120a24cc49900762622104c8410b7a18bc25a40859aba0c746ad402d800209fc01680850411100e00087130de61b5a032c1d300da01921f1c31b07c5100646b85c70c0d0f160eb83c487e7222c4468403080103d6408881d08620c2201bc9890a260fca013c98b006e009c07a44119312156450682f6881b266420889f9081913962088998881310244cc4413882626621bfc37f132d138e331899089c3197c4c844d98cc2264226bc65d1321001e00386cc85970b2c4c944cf80021b5a266c86b1329132e43f89968993221c4cb41f783ee2562263c0050e21131643e899688a322144cb41f983f21142062c0c51311130e2ab8988898315644c444bf83be142225ec7a913250d1e40a83468977000410441ed83da20ba091c1d702450b3e167899285a70b4c4c942d185a2264a25cc1d300c9030606089888187030c4c440c7818e262225bc1cf005105fe0bf898e87030e044cb43898712265a1c3c387132d0e161c28996829b07940a6417b82f6263a25ac1d70b6112ce4368994896321bc4ca44ab90e22652254c1f912ed129e4888998894b24544cc4009801225fa250c90d1331127643389948937245c4cc445f92262662205c90f133103c6078898a81df03bc4c54391881626621c5c1d309990a36004845e84f70e2c1c889a284570a3413d8b4716922cfc59e80e1093609ec5a380e116922ca45968b1704562bec28d8afc8937262407f8b27165a2c5c1158afb01462bf213dc27b1651123e69883e71a650fae35983ea891b029c05281b68917262404d80fd0185120e2418aa484f709ec59844218842381a244c4211c0908161028ad088e311c457044879bc2239c6f142a199be0a846704485982a19c460b446b9a621f3c699439f982a19d460b427784ee022c13c432d98a607cc62842df8602272c18540bf931203044e480be809b01344c5428591ae11aa0c0c181131d0a060f9898f13160f7c025822c84e304d44c74235860e27b418042318f961f1c4d240c9931203244dc80c4845f0c3c196830a840f0f640a983ba840317a42f881b883e7262c0f9898e83ff0e7c4cc41fd85be1f3c4c941fb8be617d40dc40cd839e123a054c9910b9a19ac32f400b83fa12140fd81ff04462dbc100828104e2002c103822f04622d3c5a88235019a2bf457d8b3f167a2b3456780a90a5a2622066cad515d20a1457d8b3d15ba03344c5428595ee2b9457a8b0b163e2ca459a427184e22c1414280e116350a0614280e105022c7c59b800b16a1121623b8b9883fb2eb45d58485173607f2242c22316d60a9c166829188ee2e5a111c291090a09ec59b822305022c82242cb4d04f62cc4594427b84462c7458d82350457080c5804223840609c4583420384f6121424382230456120c1014487840a2b4a242c47115c5120e4c58aa1009a2a8a240cc5f000e318223fcc9b000a327223ecca9049a32aa19cc98b1ad60ce46b6447b932a375c46d8dd88843265470184211c0111e671181f91c490a0e71580091c590a061388b0b050611c41178ae684e30a0423c820504e111e62388ae4840b2b34102898900f62b3a23bcb8d0bee2e3a23acc8d0df6323a239c133030e0602020c98f031601041a441db982a076c60b447195ba0d9456f417d967a2cfc2d1859d039905e666c8ced19de337c6708cd313e6332a028c98f02f201440be446f839a077c0de446d93322484313891488cf1d44233446b919628f4462446989b219221f1c989063a0c4c1f1833488cf1d5c0e6446591ae2322231c7170e3a0c0a1c7cdbb071e36f2230c99510da28cc437445d8f4a264a22dc2ab054606f222cc4211329103e207899888af266449f88431219115641d883d0371108649184211331114e17980350185021604281bc889f0ef41df89a288931be43e144378aba262221ac0c50d6510ce38a871b037110c604d898a809b01344c7442f86b60d640db442d93261eac51987ac88571e9c4c9442590d226520b7c7c302de1ee2203c079018110160f486988807167c2d089a488032244446888b111e07342cc859b13490ffe6dd88931b79072e3f087e30399071e0e389c103950ff600282f287f716942d389a487e7134c2ab43f18c2e184c4d243ef8c2a186c4d2436b8f160daa1f5c5e70c7e1a621f4c6b30d310f9e3ef87d903990f96423884503710f8e26d899287b72f245ef43d78f5e264a1e7c7c314261f021e5c98f0306276c1a44147910228dc4424145828e05121e3c5e7078b16ec2d841f59bd607d46f643c18b7606e20b7c13f02dd0ed607a898a876324445188916875f340c68c43ad9af207b46bd43a79c1a0e9a1d4c66513210df61be8e16874f0df470a43a1911a222c4d2439f8826)) (q (ReplayFast.packedGroup 6 0x145c10d465991a223544d243b98772372a329c997039a1524376839c8c8f031c4db80c48c8b1ddc3bc81b88b0f247c2c34609811a06f2301c6091436180a0c1c17b13be060a321ccdf0546338231ecc1503b2305a318c245049606da317c9990c6e250c250461f8c6e264230dc4ef0f79185e0858109089d18566e18dc507fe36ac6d74613892a1aec30045fd9b76175c6de45fb840a121c5d882428bf320443fb45f79312030c4e080c6880f262401c8325080d17961be8489074e176a2f1c44512d226622f0c8930732265a2ecc6b300f22622282c6db0849002e24385050bc22ebc2ef85d900151786131800a8bbf16a45cd457b9b0e0d5c6c4448796c20d9c5b142ed890e265c2bd898e840b081424c82ec8bbb0c9c4c445db9c420a0a2ecc22b04450f4e1e983ba8baf228c45081cc8bab2cfc07f8b3c8ba70c5c1864139827204340dc416382d6058c3dd434f83720f942e7834e89b313644c845b992ce20e448c4413928625342094201837208042dc81208ba328341eb45cb87aa0eea2e3c6f91111068e4cb88dd034613222dac22109750c9e19388091325161e41984a6827f1ee42c387c3027e07322d9cbc303362f12119cc150cee305a101cbb108e90536099814c81c3080c07082328b6301d40c345af997e334a2d6cbc30c222f122d5cdbb114636f2015c0c5005603022d4cbc3031e2f122d2c5bf0c22181a2cfcd9d1b5d1666604859797d62fca2cac2010b21164e60a8679182d072e69881cb1a650f861f0898e84af095c12881b68b2316cc25a458f88be293c253458d8cd2163203ec07d09be03022c6c66f1349162e6948d3e8b1331ec1098c7c8b0f1bac3e1816b0e9915c62b882fd0f7d15c650984ef0ae1161618b83028243180409086068b0736cc6e1458186660b7a2bfc6f911ca1d322bec1fd037915ee6f083e11bc50a4e27f83ad06fa122414883a705990a3e147829305bd15e633681cc8aef0c1c4f783028aeb2fcc604457389aa0e2a26cc66d09de13622b8c2fd039a1bac3e1456f883e0e422b6c0951345091e3ae87591349028604f80a1036d084e1238213132515ae46f88d1119915a636e84028acf027c050818a8acb23a400445638d2e288434e455f93120fcc2a484970821051e0a389968abb17ac2f381b886af214c4cc83571092265a2adc1290ab304d409145578252053c09145558bce0f120b4c4b102d210922a8c835106e06e22a5c3a9143e1362281c8350a0515264478891039901fe03f89888a8f17b446b88ce8a071b6c20144079312078420344fd841e12ea0c5c35506a606da0c3c187031606f2142c5ed0509096e017815d096d096612c825b036d13ee41f8841037113e637884ce89ef2004193899289e736646d844f19b3236b2173cd8d1ac20b9a276cd371a9513ae6868d2689d3343469044e799ca33ea257ccbb199d11f665d8cd4865b0cb423e4483983630ba240cc1b18690a1e1438c0488ff2fbc602447b97de302a121c24317bd00a60148bba88f32e845dd447780522ed223acba1176911be22984fd1a99114e19e84fb1a710cf616d84f91a450b6e16d84f71a1d0b6e14e84f319f90a76132848119cd0996132847f19a1099619e8265053a0b6c641433d88ea32f2132c33d04ca13c4623433d858213b461842c1853613ac60e429b850e13a46034287850e139c5f842878486120c5f04243808e11dc5e5404780520b045db402985360a1c5d1400f803a006c4c4809b08a50036007800d039e011c12180288557207419e42a385561d543af82a308dd0f1e0eb88410c7e0f1a226c9710c3d112e4b884ae884325c43b2434192de1d8a19fc341067d08a62268228842f112c10b42038406140a119c203165a08cc23d8b448537080c14d8479165d07d60fa842089ff13fc21045459b7237222a0cdb71b9114fe6dc8dc68a7b36dc6e3453b9b2a369a29ccd951b4914ce6ab82ea8a5b34b46a2452b9a5e350a294cd2d1a85148e6818d1a8a43336c678451f99ba33c228eccdb19e5144666e8cf28a1f0b246634237987608da286cc3d046d142e6088c268a13304c614450797ce2fea005c00b17ad14160058bd48a072cb414d42038a06080c581450395fe2c62141ce1b05050b3670c8282854f386c70f42919c32387a111c223177d098e1118bbc8017088c0058bc08457098c5d242238a060a4416682a70456088c5b6450384c62ea2280c263174d0a0e70e828286fb383c1be44219bfa1082244cdf9091107d66ea81f489ff374c0fa44719ba211c21d6cdcf08e10bae6b482ea85d3359c17443399aca0eb419c8d72875b0eb46c044fd9a6a13ee68f84f99a1613de67c84f399c61206666847f88ea32e2164cc8b05910b0e64482c2853f321414f447d99020a7223ac2db08fa11fc63f8475192111fe23f8c9e88fb11f46564237989e08da144cc4d051109d66248274865b311413242db89e20b6c2408c43065a3152240c48118c513c661684ed983213ae60184e997da139e5ee8483978e11de5d982c1850e2e7a14dcb4304650a1e23d847705820a6c5b28b41050d11de23b8b9088f72cac23ccaff16290816549820485db2a44102428385da0a0c23c8e2885070a0c71842ed85da11ec23c8e2688f70a0c71741f583ea37a423d8dde83eb07d46f9447188e2379c23d8ddc88e307d46f842eb85d6) (ReplayFast.packedGroup 6 0xe7451c84508ccb056c0ae831488b7337c22d8ce08b6309d460f8c328a1b337c3328ce086731d6419c84870b1208142298d5084eb1d6413a42c98eb20b22196c75906590a263ac8288896f1d6428642378eb208da132c75904c90a763ac829c87d725a41f54463855e0c4c231441b814e011425b42d385a60b3c10885b0882f105c20d818c8f43106c0fc4797907a1c022cbcc230d9a12142cb4795907a0a122f0c6af0bc206f23c9c94909ea1d1230ccbc30c322f123c7c6eb0f920f3a3afccdf0ebe33823c6cd971b391a462f086908dbb048436e86068f1710740fc44cb932e131452384ca8cfb247c33e47898d4e1ad44d2416782ce264a3bcc49503711dde00281cc8d231abc348472180e6032a360c05507110d2e17e872109de0d2a0b3c6c102cd1c8e4c987c90e451dd642083c48ee725ac3444771931203dc37447658b9e12d23b1c9990f0e12823aec99511ad1d6e4b485148eb331040f48c3e8447088c5d88bb887c30f8447289968eaf0abc2c242d1824a0732048c459123e0b3a043c083010e0b42047c091011e0b4225dc08d0595087610e84ba8e9f1aac337474993120c9401c80be831b06340c489a28e8f134c1c547458f7229043dd47398fe2093418147379a5236cc69f870b0d85191611f86448e671e1c178472988d634ea1f8c3f10c051b1e24b86c68e4f01e40e247238dbe0bb2390c2fd039a1bbc3e146c7823a180a32fc91d12362692322c313061514ee32286c68a7330540ea8c168a13264c16889c505a513062848bff18190506260814109850216042853a85d70bac29d429f85d614e213ac275053d098e1318bd08447088c5e9453b8cbe14ea383c65f1b4511be19c8d371aa10b261738589040a121c23742c3858616241648cc88dab0b0c66246618586330a19cc3390cc10ba66aa82e88d7b25344c841e983d21af44c446d1802a1c1a363c0d30da91a4e51f86d08c4f034c34945698ed6189a120c241132d156e41a856884b7053c2ad424f849e096a1a7c0d9069d08f61a9823c8ccb1d5422d875f0cc915666dd8dbd071e1b1a1a8c3510ab1060e0c1898e8a071dc428142158426085223cc50108f11bf631286fc8e3f1c8438f81b8893724fc24d471d924a117a388c94308bd1c3e21784ba8e1b247c4cc458793321dac49f85868e17354c174470984361282383c18b0b691c163b589988e07125433747018b7a12d2349c0b70ed21bd436a458f8b1e2662313c9250c4e1a4a37fc34f0371124624880cc8dfb135415a451b86660c321a7c0d1016a188c1a740a38146146c4c442a9810a14e2152c2a50552268a36cc6d908d6264a37bc7ff13251ba64c4807301911b9e38987190dc1176e41888e50a8d13ce6cb899509e637140fa837d0bb60e9c24484711b7e37041ff8dab09e11b9669d86e38cc2353c19c44378d661b5a1f7c8991b7907265e183ef178901265e1819d178900fe01f804903910cd64c48335140e10da370c6350c6606e236ec15903991b6669882e51a65040659f8b3d0202262a30ac9951b2e36746da854509fe0df42ed83a7091218541d644a9925612a235bc6b70daf1a6c51686988553337c1548ce08dab115436d84ce854b33841528cde8da7337c4f98ce089db13b417346d18e3e1c8436781b90c661a62367c71f03f50d0e37c83428b3b0c4c4c945158d2e285c34f40ff81fe16744c4424191ca0902268c51509a2189415a46478c8e262233dc99117fe12146048c1e88e711cc4c7408986fe02241c3439f8ef61dfc0dc42b58efe13d41c5427184e20a0213dcc15182e0e7c33d89a4847b0ad4107823d0b6902ee07d80fd04f60bca05cc0b9017609dc17946cd984a2ffc60446cb892a0332364c2330b260732363c3951345025e04b8099036d1b0e32f8da08d83136c0e646b1932e0f541bf46af872e224c4cb40f18a4e14940dc40ef81de2724078455982b61562266c52709991aa640887b88d2b18dc349c94312311a3e2ae83e8899b02dc058868e80ff13344ca407b80f601fa348c5d7000606f2347c6ab0aba1a62345c62d124a2462266c4cd143612aa344c63712822462343c0350bed1a1637a84ce8d07263c0bf89bf03011a0609481e1038919fe4c48035064a031a30fc1f30c3e158a224c811089119f6419893f123119e60f983488ceb01dc167403d81e600f4077437588860bc20b0c11702c20dd2339cccb19d632dc2574059838a01640e4467181f603f44d14131824e04c4091466f8b8a235c3004667883e0b2a332c1e503991746222869e8af7026c4c4851b0d410bb64c985d109790a4e4ca82ed1b6a151430a82928a670bb41494085810a14ca173c57b010a0b9a19cc085067114062438500865b1624196429f8b120a7a160c487040a0b0461a42c38b120b0a287c5890a1d098e24382628457121c1154029840a121c0144223890e088a16dc2050b12121c16d8d2084cb121c2c4820504c90a1e2438205050d0a6e243820505350cf61028589090e0cf214ec205090e162414e8cfa88ef081424384768cc7081424382c1185d090e24382050485011e2438205008d0386243820501c1141e005850689ff0bb427f41f585da07d2238c2ed08e10eb617683ac8a7715ec29d45398af614e2174c08505d10bae0428d5905d519862bd8d908cbf15ec6c9465d8a26145c0dc465b8a26))) (q (q (ReplayFast.packedGroup 6 0x41459f48ed9a760ba2119c23302f9146e04d851a8f431b5466b41eb83d61e821d4ca13075123ae292845491cf123428d43fb967e0fec59e45518a4e1494078855110471b6c342465381461dc44c542cd8c4200c4324429185220b32006c48d001a208a0a3c997028e194a33dccbf097f19ec25c440989ba13bc25f437389e627f41c1436d86e60db420448db93fa0e42465c83b0dd9230e0f081b3017d15360708474885b153421648c180da019445bc0d5019522d66768826915f347427448ad855e22ae189857887070abc1c1453b925e14ea3d2c03906360302272c42709c907b623381ec8b6f20f431985b70b921e92453cd9709e1132e4cb89490df2132a0d0cbc303422f122d0cbeb17fe0cb20f6c5a103d915964a38564914b109c20c840c901717cc40581fa91470bf421647478c9619220edc5130e8d074660a8c1703b6074244dcdbb0d2236f230ac7070c29208e19985b5862a08d2287c2b90b6912de0e682fd097d124628b80b109210b4e4c9832505a50de63ff8378858712dc1614237846e0b0a1bec2370a1d0a9e1be82a685230df414845239046148a44cc8231a2d209e4118d1484c7098c41342238446209a144cc39051120965e788249003028c400443583d210d2267c835099d1bb63b486ec8da30044368435f86ae0d7a04cc8370131078e1e481e288a311444cb48958c6620dc2e78554912718c419047ad855e1eb2447c2af062e15da40dc09b1315201e17980f28cc7092c40d4573932e173c2b7408189ea15ca034c08100d1054640384a8829f05440a781b6865b198c19647fb847e0c6c3fd89f90fc1223631381fa9037054440d458992da1c5c461437792d20ddc2c44379863a0de43ac4481983e1202445c2af11051bbe68e8d2485830bf42a486ef039908ee157823a84eb0b0413a48818c422202443c3db08f519161578644910b20c44ca46ef8dde1b7c263482999d620a2441c3130611040e59f81031679041e356865d1011041659e8105020d21fe43f869c91031ab4439887f944a1a82241c4830659194e07580e301d2194a43ec96d0e2e21ba369c7071b65098602682608907218c24140998c460262243ccdf19c21d7c243467390521b4c33948798136262a43bc0a30d2d21d661b82888bc336ec2f08dbc90e71884356869c83c710ec18c81e290e32f34412486f918e2924461486d99d220a2435c1a5034e06da434cd111a49219e4648a2511991d6e31b875a90cb0f6c5fa486387b611fa430c4af0a1a139a429ccc119a5213e67488291a2100160ea80050d911e2e5fa878a902f00140be478b97fe19ec60488168e0334943724583923e246225ccc3304e901a603484b8820f041c4d141e383c61e2a13fc27f137a09f2299c53d0d86160c29945d79b76175c6de424f92d220e42a340998b9e1c02022c0450132093a225c44b093d0cae0f3832b0f151a2e4218969127e1a2a272c41909c9213625784e690931b7c43940ef81de262a422c5bb0cb920fe66f824719c1186e3e6861a8e8f18d43a3482f92da17b434c482d9062151a0a3ca1f028d20ae19783110609207e0eb8433101f145c32e82b10dd915be2b78996901710cc27c474789ea1d1a400c519103d1ec63b385708f1b18cc31a84330dc211543764759864e1ffc18244f98db620ec27c46ed8db613e233ec4710bc9010e02181bc8b131dac33e429d8ece0a720a3c0e301d2051a267c6db0de6133a29dc72302cd10ae36d842a86ef18fc320843306ee1bcc29d41d5982a075460b4491894607ec24881b8828f265c2a484c9028e1bb42e681cc8adf252412044f393320abc2b744c583be0732244c997098a06e2243c7550399114e336866b0b1a1d4c0e643a789120e9a149c80f0e0e1e341494339901e13ca173c80b10021ec419c42c990161ec440082c8840b202c3d888010eb20b9c2c48205090e114c6a54615901e18522fdc8010f6217ea299c80f0a65139e40584e685831ec440082c08a47202c29143af90160eba014c7b100510b6e40587b110021d6416d42878f622004143429b8f62200414d433d901620043d88759067911de3d884768cc71ec44008662808f1ec402340e18f6203821edc80107b5141e4008506801720040058be717f90df6407837c874f203c1d34829901633fa413c80117c920964008be29047202c680429d8e2e0a72262c3e50b9e1312410c997129220c437c84c8903f262c19983008af30c0c4e7830a806319ac2bc400d8062029c006481b8062106a2fcc48d06010a763ff896d0a3217e2132c80110161ec413284e710260a722f2c80f03ea17922ebc5e103be175a40bcc2117d611fa121c8010f6211dc1ed85df048507460e889a28903120413a481586ce0d42409c6d31995203e70486bd1c15202e67a880b19ea1dbc67b480b93260acc67b46cd981e1b320ecc99912d2210c25241d583b207540de4809888a1a62400cbd917b618e631c89908ff70c6c3ec47ed8d8636ca3f5c7130e3206e23f3c48306591f8e18489f1060d05ce09581728fc30ccc04d83048fb30ccc04d83088fa31ec44c58b290baa011a3d3c5190f4d1f0e0dc839f099d1f0615e83008b3b1e1c3be876b0b3a0c223d4c7a90f632bec0518afc8f5f198466b47ad862e026c18347ab8c5218ac0dc47a981c22ca23d3c6b30d351e962f984b488a3) (ReplayFast.packedGroup 6 0x13763ba83d289a71ea42808bb910e21e2a212cdc3075a1092254c96903f61b5a228c3170a3510e646b88c4865b3004196442f93162ca42ea8476884b07d42f283a70eaa0a4218fc31f0bb904465e18bc5131e16cc088441b931201e40f0874888031c4c07843d9962626244c58b290baa16821e0cd9f06710cd63fe84a884eb1ea42808bb910e211d41ed878b17d62ffc13a4327914e3702006c25500190616193857880d301a40db405580be01540c2432b868a1d92034c86b012e01a2139c5bf059901ae0f9806a80ff0c542fc400d932a01fc4cc891f001a1dac1378990806f36f442a803684e326240f087a4839f265446b8831050104c61d7852880ff264403f8989132a110c09886b3001a17b40e78a2d0d31073e2f681310d66003434d413187b2028c28c898b10020ccc15e866505760ae4182813106ae0d34217899704e21c540e741319316145c28983bb08aa09cc20d881f036d03be21c832a80ff26444c587fb10220cd40988949132a22544c587fb0ece1be43c983cf0e8a1fac1b2898b0ff6012c00687f706661e6407781f300fd0cd64c587fb132a04c444a85250e3e1542098c99113161fec4088335132e262c3fd899507821ffc09843c18ff61d9c00687f702621acc0ed8692866b262c3fd8995132e1464098428d83e20a32098c34d0ff6012c1ec844306360ccc28d88d70bda201c098821f843e0a6414b430381420c0a180c6ab0b8a181a140c9950b82224423042719046073a128c4dd0599073e0e78045066a2622103c6bf0461019e41a8822806f36f42eb8857024100360068969133100364b6896913160ccc12a875500ce0d641ad8995091a17e43e08665062a235c0e7841b09320c044c486b30eb200dc00685ed117a13e41e0860080cf262c12a87551152019c15e88bd040e1fec4c54207931209444c58207131209543aa88b9117a0f6433283bb13160ccc0518305132a09cc20d831503ae203a103c207132a262412a8755115217b440389910572123405386b30cca0af4435881504e1081e4c482550eaa262c19983050eb226544c486b304aa1d5415c88b3117222f41ec866507760abc15e88a90bda081c403827308360c5427c81d710d60d4440a8451080206e40ac84d3114509464cb86f905020f6412a89970cca0eec19980a3060a2654313865d04e6075c1284281932a262435985ed0c4e201c092828113210c063fd898a84a3106c18a42279292186a033c99500ce262c3aa8227131209541998301014615e4193825113210a063598949066a186c24a839b05821cb41a54207931204941e1820684a3265c4c486b312b622cc4b182c71041019e4c58755044e2624359825506660c0405280a30bda019c12885f9010622e445481d7026a264414086a10c7218d42ab839106a2265422c8367084a180436d877888a311841b38351024604dc22845818c2606e22afc6dd09610f4e359826a857f262432e868e84df266431b871084d7197434c4111832a06f2085c10b022206f2134c48d061108a64cc862d0e39089602d81c280cf264403389990ed6250c03389990c6e265448f858e84331bec1c2421581420c6c186415d8a4a1bf2041c15d120501ae09b822c80cf0954221855f053a019c03582bf07b2262c02585810106085410c82290abe0aec3328225132a019c33288d70d660af4035898b069a17b41e9880704de0c1424681a5102a09c44c84225844a0a5c1358269083610bc1dd427184e21e342bd45818666262a2afc067132a160422183d91316012c04189890ff6157c4c4898b0ff60d342f688d7100e04c22afc82d132d04c61a68989008a199417c82ef062a0694098835106ce157a2c0c333131513961a684e484b7069412d42038406177c43840678886019a2afc98905e617dc24c80350c0206f40398434842f035421a406f82660e12033c2551316019c037835b069a012c1ec8216866b22540ed81b8824b125c20881250c050b1e2af83f309b60cd210bc33311ce020c1638267042a085c14b406784aa16044c5829d00960f642bc833304de099c18082970776029c0528067120516062c0898889af135c2708a2d132120b64b6882c87df0fbc6dd4065834e01922a8c767112a1542485c429084e113a2c0c98b04aa0c6c28d422784aa160210bc225042e089a40ac1cf092a0c5440a8600905b1c5c2ed407f932a17b438f882d0d361fdc47187f900fd24260f486b3018112764ca879b05fa170424e407f8d6a1a9c1d088d710621c7c467807f11ba249c3c448078786081a195c3bf0655080e23c82031049022e4c58051100d020e041808b052d241e03381b6920b01140db45f9866617e2481c15b036d221641c86948eab11144b489988d931ab428c86988a3b332c290851d19be33843af8cd70eaa19843648797983e0a223a3c92f0b7a1d1c3cb475d8eba2214433490181c22ca21cec4c9143e0e72225c44b04c1170e06f85c3059923fe4cb8831028d23f62bc898a827720743a2410d8276043422a48fb83f621f22a5c54b132123e601f81bc8fa3262458987d091ef33b429147518fce12142d042878b420a1c24287e688a71d4422948f5863615e2455c65d1101143e06e81ca855b0ab4455425184a2143a479c6c9054f000c0ea4283854e0a0a478c7bf146a1ef23b9c3450ee523be0228320820b)) (q (ReplayFast.packedGroup 6 0x36ac31b896900ee1ecc6998d1d0f6e351c6848785148a1e0c2ce832f0666332c031813709c22ffc606859710ea198466b8511075e14a402a8dcb0492264c189857903f618dc0208775132901564c48b130baa090c3c584b9197e05e466988271a5234fc38582eb00aa19ac01886430c3221b46888d251a761b8c3838db30a8a0f0427684e909ce12bc063828680ab2c4c594898b131217541218dcb132e0f546d58d0913262fac20d8079084611fc5cd80550c3619fc06284af037a077441481d90ab23444152809080c7262c1998ccb065e30ac59480e10a02088c005820317f213041be8dcb076e265c1ea83b300be110c6fa83a3087a11045d88dab0c6e07ec4b48993062634240c0822d0d620e1404a80d7013a2cf40c689a31736018c0cb8475178a0f6c5fa8c0f0b2e21d43308cd70a220ebc294808f00821a3c42882410c8633b44138d291a7e1c2c17581130d66262c4c9807903f1044e58884d3197e334c4368d111a4a34ec37187071b6615141e084ed09d2139c2578bff050d031e20d8b9a812314f469284e71a7613a437184ed0465023e4c48079018901be6e5899707aa18dc3c2878303f625a403b877d04921dac4c98313005a1bec52287870eb61a7c34b898903d2028c1dc85850b3a0ecc2ec80c50846262c02ac99705e6035c02a806e80ef1df46e582490ed6264c189802d0f6e1bec3c287870f0607cc4c7898b0af207c40f789bf0bc610f41d983ab076e1be41b081fb0c6e21dc09b859d0d620e140bf832f013a15b2038c20f059501062f1863707a500b6047898912d218dc3c1878500821a3c32d81fb0a2a262c05183d3005a06a43be876b132629143c38dcb062609242ce837505e2044c40e84a5076e116416780c7132a0b941e386550f7501060208994807b262c199804b0079010641c8dcb131e054c0d483d50c6e25a43c2878303f6023c4c4851503e6262c020802d16221ea428082230016080c5fc84c116521afc3628bb118561df46a3876b1a12264c5228787196e0c4c124837d0af2110421e84431bea1294236891d123602445f5842303aa2fcc2a88d1d0b1e21d46cb86d902020b641708661048606343c5847b069212e45ff804b197e11fc665851d02f21f9c66983af104e12bc2948d2910520aa469f8d110e1634943618d3b0dc636746da8545067213b4274883f09cd00b63c28783011e26246e581a90efa1dac4c9878700e204b41e1802c80e318dc4b481fb1312262c6e5868f07a6028c0eb807100ee096408980c7076e0bc2096c077132500b60388dcb131e0f540a9863712d207ec28a81f3131601042c78473005a075c1e9402d9b9609641898663055a08440db83b30059044e0518dcb07460bc2063c6b31b96263c1ea899511ae16ec1e3820d0c0204dc24c8683062613e413b819a811f06a43c287830efa1dac4c98a450f0e01e44b481fb0c6e21e46e58993062e1f8c40e84bb0952262c199808f066e0cbc34f83b9074a07e42ca81fb132625a431b8879074a0ee46e583170fc60cbc19b833303f21afc362881d131e0f5421183b5004e0b3c063803b132a235c3018601073616ec0dc84330226372c3a1874b11be04b41f387bb09de119c1ba865f0949023e6e588b11176023c10d459592d218dc43c8dcb13260c5c3f183b9131e0f543238423004d07e60f986370cba196c29b85951b96263c1ea804108e607840fc45958b2a16ec4ca45958c02235c4ca41f993260c5c6e5898f07aa25a40fc8683026e0f1c4ca41f99326372c21183b5037a07640c6843d03f112ee4c989690c6e21e41dc8dcb062e1f8c4c783d5131601e42118435004f03dc06b80db01aa009a211c993132a20e41da84bb059d0ee66e583b7077216121d2cdcb074a0e8c2c2408f82261d0a043c08f010e0e12120c5c90b2906260c481970419066e0de8187033608320ecc99308460b8433a418f831e1a0a0d4c77d1b9609243b5899306261e1c39388fd1b960edc1d586370f0a1e0c0fd89690efa09244cb88430ed6264c5228787016a262c38887830c6e1e140fd89691316265c5228dcb088607641db83ab1086145428b86bf0d8a1a6435c81a9131e265c421804b00d615ba0d4c71b11ca090426488cf00d606a40cf804d0e391c464c484330e211c9e4cb88430ae60dc238ec9a5101a1d0a388c9971b960c5c43c86db0fc6207447282410e860134089806b0d2d1c3e4c9841f055e0b2a134c33304d1155e2ab88c68dfb01ac0bdc9dd02f51b764a484ef0e890c26051851906111b6e18b87d88d431a844cc46c1933225ac3be86a184de292c31744a78c5a2484253469b8e1e06da2a5c9910b1a18842a543b588b2107c252437f8d820dfa079c3b501e60d9440e89430efa1ee22f2c5e5038601740298182804f01441a4802703791a4e3ea87dd134908ce6d587071b660f0210ec28704661f9a102c2db09da0814105c46b1a11030e105821c806b262401a80f90185134e26984b88c4f20441e7461b87b21f9c309c63d022117e669e86e28bcb013c02b81828bbb1a3c4c445bf93120c9401780be8b670784393458f931e061c0de81330d05100e1a281b906d6100a27dc92109f624621a3c6c5068d155e52688c4840714044c78bb11772080a2a8cbf31322303c2cb451b90221c5c37c874289f306544c7405f932e04cc341805f0709) (ReplayFast.packedGroup 6 0x7cc34b41c188e620945d8847481eb207407a89f9060906ee0dd81c1018105ee0bd898e8d73204409f46af8bda1d3a2a4c1cd0a922122354c8870a0e12e2211c6e3084634ea34ec8710bbe0382302c8630bbe11fa25ec993125e12f20abc5c102ae18120fbc1f70fb61f5c0e6468b8aba10da229c4530061147e3bf851e8a0f2ffc43140e181c220945d8854c879b141c1e6468199de209a330ccef1131148e67785228c7733b444c45118daa1442312c6d519b117ee33085108a3b198466c428998420a2225ccc210971098e1318bf68447088c5fb450184462fe2005c223001511ee2fd847a88ff17ec23f44798bf62fd2239c7a908f10e0e3d4850081c3038423c40b181620e0a0adc7eb08e5049609289888247056c091440f8ef61472020c04113310ca6075840e819f036406742e58c760ca205ac0b505c9019e3b4806681031894040465b8492110c4774597996e19ca101cc2b1762098c4c88bff0cb6240411b82030b2d0f3626083cd046d165e2cb88748ce719cc5d882628cff0384280467d88aa0a1233bc96910720a12339cc2b06fa19cc10180e116510d861a683608ceb26445ff848509f119ce0058bf90981165e5fc8c0d0b2d00a64c58b290baa00a2335c2f30195197e1318beb00162fdc260465b97fe2644005850b098212145f58bf68bbb026c05185dc825f0a6c097465386ca1af447845b384aa1f8209ec7cd027a23c229cc98f03e604dc37e4377847e222a196c31b04920c1209fc4c5027d045e4b481171329071e03c841f038d045e19684430bb6028c08b846306ee264a196c96910860a144ca41c7834a1a02097c751065904ae29c8422806716cc0f0812b037a0bcc019412780c2071a091c127025e0d6c0914647807600e43004505932a24bc28244cb86a2048c09b84ca898b13143a143b987722622321cdbb1b7a228435784928c4719cc43646158f0e2662301c7170f020abc37b87f6882b110c1a68414895f21b44148813095d160e2c189928bff1f9c2e4c1790c3200122e1c9930b0621aa2dac9990f0a1a822cac98900da09c22c9c5ed086d11964188464894f24fc253449b893618122c7c2dd05ae06321ddc24908860eea21bc519086d03fe59f8b3d020203fc28645898cee26421c8c3e107aa21ba114c9990ed608a2116c2bd0ed60e420bdc17b0459109636184248b070c94038457d81f200ce01980ca89c30c6c11f87e087a303dc390427780720f0c18d824904ed0f362a88874840f13844cb41d9932207643628206813b0f341e889a280ab027402a456d892a180a254c4a91a61147e37c86a884b70d5412d4303862e0c0a288c5110a3e204c66b44758f5211d212bc2af04ad158635684df125e0bc22a2c6630b6912ae4b686c887af2ee4438431d8c62028411d41b1895626520d5c1b102e206ac4d242ed87ae0c7417644018a4a149c200847284af095c36d4279851609e2282c995106a141228ec8110de21ee227ccc0d1845139e44b889d1349139608180048873115421c44938c32124a271c4df0ac1129631b84a489c315241ce419b833626620a8c95b0d720542269c9691331131608f874c896725a4442449d835212221c1c8d7092a0e0a0c4c189031a268c0ce820c85330a6424e4071932601e420f8070895712ac50e84b28977171430540998be602620f7c1ef133112a63498d32872723942c4438d9a3a11ac6928d3f1a761c2c37182eb0c2902ee05d838d072619c20a5c14b02ae19221f4c5ed07d110966d9853f08491276108827c893728842ff41918e8606443a5440980620bf420481cc893313bc3e687c4892716b42628110873b0e744cb449191ca10cc464447383721bc43e1446d88aa151a0f7c83903dd114637587448847123c001805484d725a4135440f85fa1bac3b3862683df24840f7440b865e0c3c3f143db86b60c520b4c9950b8a235c0b442ed897a0bb403d80c0819b124c25180cc8767259c1d943c1825a190a1dcc09b0bed0ece38c85db1329066e49f819b145612821d8c6e3115e34f21d5c44304aa0dd21d4c71511950e964cc88db081d0e8e3b588390b050e0e2ae860085a310440a082d086eb0abc228437393320dc422b436182a6172a1a4c6990d3a263c0f9804b045a17ba19cc5931321098e1318bc3044608ac5cd89e11789097e4c4803b04bd0cae311874684831e6424e40cf81a20902013c0cf004d0ca605a832a85e303ac2e142e991862622172c0b70921017e408805e85b313944cc42c787861d720f5c32903d502063b6808084b30e0c4cc424386e62662119c5190ca507e6452899883e31dac34541ef93321294522840a83b70ec44cc41d993220ea427141a98eda076a02ac0551a61066e24d899882ff110c12488ac82f3007400c8110825b008c00f811082270ba469d8d3d08d63424274407180e2264a063c72905d102760f2848e812b249c49589a481230b1c4c4408f933221ac27940779b7e37d433e406f84aa1b6a031c99300f20b2c4ca88390769017e40e84310fc5015669986d90af900b60168990808318b449084a4805b263c01686f90c6e1e143c189691316010404d80a313121a3a020ccb7185601bc59480e10a02088c005820317f213041be802d0df6372c3be82490f0e1dac4c98313131615e41db899707aa0ecc02f84431bea1bac21e84411762)))) (q (q (q (ReplayFast.packedGroup 6 0x12fc65f86d519a614a42a1886d1a5209741c642ed90ca19ec4c487fb1996334c68e8d470a8621b46948d3f0e160bac14986e31a76349412ecd110836341a0b6c7250e5e21ba0aec989013601ec138411982ba047408c825c82bb26244c5837301361db426a8989007224bc35585c502da0b3420d81e105fa1b7c17640ed81da047408c825c81db03b44c883a102ba0dca076c6ab0bda19bc076415d90622394281876702ba252437c881111f612641a08206874326444cb898b0cc6262404d831b00720dcc0f7825b073b06ec18a83a4872321945d8847686f71b3c44642c781da180212ec8d704b909e6163827886e70dcc08c86af1326106c4c5437386e6262c20d899286e71aac2f6866f01db03b4225825e86db264c1578989064a096c03c807113120284138434187aa068e1a681a284e7265c472882084c3252427a851e800f1a9435f8669000d097635585ed097507be4b488390ad1068e0a986fc82db037c075827282d326542f688d70b8a05a42af4115932205b408a899501320ea432e419f8cc60c520b6c16d0c4226420b7cb9b0b5a1bda0b6c13b0d5a21fa08ac16d0a32045c0518993022a08ec122824b06e105b609d89910c421ab443f4167895e34420a3cbb90d39047e4b481ee822b26444cb81151326265404c813b075222aa004c8190011045635681150c56144c09d887e822b2644310816d132218841bd899702761ab408f8755088617444398391022a07ec051898b07ca059c4728433028e219a0b6c99912d205bc28b816c82df26644cb89690c4204ec35686a3022a0dba0b6c9971332210c2b98372828f265c47286f3073a067c2b785cd132a051c46a885d10b205b408d811d098a203440c858d000e0e820b6c03106d9047e157899106260dec4cb83e90146145c11d8577046a0f94126881d0df225242bf856f0ae623941ce811f034617340b6826102de073425682b109de0d043dd87df0fa61d8412e850887d3264409d8880872318a42f985d086f7264428c8881027704ec3108990832b07940ca861c86ef145c289845486df17cc1b942ad9a1222d200ac017002a18c4156436d88d207321b0c86d0cc10826050888e82f7028c34c413b827626644b481ef132904ee09d83610eaa26540a5403d830e123401e416786660dda0a5c2850f2a0fa441d865c82771ab44ca81671322262c104899309be06a409d89910412264c0d489950ac2137c4c586c502ce0d840f986ad009a02640f883910cc60ea4472843303f619740dc886f01da128c4ad874704b60c540c2824502f504ee4cb814b0cc60ea40fd832b0cba06e407684a30276096c18a413b89be262c3568185048a24bc26f898b0d5a171432482cd04b6193c32686eb091a04ec2a2414b9326137c35685ed11ae171419586c70cde1c0c10682b1029505ee435836d02f60dbc1bd81fe830b23d40c244a9900206121c8c56109be1ab42f686c70cd908264c58167115a091412584a9132e08244b48370841312a44cb8167131622b4125824506e20d844ca899102ce262c45684a9132e15ac12686ad009a248425987850f0607ec1c88539041209aa2b5c6ad070a17b428986d68953059c4c588ad049a26541b0883111ca219c46b439f8952123a0b3c99506c214644b689910d7e1b142688167053a1c5c40887210b0204542f981fb08aa0e7c0ad86f10ad60c4c3fb86270426200c34985088b0325b4364428d88520cdc146438591ae17141428795107616020b3c519132624bc3b387ff0ac21c8c1c2816685c734c41718d328c7716b40be4543916a18ec683886d115a334c11f8cca898732fc3404185830a130a233c4670afd0d86221854312da092445988bd12b6258c4ca874507860d844cb89910132262c0bf89930ac206a403381b909461d1e4cb882111fe0fcc2044745932a150c4b68a250d5a1c0c4c8898b02fe264c26f83a9065606a40dc45438a86264c3a2817f131506765e18bc5033a04123a2c51907d1150e4ca83a90a861ab434c81150e8a26422a1c4df0d5a1a3432e832b132114ee43288868297264c29d84df125e150c0a587230812264223ec47d095d16062ae85808a77264c29d84df125e052a29dc53b132512a630784a88e8b17cc0d482b1101519b649788310b8a235c324866d0a911a0631286808e5b237c46988c6870b046c08c83848083266441980408e5305543644555906e1552342c8310d9e07ec466885b0d091c9e40c880d0a951c864088602878311fc3f38cb7109a0f0413247138ed62462211c4231b39199e59485a0884b34a42958d3f05521c2c21245d98d6626242ec83171211153e03c86668a37239428d451d82020442271c5f31189106633a8beb0aa1100e65f851c870b1ab42714371933221ac121400991c62514004436b80f6153c06440ff88ea218c3f38ccb109a03fc13240d381a6265206cccc108f9034e06980d9016e0dc2069c36b01a605fc4c5436b93261c5426740d3816e034c06c840313220dac42589410ee6217c47287130de622242e686b88703265c1c089fd070908962138419082901860308224843f0f7c0258333043d1c7612488f48e3330ac43a47119b76227c6de46fd87860eea317c9990f0618ba36ac8f70daa148a37bc54d10c5124e24988628d0322d434086d59026334a34bc0d101a619041e944738c72) (ReplayFast.packedGroup 6 0x20ec07e892f0c421d3c46b85c50242047c03e88090ba204e40868649059a193c32687c911e101f60038991017203f44cb807d0bda1e54142883b1316206c33b874f00760c5c03c80bf020e18840788404820f0c5c0ac824b002901f6003828510761e54355881b11ae17142f681210e9e047c18d892f0c4200ec0dd811b045a01f416686df0f9212f203ec03b00fa04e420240fd9a122e6c1158b2901c2140433a8007023e03f461588750d5602e44c886210406262c2ea87950bda0a1441d8107162611e425f82d31a8e1d3c4c98317103636ac33b8df70076235c2e281211b9617dc07b80f91b2e178402a826881fb02e44c880071316188440d8993062e265c33b82d302b2092c00a40fb903a20443d640b9817224bc4c888d70d5617142f681210e9e03f407d84df0aa6158419582cc81f72ec42f180b901fa341c46b86ab0b8a17b4090830112b6258c07d896d1a8e001c4c88485173608ac59480e10a0219d45ff898b16261c64005850b0586175423c8c2b097e14441d7816d0a561aac46b85c50bda04844978251103619dc6fb8ccb0e9e00ec6e5831b1a3a34a469f870b05d60a4c3718d3b1a4a344411c8287025a16b40e683fd0bed03f6003896d0bc6206c33b811f0eae13cc0d381a50c6102e62f18007023e264c4b6881b0eae19dc05c899681f7123c306839e8173262c125801480bf204407a4007800e110c08f4007800e00344c8805f000e03ec05c898a81f726644a18228817302e44c88007105a0d0a05cc99706821714355899707aa0a3404d8007125e017c4c8831b049217b446b83010c8e0484300825102ba264435585c5125e0944124831b132e0d3404d86210ece204419a8329039a00c416681e50ac2052430781d901de0ee412983cf01fa03ec05d80b90df6242c1c4415d8e3a03d432d876f0cca04d43c781cd0b4a1a0a003c9911326001c4c58255062e16cc1ba86c0800f262c00389911326017c0ae82af022a146c38e40079316264c18b805f1322026c003824902b315e43ab82b30d41001e4c886c100be0bb40ac813b000d05664c8805f05da1c5c124899713221b041a683d50346235c35585ed0b8a264c35f86c500be188430086070242011440883170692149c29285190fde0a5c12f849f0842113422a846d11be06540ac89930d820abc37d84fd06e10566313874b02d605d40d8876102b20a8a1a4c9910d5617b402f86d685db17b435586210d3d017e4c5896d088e138422382ed1322017c4b683438df218842c3811501360c6c1248045064203d40eb879311ca10cc3a1405f823e25b42238993062e16cc04d82ed055e1d5c08a805f06850bb6176898a86570bf41e4425181d20942176c09b132e25b422389910e3a0cb440e811f02fe0d0415e88a9132622fc45c892f0f1e1aac2e2812104a205a208ac115000d0a5e4a1877d09f5021e04382f284fb188416940ff999632dc07f82478b5a0f020d8c5c511ae191c25881b1125224b4109824704f909a668e82ec80831d54221804084cf08fc441423d84ce0a5a10fc6ad09be06a41d481fb0d321454195865c807b0f7c4c5804b047a08fc1998993043e137c49781a9007a028c28b837908aa09a42de85f3096a14e428a42698cba0ac4215423d93160c4c15786ad047e08f419983df043e0c240aa8349026a264413484d1007905563aa896d0c8900f61ef898b00961ab444086d7069207cc0aa81fb026a0f2c000803c87d317ac36541098ab2042444d43e593161754594842f0c090f6e24987e687931b7c22e411d8b5a186408e430b863210ec18543a1967e168c59e439187f60a1a1c6c3ef0e2226921b9c83105090bb6288816d075e1092170c6290be612aa169c6ab12da20bc26688eb0509005600a8370858f332c1e0425d9312026c01c831b13320ba42ca81bb0316103211cccc119a6188a0f5cc170b123052011c0230042116a0d9c0dd01be121a075c0e901d6121a00dc0190036116a0d7c9991066129a0b6ccb70985047e4cc862d023d05764cc8941008104a62c782d2823b1ddc08840ed9326069415b85c2800f03b400385ed1312206c3a7831b023706cc0d7823880eb264c0c68417030e01d417082ce82330f240f540ed93120c6c01c800705d2262a014c70b1bee14ca003c99101da26244c580290df22394418811906e60ea404c89490252057408d811d0946001c15881b909ea1e4c478880d0e6a20643e5816c82bb2624076898b06e600a447281190252026431083a902ba07ec219846482db196443341298cc6026c38e865b02a60f6c09484ca82bb252437c876d09ea1e4c11380a90e560b02014c1190052264208cc6ab0b8a235c2f68121058d00a64c480ed13160dcc0f78df7132e11ac3fd8b13070600a4594869d0a0234746658597196e16a41a08c2b1b962ec421788650d9a21d42fd87af02321d7c47b852905d90466589898906e60ea408c8bb1085e07ec0f7816d12b6258c65b80ed1312262c3fd8ccb18562c4c1c1802916521a7428085a910ca1b3443a87af0b2e17ec4cb83411b9637dc310837308d6347449784bf197e1aac2e286d50a520bb4670845302ba19220b6c0ed132e0d046e58989131630ac2d48df716260e0c0148b290d3a14043fd8ccb0baa0dcc2cb8cb707221b3443a85fb0f5e05b4670898908d634743fd8ccb1a8e)) (q (ReplayFast.packedGroup 6 0x9f600d81b30bad082e372820b04e909e641e84e284eb13ac1d842718dde04520d0cd1d021d040e5f589a303a20684241407d9652262c5f58b111312040c354807d0b61099631e826484ab2fac5cd8bff08fe26442ff85a080bf16ec02f419f84b6067a09fc81d066604fa10fc35d0461017e2f4805e82df19043c284a081d32c44023810117d62e6c0e08bf30d520954074811c825f04bc074833909022e6c588898902de087a12acbeb16222e6c0e08bf31312011c31d86a880fb01f423b41d9865e0952097cb9b162211d45f581c117e63024594812f02f2186408e800500420764240412f88ea2fac0e08bf3181204ba134c72b013101f60f58816808f2fac5cd81c117e601f4023826680ff08fc331807e84cf16c431e8beb0d5216c4132c339023902ce2fa80b2825f218c097425f8d6617b436b404997d603845f9804700fa1aa42d8804903a109761998266825f2ca44c58b1113121204097827484ab0c3c18640e397d62c4423a886301c62622129c5070511094611c8d10843b15646df412f87421392071c21d01c604ba004c999001222b211dc38f020908be5f586430bfa218c19c87e682ab1b9411c8868825304a40aa422d996e0992114c11b0a820ffc6d5421f82fa11fa101c249047507ee37285f90db2218427441f592d2115a081c6a90b6211dc08181d4825707ac095412f97d61f9c272812e80ef370c6ce8daf00ed053e6d782831b8a053a03bc11b00ed066e4cc877d12ce210c0cd41b581f60a0a0cbcbc3178a01240888197036907ce423857282eb05d40e041ef9b960eb20b4c47102d10766431851d0c0906fe6cb859e82d302ec0b441bb9a3a05b42c5870b05d634446cb815d9a3a36ac69281150e161fb42a081a302b906d616b82dd134506c6274814a834736ac4cb8dc31b8a36ec6de85ab1b5e0e642114007800e26520cac6c50ac906360f9869e82ab041c0aa418b8c221a0a0bac5df07ad05ae05b828282bb03440ae4169816e0a42014c5290b160aa4014415d85220eb405b41199b3a04620acccb70bf505561418dc3029f0eb407d414d867a34f4173414b9a7611ba0a4cbb9104904e62788dc082531c1c29f41238e0e36d208dc6c30a7d04663618db4822b34ac6a0410f9a5214b2005c00b0a15043600584c0820f37d427f40fd9bea07d207dcdf5074d03466fb84fe817737dc0fa40b79bee0e9a03dc07b071502d606e8250816728941b740b1816e02c2054c43f0519027e2a789928133145c1f4408b834a048a03ec00f08f501d6071832880bf0344172403d8e3602d200ac5e30e71003e0e084788013092c00a4007801e017c01e8007132218840d4837b0955001e003807d001e017c01e881b0012047c07d4009932215840d480990c421ab4418811f11ca1be41d4843310ce19740dc81fb0012235405a88091316258c3a3811504b61d0c40e8544807b017c007803d00ea264404c84d10e3d01d601e824d023e264c15780bb0db6262a01ec03d0136262a01ec0bb13260c5c11f807d0072027c14c899100be001c08f800f131602ec02583330a3201d4356883100fa18844a4803d09a221cc36b872903f607cc045877b0dea0f8434284c8813f02ec11f807d0072003c08f8993055e0c5c054826680eb047c03e8993062e0abc05d896d0bc602cc126822f05be0cc408c80750aee028c04f805f0d5a0a3c14582950e2a1c6c13f87ab041e21fc0a78678816702ec03e805f001e047c4c9896d0bc60abc18b8577016608fc05481548177001c0078831050a264c05d809b131502ee08f85e3055e0c5c39c80bb131503ee3fd898a8153239413c407580ea264a02fc0fb001e264404c811f1316026c02f8007001e20c4472886711ad017e12686f9063610cc02f8792801320c4472886711aa03f403389911292188443781fb010213d434680a9001213642a5872708cd03f641888d111ba219a07dc07d1326262c04d84068177003c37c88e5023e045407d8742801f003c07e811f1322188405d8445043d02ee07e800f053a01f401c831b1036265c08f898b0cc6096c0f0831506421514318806500da22da007c98b00fa198c01c831b013603f44c881ef132e047c083843b13f210fc12d81e104e21dc42ca825d077206dc007848b037e06d40c58631084e02ec061818d029a06f2083c98b00fa198c01c831b013603f44c881ef132e047c12d82e9073903f64c880fd020e1344310811f13260abc18b84ab05c217d422a815b0426153a083c07d023e0db44cb40fd81fa026c4c540fd9322188407e80070296047c03e836d132d03f64c9811f055e178c2c280fd1072265c122824b06e101d603a8417025103f6003811f01fa111414240fd800e19dc08f8993055e265c40d8585048a092c1b840b98ff6262a03ec007132209f403e811f0ff6262a03ec00701fa17b43a788e508ca043c38a807d06ae0a142f1896d020e02e44c84107849a047c4c988ad131503f603e835711ae1aac2e285ed024203f4497816904a2264207ec007023e01f44cb856706ae0a144b685e313261d5c1a9867704960dc203ec0070bda1d3c03e837311ca178c232810f0e2a03f408f8463103503f64c98991017324bc41888d70d5617142f681210dfe094426a82f10a9101f60038991017203f403e81a9070901f635580070bda264405c8795050a) (ReplayFast.packedGroup 6 0x2c441c189891322264c0be8bb102ea14045948c2b12b625a40168445053a351c035846b1a3a341c6d5899717d615441e6887500fa0af40cf8b9b08ea01fc6e5834d001a0f543328ccb02b202a46cb83bb075e0efc29482a901d205b42c5870b0fda15045ff80a50472344469286e50206068c6ce80ad015e05a46d7821c80ff265c016807d033e05f45d88b9b08ea30ac59480e912d200b42228d97173626244c9829d1a8e32dc0ae40318c42264c26f86b3125e1714324856111ae06a42f6874f0e06080422a81b900620bf41e286df08ba192c29a888080970ccc11f807f009615e2052cb9b162226245ff80a504aa038c49b8b3f167a169c0e440a597fe2e6c588825501c62cfc080813d023901f66158b11070626244c8899302fa2ec40ba850117d6154443a83cd17e625a40168445053a351c2358d1d1a0e265c03e834d04920d0400683d503fe15e45cd8ccb02b202a4213831908ea0ebc5ff85291812099c0b6858b0e160bac59480a7047234446928d97020501f66838c2b070626244c8899302fa2ec40ba850117d6154443a83cd053a00b42228997014a0d541a9848d046a0ccc0ac83af1996365c6e58bf312d2351c2358bff181232dc091812f0b5201f2081c6e51b56265c3f68541034636740b48daf027236fc276838f09d2041414a40a797fe2e6c588819c814b00b44cb817d088a25a40ff8bff1b962c441c18beb044630ac4c48993053a351c2358d1d1322341c5d8817508322fcc1e688751812040c4e780a5014e053c0d2886b0c62030c5948579061606146cb8188830b2e6c0978511075e14a40258ccb037608e4071851d04a9053e6e58103014626244c9829d014a00b44cb817d088a25a40ff8bff17d60e0c5d8817517e630246158223083221d41e6895b1a8e2644035846b1a3a17b43598d071b560e946cb841d032a00b45ff8beb07062ec40ba8bf31812088c20c8875079a1af46e589930752235c0be895b12d211144c4829d1a8e264403581a908d617b43598d070c661b84219803d092a0264594814f131226444c983a90dc2125401e8beb0706088c0ba83cd17e605f44b4802d088a0a746a3846b1a3a1acc6838dab132e096c2d4863100fa061428884db075e17f40b68028829f2e6c09780b10ada0e6c28882fd075e068411f84a90e7e1d0439e8731141a15c446482d10f22053a0cac57b16521afc0c48b9b025e049428883af034208fc2bc819513120e342fe859b07c506560148cb70985062659480a5139e00b44cb8bff17d60e0c0ba8bf31812088c20c8875079a351c12d85a9091a18c403e85790a220c441d7804b005a265c5ff8427085234746d58b1102da06540c441a19a3a14a46d58ccb0341040e016899702fa11144b481ff17fe2fac5888383176205d45f98c091856088c20c8875079a109c214898913260a746a3846b1a3a264468382350666332c0ac83af0a52078c0d281a70c622ca42bc831903da365c08141ed973604bc0dd819d0471078e4c98c2b005a265c0be844512d207fc4c4829d046a0ccc1d28d97083a341c016838317d6088c5d88175083221d41e68159075e332c5ff8bf31812264c0be8969088a262414e8d47132211ac081812f196e048a0cec0e3033a09520d0c16d037600a411c83ef0519040e594802d132e2c441c18beb044605d420c8875079a05641d78bff17e6302421384291a8e34746d585a900fa040c0b6819588ee08ec014417d932a264c4c883a911ae262414e81a90bda1acc016899704be145c051865d08aa19f437085b70b760f142218249131e145432586550682195c090860105fa14c429788f1096e1f0440e845080970f7c025817d0da1062668e85291b56265c665816d037600a413f8238820734742948997033e365c1a08dcb03c6351c6d5823506660cdc1978ccb02da06ec01482391b7636f41c7839517fe040a0bec2210479057668e899308d6341c0e083830a022fac1e6855110ea17ec1d78529055226546d58cbf098600a40ae8dbb1b7a190c68888a108fa265458889890b5605f433341558ed620e448f89690d29048e68e84c30a5636ac144827d0051047e3e3880d100a07b2035c963032900b64cc8969133226540168993123e1dac1378990805b00b44ca89990ced00b614b8ccb023e263c4c58b2918562ffc4cc899513221a8401686c11a8e092418987870af21dac6848441087a1e0c2da855d13120a1c18486370bba102c26e85151a3a19742dd864b182e0e0c5d8817517d6088c1e6855110ea05641d78bf3181216c40b681a116220e0c08f8beb04462ec40ba855110ea2fcc60485b102da04dc4cb83d5132a262446b83b700d61a0c06b8189167a0b8c23b86050b161f9c0aa8122848f332c123429793320a5c31b8990852f09244ca899913160ccc4c886a10b6a1e0c2ee859c823f047c4ca4247848e08b214acdbb1b7a16ac450839711e60b1a149c6bb0be21c0a0cac819032907d60fa8998851f17344a4889111ca20c42e3428d97fe264458889890e22190c1c8428b8db21b92144ccbf19a621b40dd899484ff0e3c081422f933209fc25041238e160bac6cb8122829f215c26341299136037411741239b3a048c094822907fe041c6d5814e83b7266449f8833123e1dac0ed4287933218dc2da868e825f2fac5948bb1025e263a13fca4b08bd))) (q (q (ReplayFast.packedGroup 6 0x70a003c0070081029634181830bde0632028c5e500a217bc05241418bda029202ec3ed07f2016202bc05700b904ee111855109f2184c1eb41398da61504083814f0401017602e81c2824f2fac3cb826504a504963c486d68017002c086848517d6088a059c09b07a1026603980f70189025604d83170189016e02d81268123264c18b809e810306640c9403d807a25a40148117132a26241f58138807b017c01e89951312263c1a086b30bda235c04882af057a264c1d480b3010102464ca805f007a0d34124898f0682235c2f689890d6600a441881ff0d7a26440c488950122017c0bf898a8123264c0a881a90df210cc47283a900d60a3c4c5865d037215e424a856d01320c7c0a0841105a202440af8889019a265401482c102ee1d4c3958163012a269432881f6810326541d480290df220c4140898905fa26444a488950352089c1a58169037209a4160403d931202044c881a9005225244ca88310df223941d4857304e601ac244865d007a081c26d89950052262435988d7092a05441f982f68167049442281208103262c4c9805f131205fc4c88188808302044c48517016601044c98029132a20c449785c511ae12c4282887b0cba1eac2aa40b3931201044ca80290102145c28989930df226444a488e507521222020c995005202cc4cc893f0102028c09d805f035e010439940b38102028c09d805f0886080a040c029010226640f88081133218b401489890d5a05ec3aa80b30d3105ee09d8993062602044cc862d00be0924014898b0af20acc0fa4081931e2644014805f03360d040bd899301020d3c21981e31329066e4ca817b132624bc4c484df0d5a00a437c88e5075226444a4856104e601ac47f849d007a0b34204885d02a20fca0bdc05f027605fc4c5413b931e05ec01489890a3625b409d819c82f7017c4c782050336017c0bd817f131508164c9800c81771fb405d419b931214640cd825f1321078e01489890526078a0cdc05f0336017c0bd896d02fe262a0cdc993001a263a0bdc98b040a266431689890d5a00a449f8843033602cc4b4876302f60972102c999005207c44c941958542038a05dc0bb0b3e0654102420f800e263a102c0b704030a443aa82828377214c150884e82d31c6c21982b109ea1ef20acc81d10220cb2073cd0710ea0b0c0ac813102da162c38582eb10c61f9c6cb80e6829f03ec0dd814e82270d84081811302d1072e40887b081cf341c43a816d0392045406e8cb71a0e264c06c8175022a039c0e541758b161c2c3f6854101a20a4405b812f029e190c2cf86e510c605d20fdc26107660d120c9c193037905d63f3817483df332c3d081b4827300a44c488e50bda04e20f6c433049d04e61278697086503ae01180eb00360f6a091c20f05a903f6091854101fa04e414140779b5201da0ddcd970b3d04f668381c91a4a06ea03bc6d3132a365c1ff8076827303ec09e8d97027105e62d885c902f1017e014805f132a2394126883110ce235a02fc9911312017c0c441798a7605e202fc98b132226544c4805f133207b44568755009507b64c9899511ae26440148831131217b444a819f835212420bcc5070971017e4c88029132a20c44c4805f0bda1acc4b486370d3209ac08b862e8037008c00d81d48227162c138846b033d029e05382711a4a044a02ac20509d205e430c805509d906fe38581be8377341c0dd41e380ce06e20dfc2eb030906d666580b5196e16ba0d1cccb10a6068a0b5cbff0ae905a6154870b0369059e1b0810502d60aa4684853d08d605a206cc0d902cd02be23580ae836b1fb408d81b4837706fc07381ba8393332c12841b5820e04bc0da41bf9a0e264c372850f0377332c0fd417581b2059c692416f8f5e16bc1b0810502de0aa4684853d08d605d20b7c84f020609c40b741a3996e02b20b5c361109e040c138816a834332dc0b3419f9a12213a0cec5ed0f4d06566df813c82073474081418992da164a0b7c2a90a7a05ba0bec10f116a162c38582eb10a6213c69286e50da61504068817d052105ae154870b02d50616369854101a20a0c0bec0b7037e053a0b4c58b01a21c2c0b4828282d71fb408d80bb025e05aa0bac58b02df0344385829102d31fb409780b6822b349408a870b0fda08a40688291016e04bc0a7889b0516167a0aec38302ea263a0a3c98f0cfe051a07ecdc501f9053e6e281ee827b371423840bb9b8602ea097cdc303dd048e6cf8dae821f330431240d19b960342083cdcb020d041647b810e8207148c08740e9875e043a071c8f70a5102d62918528815f148c295400f801e1b32056c4af0cc102a62578d12814f21b468940a583d21a6203fc16f133101f61ee80a8805300a44c5402d90ea0f340ac4029932201f403f802d005205fc4c489690096265203fc07d12ce26242c9407d932a01fc4b6807d005200244cb407f932200a401689890b2605fc025407d805a2624222899508862644025c25f06ee0a12018c7ed1b56367c6d78dc5064e05a2014c995131e26244c8899302fa0ea45d88c2b12b625a40168445053a01ac2358d1d0d66341c4cb838302ea01f426f86210ac224bc2e280b50c9232dc2438669005217f408f838c805300c41a08dcb033e0e0c280810d06fa351c0168dab132e096c6cb804b199614841d78029116a1ebc33a887480fb) (ReplayFast.packedGroup 6 0x7f40a0803106d500ee01e898f000e25ac4c8802f006a250c01f840f0aba1b5c35b88110026265434587e509ee1df43dc86fb02ca23c431b85630d7e1b1404d899707aa0d3401d813707021ac41fc83f7009a0fb402d8079012a1e7c043404d932226540aa899280931c5c3fb403b8d6a15740b889911286135c1e38143035a06e43c480cd11b207340ab84e7007609042ec8992807f264401e896b005e20443be87170fee00fc4c884f5007a00bc4c78013132e0f541a6877d000e25ac27b80490fca13dc22c89910c6e00f44c7800712d600bc2b186bf0d8a187c04d8013132e0f5440887b50f3606ac4c9819100f20abc026870f059e03cc028808d05e5012631386fb0de2157434586b70092116403c82af0f46025438782cf011a00c2024c993123e265201fc4b3132900c6179805d06fd004e408877d12d6264431b8943022e034c0fd86f907660d1c1308689089206e42e7855d0ac6164435f87170fee1ae447081aa801b016401f4003841e0102000c001132e265441640019332110c4ca809d11ae03540008069132a000c03e87170ece00d42e089910bda00343ff86b3086e08341cd895d12ca183c10f842c801b16ac4cc8c2b006a2e6c115800717d6088c0348443069a07fc5ff81eb09f221d406485b1001a347465b86730bf611ac0f78d971a0e05b42c5829f019e36ac29e8ccb0b5e16b40f28429084e03bc00980310636337c152845b04da077403986170196026c4c54031909e349447680bb010221343f388630fa1004e4cc876703ca037c0348443069a07fc4c886bd102209242f683d5063600bc1dd896d00d61fdc36b86b70ff21ff435384e704821efc4c58365013602943b88065037a030c04140039332110c18d899300e2090c4358045131500064cc844300d209244ca834d03fe264421484270d7a00d42f6831b005e072c4c5809b008a004c4cc806908860d340ff89910d7a262c124831b01360c34197807d1a0e072c03a80350bda00bc00080c311e6365c00186e7019a1b82001ccb70ce62664003834d03fe264435e81cb03660034665852108d634740988c2b173608ac5f5822317fe13e443a87af116a162c14f898b0baa18640018995085203bc4b68593105a05045898dab16521dc423f80490bc22ec40184013818e004c0e9806500da0d940c3840f0dae04843f885bb011d031e43587670bda0d3404181b712da164c41683a90b960ef406340d5932603b4121409d808a262a047c0cd037100c63f380ff059214f40e484eb011e0274018407d93321d9c034844313220c6c124841f00f2090c0d381a5131601141b8807d0245033e4188280819316b45cd822b0aea2ec41eb407d858a1f3c34d86fb0c4d01a64ca80cf11ae20b44c889990886199417a834d0b960ef44b68811005e180c01a85ed00d20abc4c982b905f20bbc3c080c910d60c5416c80c700fa262a067c995105a265a064c0451315031e4b686b710221c5c3fb83d5069a03bc0eb808b026a0d441b3808903721b8415a898b0ce20daa044c0cd1316029404c8671037a17dc044803b0d7a126c0c5857080d32664157899307522652017c995132200bc31c87ef0fe601a44cc84430a4e1b840638317055e090c4cb84cf01cd031e4c88527005e1b844ca83a9132501a64c88637005f01a4017899912862642048c67100cf0774064402f8a4e14944ca84550fe614943fa852708da0f8446b80670bda01a44c58091018e146435e87ef0146063406789970636075c2dd84b5062a118409b802f01120e1c2fb839905e5033e1d480f080cf1fcc034898b0122031c22186bd022e019c0ff80f1131e0ae415d81d71209031e1a6899712922642048c44300d2264c1578091042610042f385bb096a031c1a68997143e2642063c41f055e104c4c840a581f21a1a047c4eb018d01a64c7898b0fea1fbc292852703260294034804501ca23944ca80d5132e0d3418d84430fde033c04740e58fe61fd42a3899481ab1fcc15783151326075c37680f0819f063403840a58a4a149c22a8994813b13a40a6812b029502064c98d0708d606c2034c7f50fde14942938193010201a44c58045131d02063f782b902d2160a034c7f50fde14942938193022e086c48c84590492262c28c8069055e264c1d1899480d321ac4cb821b08861fbc3fa80a302d210541128993012210a44c8831700f2174c0ec8213059e056c04681d7019e06dc034806501ca0354329809507ce07a40f381dd0006263c4d1809d037a020409980a4811f1fbc047818d1325064e3848998806b00d44c7418781360c6c10b821482e7026c2be4035931626440c9809b031207840a9827707860c6c01c8771006a061c0b981bc8327265401e86c1132100f6221803c831b265c0c68341131d063629285270fe626543fa846d07c2235c2f68455132e0d34221816903fe264435e87e900d6237c1d480f10dc2033c2dd83c50ae2118409b80dd024207a435386b5046608c43488219079d05a64ca8991123e250c0b4407780ee265a0c1c993056e160a0bec08d013d05ee48d899882ef1df44cc413d827a02ea073c55b013d006e68388751996039c00d817c807f0b3c015803f0c1105a631b85b8815727f4055835f05560cfc1b141638a76049a029c0531331057e1168274829f1544016405392861292027c053009e)) (q (ReplayFast.packedGroup 6 0x23b408d808b025e0464372882d1a8d015e02b8059132a17b44b680610a4e14943f9843880c325b44c885ed086e26442f6896d00be1adc01d887880b300244c540578bda017c03080571a8e25b403d89910d6e013c4c54057808218f402b8c011a0e2fac65b805880f7351c4b6899500d717b429385250fe610e2030c63d0b62010c5cd80e100822fac0b540599b2e347436c8043173608ac0708501021a08dc2888131055218f44ca810103be0064261858b010e1c2c06c87ed0fce02ec32187110bae01ac02c8995008617b400686b3019e125c04a83f080b32c4c5d8829a80af365c6838d1d0db2010c5cd822b01c2140408682370a2204c41548995196e01042618beb011e2ec42a6404f81ee026c21b86e8808b0034269805d0e1a014a021c0431315004e3d080128087017c01c81e1063602ca015cd1d005500fe0c48b130706088c615815d029e332c006846b0aea12e468e80d1102201ac3b3805f0baa17b438b896d0e5a1adc36b87f701321a9c35a8cb70ff20c8c11885af04f6011449b84490fce13bc6d581a3023a14342c5884d0152349447682eb019a02040a580790e922e6c16d40118bf6100c2d780ad016a004201dc7711315004e2d78012805f3494105402b81c6041423582ac804b342468e80e8801b00344ca4017800e263a00acb9b038211d400b4011855201d2006c07d1326017c18b82af00f600442f68015004a00344c5402591ca1192006c00d0eaa264c00489968023017c4c9898f000e01e420f8317055e0b3c069899100f6012c589802503d200ac062803f03aa00bc0d381a5025a00444c540259316263c0038bb100762e6c1158beb17fe017c00680d3027602c46158875058626445898475038215d40bc851113260c5c6a3807b0bda34241f2861b021e05b4012805f001a1fea012cccb03920dcc142885304e236ac081870b05d602946cb803701850046615898f000e2ec401d8b9b04562fac5ff805f001a034c09d88751a12264423a81c10aea05e443187e7021e05b405882c30a22351c4c985d504ae332c0e4837310a609c46d58103011a2ca40af400d932217b44b68437004a262c00687f30d6d00364c780071326017c192807b0022107c03c85bf10d60abc0064025932225b42f6843700f6017c4c9807911ae155c43788c504f20f841ab883b01e21adc18b82af018200ac0628025005f264c20f8079059e00bc02140259326263c003841f00f2015c030804f00b20e041c381a7034a11cc1fa8181013e0094483407b80be026c4c540758e6e02ea01dc03b00fa265201dc993007626544c8804b0836262a01dc05f0082264c0e38011083e078403c80dd00b21d5402f80411326071c008841f03c201e4192803912da082415780d3014201ec03a82cf046a00ec0658093015503763aa805f034e25b418e40d58726265a069c99300f2107c1578317005d02de2f6872d024901163e5893711e100b64ca896d02ee1a844c84001807a00044c58443007a011438e87fb016e00b200bc57502f1003600682ca8023004400b8182812b037c06e811e8117025404581068027044c009816680c7027c03140978212025a052c0a51311026604c898881a306540da402d805a00f2067c8d502a1033609c8013030903260dd81c8807b00f402f400b80162642063cbeb02c50136026802881871fb405dc53d011604bc04ac095040102de0d2831481632ec44c780070cbd02765d8898f000e2fac1314041841e010204bc02907fe265204ac0fb002602da016c013005900c601889988003004c000401b8026006a048c9431331023e0098174811b004c0df408b80260342044c01302dd021e00981148013004c004408380260dc203ec6771331018e031899880f7004c12c4075802613ca038c3c7133101b63c1899880d319044cc40659066266202ec8391331016e48e899880a321044cc40358c7e2662016c999005a00d44cb8341131d00d64c88999005a00d44c5817f13260142016c9911332110c124802d00a2264c4ca84f3055e20b41ac835b060500b602d802c80a31be44cc844300a2092418d805b0f26262c04d871d060a263c15e894911ca1be4022831503ae10cc0e7813e80b700044c7402d97fe083c4cc8443132e090c4c9846b1a0e0d340fc8dab1a3a2fac5cd822b044603bc65b8249063630ac6a3806d13162ca42ea809b105603841828551005a0cdc43a813100b626546cb83a90552017432e8b13014a011c23f816d0b161c2c3f68541131e01a41de806503a201cc3f385e1027901b638e898a80bb026c15e899701de092402e81a909ea18d403d806500d2263a02ec3a911ae026c15e8997069a110c02885ed01de092418d843300ba01144c7405d862a06e44c7866507aa022c1a881350b960d9c1de844f03ba01740444069869a110c33285ca80cb0ef4048844e80bb1acc058405b9332075c18a8045131d01462188158809b076c4ca40138026265433b40499a3a11ac380403f80b223e201dc0970cd500c648f896910721c4a009c98b007a004c4c9899102aa2652009c3ab002500be0be82ce8027004c221803d0136080c4c8899302aa2652009c8110efa00f44b5802f00921df44088991128600fc3dc86fb11e218dc01e898f000e25ac0178013132e026c1ea834d09ee00ec15a807b0f3a264c20f82af059e) (q (ReplayFast.packedGroup 6 0x351c615898f176208b4105803b07aa0edc0134003800e0c5c4c8803f00f2262c04d80190072265401780210036157421a86d7000622540b085da8007001c4c8803f1316026c00c8039132a00bc18b80790042006c2ae8435131e1b5c4cb83d50006235c003865d003a14dc4c7802902a60512001c0071316010c01f8991003200e44ca802f003e01bc04d80210036157418b801700f210d434f86bf19962fac00a8c2b165219fc111814f17622ffc2ba8005083221d40098d0902da003401e800b0d8a004441f8dab1b2e351c01282a91a3a175458980a5080e008c0ea8b9b196e091c42980a7000601540074029800e263c32e8537003a16ec3058137031e0512011cb13080e0952002cc2b0b620a9c002401596522ec40a34005800e051c61585b102f200142a68b9b03c205ca007c7ed0069001e4c880070eaa00a44ca800f00460064023802b112a0afa003c05f131600a4124804113260c4c0168579003e00cc0038015132a00a44728036808b06840b6827080030004022404780020cea016c0010059010e000802c80830004026403f8002134a018c001006100f600080528077000403b40398002024201bc00103da266201ac00101f900ce00081f4805f0004117402b800201fa011c0010c5d008600085b4803f000430a401d800201c200dc00100d900660008368802b0004034401380021c12008c00102f5003e0008064801b000402e400b8002016a004c00100a1001e0008034800702a40174001807a000400180070ff6262a003c0091b2e001a004c991132a003c4cb80131762263c01e898b01362ca400080030a9a2e6c0f0825b0072198c18d83151126007c4608306800f26444ca800f1b5600440208beb18562ca433f8223029e001c6838001001a11ac68e8131002610645ff800b0aea000c6a3801902f2002432181290035004e3aa8c2b002201045f58b290cfe088c20c8875000e341c5ff8575132200f45d88001132a012c589842f02f205b41b98dab029e000c6a38019001a347423581310b16023402481c90252365c004401196522ec40a3400f807a0004006898b01360c6c41886f911ca000c2f688d708ca2254126849101ea1e4a004c001001a11ac68e80071a0e01045f580031a8e30ac0a78551026221d4154816d00e9001e0048997001e001c4c7400f932a262c6cb8009132e091412580830eaa000404e8bb105f608fc0208beb10d6332c6d5803d00f2107c0018d470032003418b8c2b196e19cc010803d196e19cc0048997048a092c04187550002263c21d843f047e01046658dab00f2107c00c82af062e30ac00e80230422178429082d51a3a065c4c8800f013a2ec45f580031a8e07845cd84750456052429d81790aa2049c009400f8012265c122824b01061d54000898f055e00f418b8079083e084416a85ed17fe264421d843f0032065c0068d1d003a17842358cb70baa02745d8886b047e01046d581c506ce00ac01e867300822fac66580031a8e30ac01c88d70c8e2e6c3598b2916261f441ec8147001e00540638010805702fc0254021806604445cd822b13222ffc1eb813b009634740a78875014a11ac00a84750bc20082004c00111ca002412689951062219c46b40099322000400182af007a262c04d825d131e239400680071116207437c81f30dba1e4c21984c5132a20c410340018002263a003c0010006002401e80070136262a003c9951b2e001c01540098012262a015cc2b17d626443aa804b16260e0c1118407173607042a88875079a00f418d82af00060dcc6d58bff1a8e00640068d1d131611ac2ea86db014a332c0a785e1196e2ca43e880470043004c0758010803f06940d38892800726544b680030a4e149422a828480072ffc04e8bb1131e26442f6887d11d225b438b85ed0e5a000c5f5800d00be1d9c14e881106362c4c3fb8cb702ba1ff43fc8c2b0aa215d405b827b0b6221d43e58403079e262c59483e50e76026c01f4019932a01f4615804300822fac31e85ed1736017c4c88bff004215d42d880570032351c03d896d13161adc0274019801a00644cb8d1d00be32dc33981df039e121c4ca883107fe36a46cb85ed0bf6007c06a8ccb017100860708b28803f02243aa8012803300ac3aa805f063610fc21d899100b200ec033805f00e60c6c02189950bda077c010801f0032028c030810b086a00dc142406780be019c43c4059932a012a01dc63d17fe010c5cd822b00561d544c8801717d6088c27c800b185621d41618d97132a04040068373009636ac58981c10aea16c42888b2908fe1f9c02c87550bda351c03d82ff0d6e00ea02cc10f00d600ac3aa89911316017c18d809b0ff60164033406b9996068c03581a30db234742c5406b90a61c2c05780850185019e4ca804b0bda1adc04c898a80c3156404b806680b301ac4ca402b9652010402c8c2b005501660218b9b045603842808beb0aa230ac43a405780862e6c11585010c7a2ffc20c80410b321e5a015c043173608ac0708501021a08dc02b8dab196e17ec0ef800d039e121c0208beb132a0ffc68e863d1b2e1b645ff85750b62100c015805900c220b44ca40618012262a02ccd0702da162c14f80590c7a010c5cd80e1001a01045f58bff0aea16c44ca8991112a32dc5d8883111ae17b408080d904aa067c58940599a4a) (ReplayFast.packedGroup 3 0x8993132a264400c8039006100064c8800300022652001c007132200fc00c8039132a00bc00f8013062e000c10880628007001c01f8991003200e44ca802f003e010c4c5809b0042006c2ae83170fc6005c03c800305e6035c06d8005017a0f4c2f28009076900160038043062e264401f80171316026c00c8039132a00bc009801f1b2e351c5f5801518562ca433f822300de053c20c88751a122ffc2ba800301f207542d8816d004a0aa412488f50fc6332c2ea8b13080e2e6c23f87e70192214c022870b000e262c0218d1d1a4a03dc08885d51652))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80000809000080060004000000000000010084020000460000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80000809000080060004000000000000010084020000460000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80000809000080060004000000000000010084020000460000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 54, 58, 77, 86, 91, 100, 158, 173, 174, 187, 204, 207, 215, 235] 0x80000809000080060004000000000000010084020000460000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
