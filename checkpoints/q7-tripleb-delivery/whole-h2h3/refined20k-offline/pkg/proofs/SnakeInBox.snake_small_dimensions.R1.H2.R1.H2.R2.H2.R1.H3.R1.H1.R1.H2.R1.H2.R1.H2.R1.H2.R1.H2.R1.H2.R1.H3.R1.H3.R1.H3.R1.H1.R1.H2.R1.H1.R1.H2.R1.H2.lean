import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d239c728a9)) (.fork (leaf 0xfe1ec3985b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xce12423843) (leaf 0xced96242)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xba1340e80d)) (.fork (leaf 0x17e27c4d81f) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x1025fd3f8)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1aa2644a893) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe6dc638a)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x118e2a26c)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19a2b44888d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xdcdb224a)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x10de14266)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2023c470881)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf55e3258)) (leaf 0x1a233c6588f))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xbfd782ee)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0xee1cc29833) (leaf 0x128649276)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 8 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 15 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 29 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 12 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 26 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 4 4 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x19224444809) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xb613425843) (leaf 0xd5da4346)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xda19416825)) (.fork (leaf 0x1c22844f891) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x108e0a264)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xeddd4254)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0xb6d66234)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x1398c2)) (leaf 0x1c237c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ea3cc71873)) (.fork (leaf 0x11018f) (leaf 0x146685286))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x12789e)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1be35c4f897)) (.fork (leaf 0x1d22a453889) (leaf 0x2bb))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x11361f26a)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x79072)) (.fork (leaf 0x1ba2744d895) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xfcdf225c)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0x1021041c831) (leaf 0xc758723e)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x13065927a)) (leaf 0x1ea39471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(inc h 1 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 28 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 36 5 (by decide))⟩,(up h 114 [113, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1d239464869)) (.fork (leaf 0x12622c41803) (leaf 0x140850))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd259d338)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x13e25c0f817)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x105603262)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xe9dcc252)) (leaf 0x1d633c6584b))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xb2d5e2ba)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x138840)) (leaf 0x1c23746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x10e18d) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xdf5b736c)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1578fe))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x110619430)) (leaf 0x1be3646b897)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x5602c)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x12e82c)) (leaf 0x1be33c6584f))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xc357f2fc)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x12c651278)) (leaf 0x1e63ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 27 4 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 35 4 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x13a2444688b) (leaf 0x13e675282))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xd9dac248)) (leaf 0x1161bf))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822844e821) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x10ae0e41a)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x10ea1b)) (.fork (leaf 0x1422644a889) (leaf 0x149862))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xf15db256)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xbbd702de)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0xee1d439853) (leaf 0x124e42274)) (leaf 0x1be35c6785f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16224446889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe45c124e)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ba354668c5)) (leaf 0x17a2b45288d)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x115623444)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x12620c09803)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xff5f73ec)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0xcad8e240)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x133e6027c)) (leaf 0x1d239c71867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 11 7 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 18 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 57 [58, 59, 41] (by decide)),(inc h 33 3 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 14 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 37 5 (by decide))⟩,(up h 115 [116, 113, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d239c54869)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x101147) (leaf 0xd0d9a244)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x1035ff3fc)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16a2744c895) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xe7dc838e)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xb0d5a2b2)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x11ae2e26e)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1da3345686d)) (.fork (leaf 0x19a2b44680d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12681c)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xee1cc33863)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x134838)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x7)) (.fork (leaf 0x1762744d81b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xf7de825a)) (leaf 0x1de3446784f))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x11e80c)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0xf61cc29833) (leaf 0x12a64d276)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 0 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(up h 57 [61, 41, 25] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x11e23445883) (leaf 0x1418d2))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xd7da8248)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xee19c1b827)) (.fork (leaf 0x1422744c821) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x109e0c416)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee39c6b877)) (.fork (leaf 0x111197) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x12b826)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xb8d6a236)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x108a0f) (leaf 0x122e3e272)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14224447889) (leaf 0x147e88288))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe35bf24e)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x17e2ec4f89b)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x114621440)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x640a813024043084)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xd619431843) (leaf 0xfe5f525e)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x120810)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x13e8cc)) (leaf 0x1da39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 2 4 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 32 6 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 22 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da3ac7186b)) (.fork (leaf 0x18624c41803) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd45a1246)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xbe16c0f81b)) (.fork (leaf 0x14227c4e821) (leaf 0x151872))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x106e06262)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14785e))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x12a824)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xb4d62234)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x11ee36270)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x2023c4778d1)) (.fork (leaf 0x19e27c4888f) (leaf 0x145683286))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xe05b9370)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1111a7) (leaf 0x2b3))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x11161b434)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x5d03a)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xfb5ef3dc)) (leaf 0x1de33c6384f))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x11f80e)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13d84a)) (leaf 0x1e63ac718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 31 5 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 13 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 27 6 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 21 4 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x19a2744688b) (leaf 0x142854))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xdbdb024a)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xde19c27847)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x10ce12266)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b22e44c889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x12c8a8)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xbdd742e6)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x126645274)) (leaf 0x2023846f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1a22c448889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe5dc4250)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1a233c668cb)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x11762726c)) (leaf 0x1ba36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1322240c809)) (.fork (leaf 0x1be2844f897) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x130830)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0x121892)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x134e6227c)) (leaf 0x1ee39c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 12 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(inc h 33 6 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(inc h 37 7 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f23a4738c9)) (.fork (leaf 0xf61cc3585b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x122814)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xda1341680d)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14f86e))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x102dfe3fa)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1aa2744a893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe75c738c)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de3ac738e3)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x1378be)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1da394668ad)) (.fork (leaf 0x15a2744680d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xdd5b324a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x20238440861)) (.fork (leaf 0x16a2b4548a5) (leaf 0x185703604))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x10e615266)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x5)) (.fork (leaf 0x1762744d88b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x12d8aa)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xc0d7a2f2)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x12964b276)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 15 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 12 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 26 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 4 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x19226444809) (leaf 0x13be704de))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x124818)) (leaf 0x17e2ec5b83f))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x7e0dc17827)) (.fork (leaf 0x1c22844f821) (leaf 0x152874))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x10960b414)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x148860))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xee5d53a8)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xb7d68236)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x121e3c272)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x11518f) (leaf 0x144858))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xe2dbe24e)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x14227c4e89b)) (.fork (leaf 0x1722a452889) (leaf 0x2bf))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x113e2043e)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x610a212422843084)) (.fork (leaf 0x1ba2744d81d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xce19431823) (leaf 0x12f82e)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xc7d8830e)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x13165b27a)) (leaf 0x1da3a4728a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 2 2 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 36 7 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1de3b47586b)) (.fork (leaf 0x18622c41803) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xd212422809) (leaf 0x123816)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0xba16c0e81b)) (.fork (leaf 0x14227c4e899) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xea19422825) (leaf 0x105e04406)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16e27c4c897) (leaf 0x15069928c))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xeadce252)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x11a804)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x11de34270)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de3ac6786f)) (.fork (leaf 0x13e2444788b) (leaf 0x144e82286))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xdfdb836e)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x110e1a432)) (leaf 0x1ee3646b897)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x5a034)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xfadee25c)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc4581300)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12d653278)) (leaf 0x1d639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 16 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 27 5 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 5 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 35 6 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x19a2444688b) (leaf 0x13f677282))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x12589a)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x20230440841)) (.fork (leaf 0x1c629451883) (leaf 0x154878))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x1338b6)) (leaf 0x1ba35469895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b22644a889) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xf25dd256)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xbcd722e2)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0xf61d439833) (leaf 0x125643484)) (leaf 0x1be35c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16228448889) (leaf 0x14968b514))) (.fork (.fork (leaf 0xc214427811) (leaf 0x128820)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1de39c678c7)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x1368bc)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x18620c21803)) (.fork (leaf 0x14227c4d88f) (leaf 0x168eca592))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xffdf83ee)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xcbd9031e)) (leaf 0x1101b9)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x13466127c)) (leaf 0x1d239c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 18 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 57 [58, 61, 25] (by decide)),(prev h 33 4 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 7 7 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(inc h 37 6 (by decide))⟩,(up h 115 [116, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1021fc2f83f) (leaf 0x13866927e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd1d9c244)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x13a2540e815)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xd219422825) (leaf 0x103e003fe)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14685c))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x1298a2)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xb1d5c2b6)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x11be3026e)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xdedb624c)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x2023e440879)) (.fork (leaf 0x16e2a4538a3) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x10fe18268)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x4e01c)) (.fork (leaf 0x1b627c4d893) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xf8dea25a)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xc2d7e23c)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x13c8c8)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 27 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 5 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13623c45883) (leaf 0x13de74282))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xd8daa248)) (leaf 0x10d1bf))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xde1ac1782b)) (.fork (leaf 0x1c22844e891) (leaf 0x153876))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x10a60d418)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x112a23)) (.fork (leaf 0x1722644b889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xf05d9256)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xb9d6c236)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13a844)) (leaf 0x1fe37c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1a224447889) (leaf 0x148689510))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe3dc024e)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3945a8a5)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x114e22442)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14d86a))) (.fork (.fork (leaf 0xe619431843) (leaf 0xfedf63ea)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0xc9d8c240)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x13365f27c)) (leaf 0x3d0760e81ca388620a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 11 5 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 2 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 14 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 22 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 37 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d638c6586b)) (.fork (leaf 0x13224444809) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd55a3246)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1422741081d)) (.fork (leaf 0x14227c4c821) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x132834)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xecdd2254)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xb5d64234)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x11fe38270)) (leaf 0x1ba3544e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19e27c4780f) (leaf 0x145e84286))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xe0dba372)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ba3544e895)) (.fork (leaf 0x1622a453889) (leaf 0x2b7))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x111e1c436)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x6a054)) (.fork (leaf 0x1422744d895) (leaf 0x14c868))) (.fork (.fork (leaf 0x10218428821) (leaf 0xfbdf03de)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xc658523e)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12f65727a)) (leaf 0x1d2394718a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 17 3 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 1 5 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(prev h 13 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 27 7 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 21 5 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 36 3 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x15a2744888d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xdc5b124a)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15587a))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x10d613266)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023fc70881)) (.fork (leaf 0x13e2744d88b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xf45e1258)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x11d88a)) (leaf 0x1722dc53837)) (.fork (.fork (leaf 0xf61dc39863) (leaf 0x13b846)) (leaf 0x3846f0dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13625449883) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe65c5388)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1de3ac678cb)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x117e2826c)) (leaf 0x1b634c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x19222424809)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x101dfc260)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x102145) (leaf 0xcdd94242)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0x13f84e)) (leaf 0x1e23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 12 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 26 5 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 19 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩,⟨⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 15 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 29 5 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 0 (by decide)),(inc h 8 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e23a4738c9)) (.fork (leaf 0xfe1ec3585b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xcf597242)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x13a2340e80d)) (.fork (leaf 0x17e27c4b88f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x102dfe260)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16a2744a893) (leaf 0x14c691520))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe75c7250)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1da3ac728e3)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x13783e)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19a2b44e88d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xdcdb2362)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xf61cc2d853)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x10de14426)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x20238460881)) (.fork (leaf 0x1762744d893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xf5de4258)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xc05792f0)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x128e4a276)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 8 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 15 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 12 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 26 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 4 5 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x15226444809) (leaf 0x13be70280))) (.fork (.fork (leaf 0xd613425843) (leaf 0xd65a5348)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x15a29416825)) (.fork (leaf 0x14227c48821) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x10960b264)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xee5d5254)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x11b806)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x12163b272)) (leaf 0x1c237c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x11218f) (leaf 0x146685508))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xe25bd24e)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1622a452889) (leaf 0x2bd))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x113e2026a)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x2102202402803004)) (.fork (leaf 0x13a26c4681d) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xce19431843) (leaf 0xfcdf23e2)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0xc758730c)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x130e5a27a)) (leaf 0x1ca38c52865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(inc h 17 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 28 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 21 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 36 6 (by decide))⟩,(up h 114 [113, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d239454869)) (.fork (leaf 0x14622c41803) (leaf 0x1408d0))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd2d9e33a)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x4207c0e81b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xda19422825) (leaf 0x105e04262)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ae2644b893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xea5cd252)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xb355f2bc)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x1388c0)) (leaf 0x1c23746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x10f18d) (leaf 0x144681286))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xdfdb824c)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x110e1a268)) (leaf 0x1ee3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x5702e)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x12e8ac)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xc3d802fe)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12ce52278)) (leaf 0x1d639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 16 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 27 5 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 5 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 35 5 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x15a2444688b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x12581a)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1722dc1c837)) (.fork (leaf 0x1c22844e821) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x133836)) (leaf 0x1ea3746a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x110a1f)) (.fork (leaf 0x1722644a889) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xf1ddc256)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xbc5712e0)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0xee1d439833) (leaf 0x125643274)) (leaf 0x1fe37c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1a224446889) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe45c1380)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1be35c678c7)) (leaf 0x1da2f4568a5)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x13683c)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x14620c11803)) (.fork (leaf 0x14227c4d897) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xffdf825e)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0xcb58f240)) (leaf 0x3703e0600b916c2a04c038)) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0x133e604be)) (leaf 0x1de3a4738a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 18 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(up h 57 [58, 59, 25] (by decide)),(inc h 33 4 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 14 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 7 6 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(prev h 37 5 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1021fc3d86f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x107147) (leaf 0xd159b244)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x420740c815)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x103e00260)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x14d693524))) (.fork (.fork (leaf 0x101153) (leaf 0x129822)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xb155b2b4)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x11b62f26e)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12689c)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x2023c440871)) (.fork (leaf 0x16a2b452825) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1348b8)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x87)) (.fork (leaf 0x17627c4d893) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xf85e925a)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x11e88c)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x13c848)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x13623445883) (leaf 0x13d673282))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xd85a9248)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x620bc1682b)) (.fork (leaf 0x1822844e891) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x10a60d264)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1422644b889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x12b8a6)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xb956b236)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x12363f272)) (leaf 0x1be36c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16224447889) (leaf 0x148689288))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe35bf37c)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x17a2d4568a5)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x114e2226a)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xd619431823) (leaf 0xfedf625e)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x120890)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x132e5e27c)) (leaf 0x1da39452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 11 4 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(inc h 2 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 32 7 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 14 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 22 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 37 3 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1de3ac7186b)) (.fork (leaf 0x18628c41803) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd4da2246)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1822844f899) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x107607262)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16e27c4b893) (leaf 0x1478de))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x12a8a4)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xb5563234)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x11f637270)) (leaf 0x1fa3746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2023c4768d1)) (.fork (leaf 0x19e27c4788b) (leaf 0x145683504))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xe0dba24c)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x17a2d44e895)) (.fork (leaf 0x15229c52889) (leaf 0x2b5))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x111e1c268)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x6604c)) (.fork (leaf 0x10f19b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xfbdf025c)) (leaf 0x19e31c4784f))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x11f88e)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13d8ca)) (leaf 0x1e63ac71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(inc h 1 4 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 13 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 27 7 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(filled h 37 (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 21 5 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19a2b44688b) (leaf 0x1428d4))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xdbdb035e)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xba16c2684b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x10ce12422)) (leaf 0x1ea3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x2023fc7c881)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xf3de0258)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x11d80a)) (leaf 0x1ee2e45b8a7)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x126e46274)) (leaf 0x202384688a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x340580a012223846010) (leaf 0x1458da))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe65c5250)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1da3ac668cb)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x11762744c)) (leaf 0x1be36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x15222414809)) (.fork (leaf 0x17e2844f88f) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1308b0)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xcd593242)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1021e43a839) (leaf 0x134e624c2)) (leaf 0x3d8770e81ce388630a6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 12 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 33 7 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(prev h 29 4 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 60 [58, 64, 28] (by decide)),(prev h 37 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d239c64869)) (.fork (leaf 0x102a03) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x122894)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e27c4781f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x1035ff260)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xe7dc8250)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee3cc738e3)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x11a62d26e)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19a2744680d) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xdd5b3364)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xea1cc32863)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15687c))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10e615428)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x85)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xf75e725a)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xc157b2f4)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x129e4c276)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 15 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 26 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1922a444809) (leaf 0x141852))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x124898)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xde19c17827)) (.fork (leaf 0x1c22844e899) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x109e0c264)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xeedd63aa)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xb8569236)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x12263d272)) (leaf 0x1fe37c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x12223c46889) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe2dbe37a)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1d22a452889) (leaf 0x63e))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x11462126a)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x2402803004003004)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x12f8ae)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xc8589310)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x13e84c)) (leaf 0x1ea3b472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 2 3 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(finish h)⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da3ac718cb)) (.fork (leaf 0x14624c41803) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xd214424809) (leaf 0x123896)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x13a26c0e81b)) (.fork (leaf 0x14227c4e891) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x106605262)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xeb5cf252)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xb4561234)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x11e635270)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x2023c4778e9)) (.fork (leaf 0x19e2444788b) (leaf 0x144e82502))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xe05b924c)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1da3345688d)) (.fork (leaf 0x1101a7) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x11161b268)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x5b036)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x10815f) (leaf 0xfb5ef25c)) (leaf 0x1de33c6388f))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xc4d82302)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12de54278)) (leaf 0x1e63ac718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 16 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 27 6 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 21 4 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 35 7 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x15a2744688b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xa213425845) (leaf 0xdb5af24a)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xda19426845)) (.fork (leaf 0x1c629c51883) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x10c611266)) (leaf 0x1ea354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1722844c889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12c828)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xbd5732e4)) (leaf 0x17e2e45b837)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x125e44274)) (leaf 0x116a2b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1a228448889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1288a0)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ee39c6b8c7)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x116e2626c)) (leaf 0x1be3746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x12222408809)) (.fork (leaf 0x14227c4d81f) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1005f93f0)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x121812)) (leaf 0x17e2f45d89b)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x1346614c0)) (leaf 0x1ce38c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(inc h 12 3 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 33 5 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(prev h 37 6 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xa212423809) (leaf 0xd1d9c336)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x150870))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x1318b2)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ea3545a875)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xe95cb252)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xb255d2b8)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x11c63126e)) (leaf 0x1c23746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x143856))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xdf5b724c)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x2023f44087d)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15787e))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x110619268)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x4f01e)) (.fork (leaf 0x17627c4d88b) (leaf 0x160eba296))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xf95eb25a)) (leaf 0x1be33c6588f))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xc357f23c)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x12be50278)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 27 4 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 35 3 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xd95ab248)) (leaf 0x1101bf))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1622b41882d)) (.fork (leaf 0x14227448821) (leaf 0x1538f6))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x10ae0e264)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b22644b889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xf0dda256)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xba56d236)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0x13a8c4)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14224446889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe3dc037e)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee39c5b8a7)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x11562326a)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x11620c05803)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xe619431823) (leaf 0xff5f725e)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xca58d240)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x13365f4bc)) (leaf 0x1d239c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 11 6 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 2 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 14 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 22 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(prev h 37 4 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x15224444809) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xd5da4246)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x14227c1081f)) (.fork (leaf 0x1822844f891) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1328b4)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xed5d3254)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xb6565234)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x139842)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee3d479873)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x145e84506))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x12781e)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ea3545a895)) (.fork (leaf 0x1722a453889) (leaf 0x2b9))) (.fork (.fork (leaf 0xe21a432829) (leaf 0x13583a)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x6b056)) (.fork (leaf 0x1ba2844e89b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xfc5f13e0)) (leaf 0x1be33c4784f))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0xc6d8623e)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12fe5827a)) (leaf 0x1da39471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 17 4 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 1 6 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 21 6 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 36 4 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da3ac6686d)) (.fork (leaf 0x19a2744888d) (leaf 0x14167b284))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xdc5b1360)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x10d613424)) (leaf 0x1ea3746a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023e470881)) (.fork (leaf 0x17627c4e89b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xf4de2258)) (leaf 0x1be344678cb))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xbf57723a)) (leaf 0x1ee2e45b837)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x13b8c6)) (leaf 0x1d639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xe6dc6250)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1b235c6a8d3)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11862926c)) (leaf 0x1b632c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x7a0b40e80d)) (.fork (leaf 0x13e26c4781f) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x1025fd260)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0xce595242)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x13666527e)) (leaf 0x1d239c728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 12 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 26 5 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 15 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 29 6 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 8 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(inc h 38 3 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6a41b843c78cf620f40be885510450f1646f87a50ebd060e0c188d2822b045409981c4877b1bcc37a88ec876b046c0de41c1969207045a543b38dca25e437143ab8c022362183c30711b90ea633d8822874f129446f437b91a218441bd439b87ae23821cac67706fb1924359437b91a2110c41e857e86f3071419a865b0dd50dde24888dc80b70c7c193805b06a206fa1bac8d302560e740bc4371913e172a1b6c12b067d0dae470836990fa21a21b3c58b0b220c121b2c1df0a7e14e21b1c75f12ee1d721b0c74112fe1d0a0bec17d11a50d7e2f2833486971b9c4ba86ea866b1bdc37881c486671a4442886e28657110437b86b6865313b4466431d87e20f4a18dc7a10f4e23b2182c76706090c563c3878311d90c4e15e82ab061b0a0c14281b8860f06443a383058ed6071217fc4ef11990bf61f883f30b9d0bee248848f119a02fc179c0e505bb039c0df42db911e21f41ed42d98e2e1c6c0de4041891e010415e88cc85af0b4446f87670ec1064646e874303221d1a16acd571acd09261248baa85a709245d442cd84922e9a15dc24917490ade1248ba28403080456142a784022b02151c201157d0a461008abc851b080455d420f841e2ad2145c20f15650a261078ab084fb083c5574279841e2ab2109c213152d09de1098a9484db084c549426b84262a42134c213151d09960058a8684c708a4517425f845228b212ec2291455096e1148a2884b308445064217842e27f212bc21713f5087610e89ee847308744f6420d93be08e410689d084a308e44e6424f9196117a103c8c9040d0106248848f119a010405b424d8a3e1484476424b81b6233a124cb9f00022e8211bca990a962a6a10fc5d70bb2176c2ee81c50e221c4c476417982f2234a10ac7d70fb206f2109ca8b03be2a32107caa9155604b609688d284172a644918a9a84032adc0f18ab883f3132446c40cf94ee29d4524891d1495030e52f80c314c1002e0058a7114be29840f8800b044608a453880cf143e28bc520800b0452084453880cf14e6295c52c8a49149628f45168249143907c6519891b1469033e5308a5f142a244450b400b8496033c1148a310446288c10f8a13042e280c10081f90416083c10981f1001635946b189928017002c4d041f183e226ba109c2131371083e10789c68417082c4eb41f983f2279a100c21513e9033e11482230422085c10e8a45148e28cc51a8a2f143e288450a8a17141e27f44f780cf041a08044e789d1139626fc04689bc819f277c4ec89db019e08da125c2290446084452d8a5d1492292c1238a41145e2884124ca0d140a24345034247949629245198917146908e611c89bb03a226f211cc201137d08de27e88ce845328940f08a268447084410f8a108423088c1148211041a08044f089e313b6273c4e889cb137e022c4de4229843a27c2111c21713fd087e10f821d042a27ca10fc217140108764f4800313d5085e4fb81d913f108560fc821113c907e610581f913a9082e107820b1389083e109820f136d084e10982151ac635844c842158016267a109c1f1135908460fc820d13a507e610581f91385082e107820b1369083e10782111ac2357c4c7421180162672107c1f1135508360fc8201138107e610581f91365082e105820d1abe35744c6420d8016266a105c1f1135108060fc89b10402082c6ad8d591311082e0058996840307c44d241f983f208046ae8d5b13150806005899883f3269c0f8c8c91345002e4628994801300244a8800a83db00244a7800a83d700244a6800a83d300244a5800a83cf00244a2800a800f002449a800a800b001447e800683c7001447d800683c3001447c80068007001447b80068003000447a800283bf0004479800283b30004478800283a300044778002838b232c46388e8837f232446288e6837b231c46588e48373231446488e2836f002c4618008836b002c46080088367002c45f80088363002c45e8008835f22dc00541a390b2002a0d0c8570015066e3398006832b19c400341918cde001a0b8c66d000d0586335800682bb190c00141578c82000a0a8c63f0005053631d8002829715b400341398ad6001a09bc569000d04d62b380068267159400341318ac6001a097c561000d04a62af8006823f156c003411d8a6e000a08dc5350005045625b8006822312d4003410d8966001a085c4b1000d0426257800681f712ac00340f988fa000a071c479000d034e23b800681a311d400340cd88e6001a065c471000d031e2378006815f11b4003409588d6001a049c469000d02462338006811f10b4001408d8856000a045c4290005022600384270009021e00384250009021600384230009020e0038421000901de003841f000901d6003841d000901ce001841b000101c60018419000101be0018417000101ae0018415000101a600184130001019e001841100010196205800880c70fec00440618422001202fc20d000901760f3800080b704cc0024059821a0002028c08f0009011e043800480870214002403b80ea000201cc06f000100be0348004804f018c002402580c20012011c05f000900860128000803f008c000401d8042000200dc01f00010066002801d000d005e002801b000d00560028019000d004e0028017000d00460028015000d003e000801100050036000800f0005) (ReplayFast.packedGroup 6 0x1d1446e4577800207ba2b7c74711b9079e0f387bc8adb077c087456b83b201e205fc0bf119902de05b88cc817302e446640bd817a2332014c1d1005105fe0bf88d28ad307a41d6417b82f6234a0b7c16f11a105a60b488d080db000c036416582ca23420b5c16b11a105b60b688d08a73077c29c41e5800e07922b3c57d11a115962c288d08ac715fc468456183da22d22afc75d11bd15763ab88de8ab721ac470455990de23822abc0091171155643388e08a83180446c45378b4a2352288c86d11c1143e43488e081b3036446740d781ae233a1eac3d511c1143628688ce86c70d8c46f450b83b211fa284c511119d112628488ce881f142c467435b8c062362136c5fd11b109762fc88d8843b002420741f186ae0d6c475403f807e1124468409d84da027453f8a8114ee29d406781f1013a29fc0678a7514ee2a0428c8a6114ca293c10e8a3303f228d20f8c8cd01da297c5328a4f043a28cc0518a34813b143c12e8a6114be07c412e8a5f0a6e143c04e821d14a228dc12d849b094e095c11c84b104a2272448189ca8a6f097452f850f119a292c527809d043907c65248a4f03e2087204eca33013a28d229ac5fb11b1059e0b388d08a67029c05281b88a570b0c3c282ac8a53233c0ea804f01ad0bae17581b881bb03744674525919a026c07580b88a43209c4bd881e896312c44ee425d84ba29a21f2c3e51a55147e1f28d288a1f097453544a7894e282224dc49b1431140e46e86550f321d0a280c8d5091a13fe46a85db0b5113f646e82c30caa1d2a138cc1104e2304a279cb490bbe2d2a277c8d50bb215142d644ed98ca1db463344e5800a06fa271cb8503ba2e0a26bcb5716922d2c49944cd98221be460944c98552245415940b5919a02dc48980b4898313442fc44bd8c1217ea25cc12b068d117618683de80af015c22e88ce896f20dc23544b5866a11dc0e241818302234a259c1dd0c42234c46783a300aa05e2217c12711a50dc643b887311d90c7624388dc84cb0abc49d82a884bf1da43b288ec84b30c74470424783ee0d44191422989420dc2111c39f02820dfa0eec8d90446077446942238c52233a109c4a10a11084606380d30d61083e0e8842e841719ec41a86ba840323542d6896d0b51030e2a185a4818315442ec85cc81531c8c38f81bc8017082c2598201041e085c553821304be09640058211044608a45438a75151228cc12380c1146a28cc53b8a75140a281c05484dd119903065068a21018628d45198a7714ea285450b80c109e6233a061ca2f143a28b45218a57018629b212cc259147a09940678a5284bf0994067825f14ae29bc0058a8889672b14567420b95c62b842598ad104162b4a259c21715460a2c1538277958a2b3210bc27709660974537821704be2962259ca8504ba29a452f8a61150629dc48f8a7484bb085c52a8a53048e08761068a38842f083412c8a3e841b097425984b5042e0874258820c896b129c50544b38936286a258c4b1119e276422e89da8963276402b89da895f2e440038b92895b2f2c0028bcc89572f6433f8bda876b0ed44678c9905a2326a1dacc99076a326a213ccfb107e33f21f2c4271a4e0f946924427884e2382254cd4703da3522131cd4f0012354212fc2591486098c24d8223143d096612f84a9094e0962254c49b1439129e50288d506ee281a252c8df177a19a45df44a38a92169224dca15074e285a248ca7514ee11f62978529038911ee6058c1f184230446098c0512822ff223cc43709d111de32786ba88eb1e543c788ec88e70f9442f83dc88e3176c2ec833488df1bb4373816108db11640e2446b904e25f441044698b562352233c67b106a2092232c2810bce0ef2231c74111b90a062f585ef066909ee140827b037d0f661ec88e088bf238444d87d110cd114e3e487cb037911462c088d0889f145c0e2444d8c16182430788cd11a200f405c444b8d121a3c0de44458136233a02bc05711a510f61a88353037d10ce1da88ce885b1d0c46e442b906a1a04410442986a6045c19141c786a6045c19240e18692249c1a1402d9692071c5a5402b8a6214cc4764025890a13a200fc5950b2223b200ec5930b3223b200dc02b005a006c46888cd11b2184425f85fa8037233c01688d100562334012801b003a007c07088d90c4a184430044279a4a349c43f88dc884b18442fd44238eb6237a210c7d50fa606f220fcaff1625107624a85ce81bf037c467441b8e96237220cc76112c61d7a0c1c8d30306249c0be4417877a1ad220ac5410a71104e68781e91a211046467840d83aa0382205c0e1119d100e0e2864f0e95036e467890f01b50fa661a8c4a878f32940f38ca6804f34c4201401f805a234401588cd003a006c00f8027004a0f1c1f488d311a2233446780db03ba236430883aa87e70fcc69d440387e634e21dac7b511bd05760ae83b487f7234430883eb91a21604098857e87d3100c46c8611097e18a430243c7805a23441f5840b0056009c00f801b11b20fa41e343eb8816009c00f801b07d60fea205c8cf01aa009c00f801b11a6060c493817c8807234c0c1892702f90ffe66e835519bd0fee469839d02f90fde36186cd0d690fd635989790d610fce69a81eb1a6d0fbe4a182b087d700ac01688d907d323444668611097e18a42fe43c98dea210435a41a9825a)) (q (ReplayFast.packedGroup 6 0x179c1f985eb04ee009c153434d869a23aa3b0c0af01a6103a3afc6610c961f242c5475d8bb607123adc2af127a0aaa3acc441107a1d5e35a89710d6d1d2e243850a8e93176c2e74651866a0714328820a823f047c1ed4747869a0e641a347458bb612642e7474391be0c140e2865b0af51d06241850a8e7f110435a873b81c61142397c435041d093641c824c8e4f052c09785d0819b1acc06686ba880723741838305091a100a391c305038a193c2c0471f8712088a389c8dd0caa2234216470f919a1e5c22188cd091e184c2744705890e165a380c88f11b9043629b810d08d1140e46e888d0a05028604f80a103711bf6426882d10511bee0cf819d0cd515462a885d08aaf214c2ab46e5841e08520b7c8d102d224840b746d58872083a0a1c14303711b4621d820e85f31f6c17c88e08d9f151c2cb46cd8f861f140de46c18c12181235fc7ff10020712175c141084a2342174c1dd0b09075e17482ea839f073c0eb88ea8d6300c4050813f00511a9e0cf819d03711a8e0e68584824b04942b6469185ee0bd40dc467582ca24ac0b34673830e062c0df4671907a11aa019c033029200a2337c4cb0a1519b63cc88dc8cd708cc11a81b88cbb1f343e781bc8cb319842c5464791ba1e14216447f99c211fa322ccbf19a517d665f8cce859b32d464882cc8bcb31ac63e45bd987e316a2d6cc3f18a916ae60b8c2c84b7096c60045a997da3002257cbed180d12ae25784aa8b4f2d3c5b145a5969e2da22d1c4611671138e5918b38897b2c8c59f4427884e2c4a134c26915e112c656b8af0895b09a457544a995ae2baa252c4a50bca315a252c4a50b7a3102252c2b70b5a30ba15bc28909c63062144c25b095a300a12dc4a504b60a2415b8bb4894b12945f7425b8952096c2d58b7a895312a42d48b648953129c2d38b50894f11842d28b3a88c311842d18b2488c3109c2588b14884f0a342548b00851b09a41468aec84d309e41348ad8882723640a084bd11a106a61d381dd035107b630a81ed0f2a211c44588b4880f22cc23041fd880e07f2106c20d0be909461068a6504a2129c53e4279841a09e42138a6687cb104c1f245ef882617ba2f4c5e90bdd190e66d8cea8c833364675463f99b633a231eccd919d118ee65d8cca8c7332ec664463799120f1a31acc6318f118ce6308c788c63318c63b462f98c231da316cc35189918ae61b8c4a8c5330346114627981e308a312cc0d1849187e6078c248c1f0aec5fc424996de0922301cb71049118065a38b5a8bff2d145ad45fd968e2d722fdcb1b165d002e0058b0c8bf3002c58545f594ca09e2106c5f5041a28ea2faca3714a1098e69f8262854f34f4131428b9a7e350a13bcd3d1a85027604e8af484af0274579400b813a002c57b421784ae2b6a04ec5f504ee0a9c145809d042e2a922fac25715bd17ce12b8adc84c7350413143f39a660fca1f2cd2307c917be69083e48a3f347c28f45eb9a3a147a209ccf9082517a667b8412893733d424d45e799e6126a23fccf108fd11de677847e878f325c23b42d3992a0b4a1dacc93078e0ed464f43c7878e32aa2f2cc3d0b7b30ac2d6cc1509c72ffc256c4a517d50aee5dd82ba85472ee41514291976e0a42255cbb30511129615b84ab095a2ec42528bc0895b12b45e744ab89562f72124cb81049109f65bf827c84d72df413544af96f2096a15bc5ab056e12bc5bb84e3170d12be2578b948b572d842d4cb4d0b4f2cdc2d2cb210b472c44258cafd09532ba4146c26915a909e653d825084d3129c254828d04f22a7453c826889532b1456344a794c6109e51b8a4c8473272c11c42d5939208e2131c2d504c612a46a6426384c6355216ac2d5084e12a46a5442784c6354a209c4131a1a109c68144138826345a24dc49b1a16109c680449b8826345223fc47f1a12109c67f447f8826344a23bc477076a328a23bc3c7195d0b4e16983b519410b4e1e38cac859b0b341da8c9c859b0f1c65442bb85760b342528bc8859b12b45eb42bb89562f92151c2a3057612945e342bb895a2f52151c4ab17c50a4614882a3094a2f12151c4ad17a50a462558be085130a2414884a517850a462568bd0851312ac5ef424984920a242718b8e851312bc5ce427d85a609f42718b8c84fb12bc5cd426b859a09ac2718b8a84d712bc5cc425b8576096c2718b8884b712bc5cb425784ae0a8c04e8aa10511095e5628aca84a30944148827d04d62a7a128cac5159108e612d849b094e095c11c8251096110ce3d888de882b175c2ed85dd0bb2071423a8476821f077c0a38125021d0eb60ec848108fd0ea641e83a885a30eb41688432875b1ddc15742e583be0b94089810e80f3076404b808100f10b8e0ef841483df00040fa82e303dd0e5e3d287b10f5e11141584009801222e2012c8cd098600921abc405104509ce1cb81e906ae09cc1d643db91aa16b44af85aa8277078c1a98121030e045c09d43d791c20f6c4a183d681b7036c06f459f87b623821e9c3d311c10f761ee88e08b3316a446a45978b4e23522c9c5ad11a9001e00386388b0f161c468458b800219120f5c1eb115d16260028674881307b420440bb81762332274c4e91199139e27388cc89d713ac46645858bfe23622c1c5fb11b112ee0f084ba8b031d2446e457f8ebe237a2bec75911bd15ee3b088de8af3) (q (ReplayFast.packedGroup 6 0x227c2af491d8e322472491c5430a71247e4458560923b085448b491b8a7617642c9491790fa238a48ac1f903790bb617682ef0371241e218820e86cb121c25942b585960ad20fcc06f00d20d92051c0a303f2233206fc8cf01ba241c06f46378c6e18e2018c099027e00c2489c28d084e107c0c78ae49213233c06e890908152446637890f917e32041da490d8c22160a0cccaf903322bea485c6210c0903c609c81c4802f005c00a8a7714ea040407888cd0a32233a482c621119d221e44385608f7731743dd82d29207114c326858a9203213412f48fd87d60cd22f2cc111282304a166c5e5059923ee26a84d3084123e63ea881e8667199c19948f791b209744b385408e031c0446a412386a6048c1a148b3893e1d0205dc0bb11991fc616c874a81ff0d3407f810508791dde59984f3167a2d4a396c8d1088622ca394c8cd14961fc22f6c5e7038322f43bb402d805a07044754061867e01841a344ef91aa184c27745e38e521cb40de44b38e5a127c2854385885e12ca0f8c0e901d607c41794381870a0e0226bcb5909ae2ccc59e45e18bc2178c0e2454b969217b45a541198232152c46848f5812e02640dc48f390fa2372478c8bd1989210e30688430ac123be1ce833e91d30e741a348e789aa134c0de40d981ae244c06c48e5874e1572471c89f10e1232e46588d891b718842e5404b8096036a46bc60b091e13a2465c6090b05232643e88708ccb19942c5417f91a605fc4838180918f20f441548c58cbe108a461c1d502f12306468811902d5011e125804701ad065660d84cc819b1aec066819503890fe647083f911be1cac288444f8a2a113a43ac0e901d623aa433c8d10a9220dc2b147f1819e09e44498a5e8da3133c22d86d08fd7234c090818702fd1e7e3c9879f11d915e646e88750af10b5646c84c70a6908de16a8866842f08dc57388d311a22b4c0c7821715de2c0a3b7c2d50fe11db616a876c8c6f1fac31b42cd8ede1fac166447f85aa11fa23bc2d508ed0ed63f583b48be708dc2f944ab8fd212aa148c7e905210a8e3f482a28c1f1fa43074257846e095a134c237042d08e611c823704d1027611b809c851308dc3f482390511096e11c82370fd2096a2d1c2370472168a253c2370472129a252c2390fd208dc25242b7847208dc3f482b7185912b611c82370959109e11b8239084d0a3611b8239051909e611b823904f1033e11b8239019d118611b823908c22cfa2fdc00b0bf517a616a85e887cb0b541f245ef85aa17ba24dc2d50935179e16a85e68c771dbc31d46398ede18e2169c7eb05a50f1e3f58c8b078d22fe3b78cb6917b1dbc65c48bb898613140de46578cae23722f8c4c3098a08522f6c5f10bda0712402c8d50bb6080205dc0bd11fe02ea331c663100915be2bc89710add22e61ce812702f10dde1bb88d4916f088411381b8916b1264211451994ee146453a48b38c26158a458ccdd1022337a457c239046e2b9c21348ad8f4a1e02138c271180a2f9c5f848a385aa335c43086430bde179c44ec3f30bd6009c44e48998cee19f40de45f98cf62092005c2370bf2228c57288571132002a451c2570015215e0c78ad08edf32c417c8cb2846f2a6454d876f046e23523b7c11911a10b563b788d2847308e442b88cd088e0b523f4c7e911b922863ce88cc913b35141314899842e0272391c72311b92046409881103890e961d2839d104520a61d2839d1051224e53b80ed14e903e607c808d03790d960de84210aa60d92448c8d1037a14fc3c64031806200a2447c08d0116112243fc8e1113e14423a4c4950e9121de46e8657091e10b243ac95d083521ce436895b0d9d14364678515092a1432437c39d06fd1b3e46a85d90d9d21b646a85d90a8e11a23fdc6670ff505c635a81710d6504ce29b81330b3121ae10285768f3b1e7446e4869806a00a23fec5df04a11ef637b87fc8f670fc41ef407d80fa1ef21c0c38111d5002644c8008821315743d9857b02120712433ccd70c861db4430c3ff19c9217e6688ce290bb2be40cb8afa8bc32d242f08b4a90b719ac676485995ce12a220ec8d50bb61234128c8d50b2e25ac2cc420d866a11c420e40cf841a033c128430f861e0d1a42bc2d5007e08e20c7caf9031e2bea42ac8d1037e19cc01b816e9093079c4764343868624e41a3473b88821cec3ac458f91a215142c7856483f7237432b88c503f5211e4308820908309dc153482d963e2c9a40ec7d71009178e5a485e31695205e2e781290b9500264298008901320f441048078836044421648058c92162a401c3a511a52006118822d03711b9e37389730dd11ffe22c86e68ffb110442487568ff314fc0de47f5809205ea3f8cccd07fe18f466a8ce50ed91ec63d888de8fd732343368c8e8fd32eb432b8bae869b0d3c1a647e78caa1fb2114c89f094208a409485ce8f9b175c3e645518bb21542105c6550415041e1bb848f016d040653b8a750202041c0df4135826a11a23edc45308cd1f3e32d87628f9b177447647c198ba31ca3dec07b0ad51eee6398c848f7307640dc47b780a61ac23dac0c70122103a3d9c8df0cb615ec0ca86ec8f631e443d5c3050abd1e6e19a81c50cb61bb23c8c8df12c612643a1478d8ac6032c2b24777998a1dd666a8ce48ee70b2c26447718cce2144376476f9a0a0e94683476d8bd2) (ReplayFast.packedGroup 6 0x238443e850e90571a0c41549e1873a234a251c8d5111a128a4efcb490bbe2d2a4eec4330afd276e06884e6918f19ec46343eb91a2110c41e83ea935f0c9c1918701135d276632a8462916b237c3b588b493af235444689d58a9214da4e9c0c70651274624780c3911a030a4e7c49f0909273619a86bc923312fc26389188cb31e743c482ac8c9b193432c450d8c7a23c42864713891e1c4a4e5c6370c791fa641a867b10550ade38a82b68a1b33546608ce519a21fa444e4509810e0214227850912b21432483c457120e06f2022c757087e12d200dc01b0089096e12d85aa9393024c27349c7823205b24e2c5db0bb21c8a4e1c6e912b21bb24d0c9a111bd270637f81c49343199c4d049a391c20f841f383dc9343237c3d784a1114e253a420c5ef19c60fcc24d88410bd717ac013499387c20f8c475431f8e02223418f41c19342268c0e0476f93460ed43b74913961e264c48942499342268c1244237934608da451c9a3114522be5878993115d1db64d1876e8dab268c3b645ab934216aa316c9a10c590fa64d083e88473264c11c425b93262c3c12d45a393262c3c2d144a793262c3c25344a593422c3c4c986d5094912b64c984ac884f264c5878426851b264c14640cf9326033a20fcb0f083d1186587899308c117ee58785fa80172c3c0058b1b16610fce4d183f2804f268c01349bf934230c24decb0f163126ee5878b169373268461949b78f2e111c27447138f2e1c4a15bc68b056d25be3d7845b0dc51196100896e86bf11941af83bc808b011401449b591c20f7449883d4915322a44a749b3897e113c2784919919e0b2c154430782660c1a0c8c19102290ace155891905651d762ec875c9363044c2b6496f8b320f6c380896e806b00d405349af823214da4d6c53305510ade3c484c711590a2658789a113260a242d585e5056d22764d185ef113926ae5878993095a107c42b84268b4b169413549a991a200f446881130726059a4d3c8350f8e20824d2c655029117962f28bfc934734b430b8d2e9343237461388df0e3a30a24bdcb4309ad1fe6467843d008e0b1c167834c85ff0ca44aa82fe826b052c09a42118422034c4bd86b8886f10dc3fc41158a6e04542cc4125822604924cfc8dd0c9e263a28cc8e10a320f4a4cec2bd132d1a364788cd4828b1a1c34681bc828705140a1499b8b4e12aa0e1cb4903862d2a49fc2b1127e0aba4ccc2cb01360ab24cbc2cb01360ac24cac993119e2984449828c8b1706f42f1858a8e530a1c1544279932609e439449939466028c51a49918c3630224c7c8dd0f2e123c23149478d021a140de4519928e0f6213cc279019e1464530414991ba1e1420d4147828e0524186498d858a0ae4156427b982209ec609491b84d62d4c5b3490389fe240a13ec113063d09ae36a826a84931b542758b4304922d5c3078b6b0c5209f41f4861b0c5e302431b8c1f0c7a30cc48d876c89571b5425547218daa09f2301c6d50c0518ae36a824885131b54144425b8daa096a15bc6d5056d159e00f8566814f029c027802888f7238443e87190ab507065f88c0b08f6187c619862b188e18bc62e863718e618f449381c10ed90da6470872106d1262e25f860b0c0926263e58922905b2d5c26b84f31059261e3e584b692fb235423883da92f30cd425a84410ead0446088873d0e7203323efc83f0fbe0be418f497791be229c24f894e92eb237c32d876708311c266088709182503c63c680f10ac9255e2c389570ac925be18f8119823223524b6c083010e1c8a32fc25f03cd0d8e46f83050cbe12641b1496b839a14da329c8dd0ece194a484c80310a20db2249c07f12110eb624983ac92cf154c29c496587460db24b0c8cd0a5a10fc2734895912a25762ee85cc8dab2dd40e68b72813b02745738aee8a47131436a451d8a3a148c0e2495b897e233a4a9c66108b606f2433c8d10c12219a1b6c3f106d9132e26584cf0379142e0c6818911d51216242850a92a323b42ee88850b31253e46f855d12fe15f2499c8d510fa094248dcc4719ca317466a8c73124e23c248bcad3096223445818b05031e2b9425449038266071245fcc6f18e213b462885ac8cd319a446f48bd8cce237a329c6530af1197e46f8305038a197c2bd47e999c6126a300c62104b917f644181ea89d718042fe8b4916962d044998b32821713ac08584e88c77132c26782148c73028c2c143c7878e18ea148c3c70c7109ae135829084af095c583409d813a2c2231dc8bd0c750ed645e8cc685770ed46358c8285470a8c3f482bb17f522e61518bf68c370a8c5fa43b5876a22fa169cc8705a5185e46f88aa839b185c46a861b039a233230bc8d10c2e2352038c07112051fc603787f08e9b1e5c3a648739236235233bc719122d0fe61f883f88cc719dc331481d828e22e23afc87311a919be340881c89731a043af422b890e19ba019c22b006507e61f884b880e701cc0fc4031809e00c22b7c56f11b900263d68008929b14fc29c44b18be612c24a5c8cf00fe03724a2c6950d2606f20b8c83d02e1250632a88350d6524ee3d788ce8a2321f42884939913e144249ac57703711d36247874c925b10fc35c474d8caa22343a649298a7e14da20cc41911bd249e64282d286d723843ec836a90ff21fc47048fd91fa1d5a43fc71910fa21fa492c8df0e32)))) (q (q (ReplayFast.packedGroup 6 0x2ff40328be716be2b4c134809d00162c7459584eb07e618a41f486ab149609e425888d509e6236433d88df09da200c67688d1109208ac0c487f718f63334469818f142e2c9c5a184d71436186c6048c1f120e28546028bf114062d4c50984bc9093234408e85d50d56233446a8c39099a2ff40328be716be2b4c134809d00162c7459584eb07e618a41f48a4b04f212c468d84f3197a237c2768ced119e29844ca8893122626ec5948b4309ae12f450d8b530c36280c6048bf1183e30144de8a150c62310c62f8c730522234c0c78ae71091282e37380910ead25f647388ac92a719a40704849894e266c2d485ab0b7a31bc16988f11146330415d8c4f0b591d4e23a81e68d57236446a85d50cf6047417080651006237c305848f0c321aac38085010266011419a883f105e28e2355c8d911aa175446f86190c160474401867b05c2208c505883f105e04644be8a388bab0e8c46944f5895e133450a411d900619ec4c1406591b2237c4688065100620d433d882280cb200c290806505c20e4c46a88030c3219ec411882f0d4228e41d188d280cb19ec4118839105e1a8452386e700ae1aac46a806504561ebc31084a1138611644f9825d12a6196c30384f5023a1d742ea88a5112e1d4c4244065919a235450f82bd007a0e4c17083fd00ca233c4698399146202e405e844d146e07241bb81dd135e092c163834c948f0e8c4694a3991aa123c3058797135e23dc23283550c3a188c2ee85db0bb223b412f89fb0f4614b40f34557914a155a518c0e501d2039c51841498f0a05244ffc95f0b01273e3b5857e8af31c042bc49cb81861bc24dcc4c3139d241e1ff8cbd1456241c31889ca920f0ffc68d85e90516098c2f585e719ca3354478892718e6313c62e486b876a33541ff8ce50c8627fa3c4c28310d5180e0e283050975019e2628067120d0afe3c482be8a131424467454f8faa153a151c603054518ae31582a28c1f180c30743f38c56183a145c3f3051509de1f982768c5b26e43164a2b937231224dec9b9188d095e12b89bc813b02744de472196da1c824ddcb051375286630088d89233028c48c49c784a2271a49dc78508661e643cb82af119a026c49d49f7943223620c4c18911b126de51588d88c9b1c5c326496d936e233240ec08912d901c603580708fe3019c3f847c585be05041c4886e8e2728e446c412585de04920e5c3fd03951b463e289f685ff1c4c46e421185fe2332063c0c7042119f633e86d08e4b2074469466f8e4a19ba171c7c50aa60b8a103c669040d28ee01b80e7031601240364a29884228ea456c785115924164a388228097233c073804a91b729dc53a8a29020111f604d890506b504a646684e712da11f208fc129023d1c4625088da8aef1c440f341ff83fe15da522c6e70ee2015c21980d6948707342c14035844e00d2061c0c311a929060ce819f116d04fe09f813d0371267610d82bd133a250c4cc4035827e00d232cc68b103d0fbe5af8a0285db0a1417642bf857e0fbc32c42ed861a0bb409245a596a6169251fcc4f18b1235e46b88cc947b1e943b847a98f5227ba462c8a70eba0c144624a3b928e19940de46198f2e20e430c474d860a1d3247fc76b0b01107e20f84bc8c33186448f40278bce009a0b6c8d106060c240b5c16d11fe05aa10bc2171375245e48b89ba93e715044b485828fef208c29089f311f21fdc4fa869f138526fe60e89be947312fc3108a18946f11342a04a3583ba15023b6c8f10ed928ce17c82e113c528c607582e11326016a434c4f316a5094e15e82528a3f234c573818f0511102612381be872322dc43440f794ee03dc53a402787ca11dc1f9851f0516009c1314327864e248419041cb87220f8c16081cb081128be17782ed10021ac2516c87504951bc630588bb0b05180626586008d73193c37886b883231c040c84a2b8c160d6a4a8c4210a41169e4a888d48957169c2554a29800a1472092c13d0249289e0ea80d689831a2c4c141898c4213020b4c18902d128961da8cd4849f015c127470398221c0c60945a79412169a4e0cc1118261c244e049d393a613a2511c8d315ce063c2534a1395a623444698ae7031e284a0cac9bf032928866028a14943f287404d8904943b028c12e41c18c360702081c10301fd286e5b587209433182c2c24a17960626ea4c1c8231306207a50acc1b137d09ae5a9826a942712a420f4a11807e00f435940458f2e0112135cc0516ce09ac5f8427b937e09ec60d4a0f8c6a31cc31b89270ee9283620f8b28941714843ef88229413107c2714a07907e208a284c4950a11281628f8026940323c468d8a0090f321e44384a0396ce09aa500ccd519ca27fe2f3889c8eeb18f447887750da9011619a804493fb1efc428846693f70c143cd81c5066a25cc327858893f30e744694169839205a24fbc553124500ce0278099006527d626581bd08b6083a4f9c7d30cc5271e2cc8597039a271a4f4c655106a27a24f8c0310619153e29d854f0a7104960ce812486bf15143048565026e0f6a140c28106bd27be3c286830f01222e445888511d927b618682a889fb0af441a888d0a0613f42438947022112760de822b893a08aa4f5c7d1113623224f4c5470fd9279e2d485aa8ccb192433246158ac603e429b45618c2a15824f2c76b0add036606c88ce93c7) (q (ReplayFast.packedGroup 6 0xb3c163850a9153233c5308893095913e621983a709f2233c04d80ed01bd22865f389e685870b0c450485d85e223ba0c9caf915f6234c42e81928a0b0e9c28280d688bf2384395845e90d719ec428886a910f237c33388a890d7199c3d786e286e30dc44ff40f3919e10f41a6804903a603cc12546878d0e239a3d5cccd198633446738a8e8f3b333443547878f0e221a3bfc12d0cd20cfa3bec94700e206f2386cccd1986334467385ef04ee17ac42f849a8d67237c40b87aa805308bc01445d38c3a001a2c7c7cd0e1a087a1cdc3f107350d2621e82b984060d22014c02911c2235443e82b91272237a1f5c215118d0e0633c88ac82af110c228411b8f2e110c08d864902ad046e30888bb0236158a0abc1570d650ae60148a8b11c108763ce82b284131014104409985b228a2014c0290132233430884c70b0504a60e68a3481330264467805500520b9c1cf84050596026c38f88d50c1228d415c8099119e101404d82cb11aa182451a80ed05ce1c7c02a80290a82104c10e81dd0efa1dfc3bc80d9107a0e9c39f8a9d0252237a15cc37f107e2a7454883a705ce101438f839f06fe0e1c41f87850c121a0c39f88cf01da237c3c287150253100c4d6895f0c9e174a04cc0291552237a014c2e7080a1c7c094839f05ce101404c837f070e20fc38f88df1556233c02a820913320b2c04d8287050a0a0c16182b911aa182451a80e501d2039c058802903720e0433388b50a8207740be858f12890e06173843d024e0d1c1f683808253233430884430f2e0fac09488cd0c2212fc2c14129919e0b2c54a828711be2354387848f014604a451ac8cf00aa28d41254aab91aa18244b444178cf6105a4a2c67b12f1026620280990c12235204cc09912d2233a455c1dd12890bae45588de8133051c1758209119900a604c802885d7051c48c82ea95531c543d447278c42181210ec2bd028e295a0edc1db0439052e0a589630e4d2a9e05082aa8947121c2514aa5891a28e2551c43b0ead269630e825e91031c54440876913492a8643e8402803f1da400f4a9f8a7e12721afc35f11a922d646f88a711692a7646a85450aca04dc1ed4a9b8a8a294254cc79708860fd254bc6110a212a5648c8582927324e44704a93825623a2288c8bb0b05064e0c981be803f1d941828441003d07f628888e083f707f40fd4a91946a035a1b2c4d306c92a3e44e885f09350a9e1ed85650f1a0a9a42fcccd07fe217a2d0c5810b42106a4ffc1eb11d926b6201830513fd127616c849c928b04b40bc48598c1215022c6c58d04bd1d4e3a98857142d1dce30e8540803f007c2284209845e1dca0fec1fd04111e064a2878085930b241564105820a01b23a9c4b110b226ea109c62104250e061f383808927233c07284928b2b04841a9834284cf0b2c4d640e380aa0b2c37c826681a3165400f80d101c6097c3a94a8d8c1225a2545c71911bd293658e8b27149a23524a5c8cf01ca252a4b4c58312d21502544c2bd116e0e5a527c60b098e160a312ca4f11a917865fe86290c4a3044609870918121bfc30d85e10e432d4c3904a87827606fa542c0cf04f229843898a4a847b08f412182aa9093186c4244a8380ee151c51c4a81906a19ec4124439919a131421c4a7f897e26da447c7cb08a6233c310888e94fb00f415e80b894b7296c46a4995919a292c4ca4a7b92fe263a53ccc1f0c590dce62c837292d7266c27988d4918323542d184f3133505be0b788c112d529ce32a86b294e3195435e49e797fa13344f34a6f839202e2536c99f120529ae15e82b294d322ec4db4a6785720b1c15749c585720d323c4ca030c072c9c3bb45d3938a180a24ac22d0f110a2e24a85d284c70a2c1314a658d06208a531c25f14bb157c4b984228f5313443d4453b91aa176429d859693f327e446a4a5b891e182c23249b58e0221f44da403380660c4a4f2c88d13c9094e01e825293cb12344f240cd900e033420d44818ed612042b74a5998de0b4a52bc09b0569295645c8c0894a7067c03c49f9891e182c099496392c6174a47fc48b11fd19be4fc866e94a31d741ed4a4f891e182c29b4a4d897a21a205ac86d0d9e07341bb80b4948f1b3c1824a398eba16ba153c137060909de13b82a685ab236430582d486e731cc637892706e528c63bb8a0291af29dc28e8a74911f233c25087af111e27d221cc8cd0f2e10e446b49f192e622d24e8c48d093212ea4dfc94907a925f646a860b13a124d6358831292271f24326490781da1132471c0cf0951212660487f7983e26f2355cc4f0b5919be401867b130516a604d89f1055502de01e82bd016d14f63e5853d0a9a14e22a5ca15137e1c242d4854b1335175616983c686e7243c3b7406586e601922d5cbe709e9135e330866e8313317c639411d806224d2032c5d50cf6235408e82e1197a01945f388d911be23440c483b710fa238c4f587d70fb20c9c666860106a20d4c4be8c7b15a6298406784b109e613345fe8b5f07fe13b46768269013a002c46886f1163a23345258b2b02022654275891313760fcc59386291686135c25e8a1b16a6186c5018c0917e2307c602862d142a28ac31888d315ce063c253899b0b5216ac6228c5f18e60a4431e892711e2335467285e707ca0a2c1318a0508ee338c6688cc1121e31bc6278c588313047461c85d5099a) (ReplayFast.packedGroup 6 0x2b664fa8a1a94272354444886c8c4f23544468626934b0b0c3ad477783aa1dda1e2c3a70789210635382588e0b174431189a48c8b32f41ff88610c8a2102313c70511a9187e30f86270bca3022501cb1d13e9245e56c8a61019e245c5098a0295bb08ac04c4adb8596026c4f641a5834a069c06b4ad995b2292c13c89171426280a56cc8d511b2182c24a44a984f212a2289c4a10f5e144a56bc6570b0127ae305848f111a27aa007c00d001e0fba56ac233046a0fba4f6c8010f6e27b24fbc67b0f35036602a82cb01b1230e26389f68357185c0d5460391a604ac46143ef87de1a9c3014acf95de285a566c8b7057a2a9a565cb5f143529360cf87778eee0fba501ca4d16be280a564c6230f991a1e26984d50d0e162a4e2c8cf026e037a160c2c113892b1e46e8715083505c62218170958b2364310835a8a9712bc2a54ac396822d5a560c80b101e23b20abc83d02ad2a765fe84cd1441152e560854a90571874302444f891e13c2108c44f04211c4641a882a831704642394185809a062c0c242118c1608420d5c12d03561c420c3c1bd0c96061a376c0af0dd9205e31084a1102d254e4698127074605e2495c947104121ee43d88e08913112c495437d8f2e0df2108c48904211cb646888450a921cb239fc73f038924a641e8a9c83ff0e1c4f0837e83e707cc0ff458d925223521b3c3670b191e760e28305133d128e34a820e86bb235430484a286b3237c62784ed18b231cc63781f1924e243c1e3879c826f07c41ac835d10e904c609881370b5d109621288d886971bac1a589529583179450a4913980a28544898c12957f2c7446a84bd157b2a14509499999aa18fc4cc4abb8dc6068c3754213919e1ebc10949d185c20d3419247d38eba0c144e881c48ab31f4c2ac4a9d8d0619e23b1c4990ed61d8a54bc8d90c422162164c21b0591180e46a8b1d0c05162e0de86610b1521ee3e3887a951f237c32d894e94bb297446f45118a222362546c8d510fa123c2cc4a8391be0c1432d8715145129f63a283348e9b0b643a6487b90f60862534c7450f351fa622987e8936308d411989b10cd527c646a84530fd208044dfc84d10a61f322ddc94d0a7e16ec1ed49b1824e075a018c2350061218e380886307b9075e0dc81d713611ffe37b87fe935b1e14539412387e20b84091492f88ae083a36acc4318be18d431b863d151e1b52495c7d110a2207a489ca150a961bfc60846ab921e081e3558c7083f7077412e405d80ba07ec10348c591be12643b5889f0e3227c44924879913e21e2344c68912250f6647089bf07b121e638c87c710f1172e096812b0b95223e10a880890df00a4468418792561aea0b5c8d1022e061c0b54515828221ba245c4bf09161e5c28a84430c2213c212bc25715f202741348ad315a224bc57d44d9814613623ccc2bd0f31007e00f88d089fb13f446e45918f92223a068c59101a122f646288de86bf0d7c468475f935a237205ac75f016911861658433117a0eca213c42708c124e603b893894a32a74468473f8e7e234208dc11b11a1293e54b88d8944f29a446c49eb81122a0a4f4ca5111a911f6051847c93cb22344f4406780d6019a222c7a5088926e651388ce829704bc0a54981951a23621c0c715070125a653e88cc8427084c4674963949e236205bc0b7119923fe47f88dc8903120446e466593ca23722acc7170cc9143e38c89ea843323842ac89810a1d07be10c81ee8ba3258c2e8450583ba1412440c88111b91ede11887b6892b25a446c42d185ea1252115c71b1371064e38d822a80330b0c1684015803200540c94ab991b2182c4b44ab785c207e23fec37710fa1ff255ac6a117cd2ace01e84728edb32f43b64ab190a21fa2403c43d03f105260a488dc8ceb078c0e381c50e02201a03dc8cd01ca01ec05d44738cea2342175c2eb08e50fd632b83f494ff1c6446e493f85ce1c7a1fdc8d1107a110c1fd44ff91a220f453f444588661ebc222893e820710f44d740ff89fe235207ec0ff020603f421e4aaf91a229fe29f872c92ab233c1658055008d24ae4aa86b689ff122427f45238d0a148a3d4c7150f51079653f88d881df074c07781e491f7236430589688cb3214447d86588cf319e441148ab915605ee495817a955b1b9c04587569557028c26382b08893112407685128ab721ec2ad4aa990a20d5a0f7c20503dd2a561018964951f339466a88f1124e2a2e51f8c748947128c46a472b8816092c46f83a70866227c395855c8f5733341da8cd50f550f4e175889f07a50ae617981f105710d261a481be80b706fc0fb805a88c311845014a2991be1e9420c48e591ca102a513c1d5092527fe4698673037e04840bf41bb825607540dd4039807206e22c2c8d90c0e18742c2498583920792385c10d026a07121cdc39b11c119e64c288208b1f19e44bc421f8b1e1c2c10f47538be6234c5738aef0ea527d65938b431059275646a861313a9279e3d2868b0cce1b8a154c0a3055126ce22589f490d331644938c6f11e2243c66a8cc119ca217c2b8c49b1139059e08c81cd007e15c40b3446184f217cc5778a171652118443488d482d305a4468499999ca257e2f3889c8303234c0c080610ce508a631082288f331e64066494591321932496c6f7125924e6041843f136523be4678081144d05ae0b588d0915b))) (q (ReplayFast.packedGroup 6 0x236405b88d308020ff414c82a518f6018c05588df11aa18ac0ec8ced17fa0af40b581c7099a18a403c80fd089a27ca03cc4cd163a2b4c134809d11a200f417c812b16be0fc45fe80e103f219a4401817302ee0e944b789c313ea2c9c10a8ab504fe286c55f8c391a3626440b783e90fee041403c81c302e9071e0b58b1d15a609a404e80ab05f20d841f888d302561d1c33f8a410436089445b8227061a0884050807d11b202dc20083fd05322d7c1528c7b00c6237c46a862b03b233b45fe802d038e0ff420082bd01fa11344f941c781c207e4334880302e60e944e189f5164e2ad450d8abf0c36264448d88d1072600f417c8bfd01c219a461c896f13860fa410a8ab51a360f5c5f88993180a07244de847300f2045c13d417584d628520b5c8d10726234c0b5867f1482086c45b8227061a0884050807d06c20fc405b812b08020ff414c806301560be40b7896b10a905be030835110060e9407086690d42270a082c673020a06fa055c8d9044a02dc170836111a619fc52088b7044e0c3411080a108020ff414c806311aa0af440f880303f203f422689f280f330e446e8c4318be18d41ac406391aa233c47780790102237406f89c505c202ac1bb83f1037607e41cc817702ea21d4031839b11e61ff40b7405b838e016a0bcc17911a5062e0c588d4836b235428089070975062e48d84f282df23441c9816e816f0fc45208227061a146446a825111a200f445b8a41044e0c340c588d90c42234c46a825111a223644b5898b11ba21f45058221014202dc1bb8225092a097431d846b10e220fc0da85970b7d062e4678079010223741bb887d11a6235446883f10376177c2cc8597072607340c5425191b2089c1868a4105c21ecc46a87010c120eac46a88d90c1222dc113830d09120ddc12885b68913294c24a88ce86c322dc112885103b2254445b8227061a237410d822503b208840508a410cfe01a42448b0308660a6428c888711be0e9c3b8856b0d321a7446a837705c226d41b04b03844a086c428867f0cf21a84581866711bd2c0e4e186e900ae23bc46949cf942e215c06748279412215c271439f90060e7c413449791be125c4e747e7908a1f9a580cb1d094d11e645d861108f12bfe04589ac95fb237c3d7894e95f719543c286ba93ab2354247888d13a924de192893706412be659e87208ab7185c1f8855a928b25140de40cf819e26ec57388e295eb237417fc655111a29ec17f4aed95ee17cc571ca6115ca292a2fdc5fb15f12b664578a8309d62b62558c8af150613ac5788afa84732bdc11c49bd984226f2515cc21145518b6610862c9173307c515461f9172187a542c8b91815186e30d861e84af095c596400b84ae002a04ec09d16552a0e04e8b2c915f027400544bd915e12f2271c8af09c512c64578b2884f309e425845f384f217ca067c0cf096126c64228ae2917b05044d848598bb222f2063c0c71199162e42c88d8828b05142c541e78f26079a484c90911bd198e33188dc925f086c49740d981b2233a461c8c311b1210e44488429393022454148418f7e2ac22adc55b11c1019e034806685cb04f4172452d939223621d6c71b075912ee24c84ba836314b40d8405d80be01722acc6810ab11d4e47082ed108118ae5428a4b04f21d4c5428a4b04f217cc04e8b2d16be2bb43158a1b163a27d24d5cb5f04f217cc04e875315da18ac50d89ab15e91ab622086ad0d521d7a571c5490d7e195444687ec957b20f433c4a85950a12fc53080cf0be602745af875315da2cb455e862a806708942028032957b280c50d4a858c1614d24d5cae711a6233c5308893135520b65af8ae704ae2ccc5718a850c561d4c416490b8c76242a459cae704ae085c5768b5f0c56286c55e8af48e631cc44594af989d62be256cc62b163a2b6257dca1b0c552be656c862a905b20b450d4af7819e17ca57acb2d165225ea579c2f10a292bc659984f315852bb60058b2d09d520b65968b4110592bae4678a61112608e2574c8d915cb18840f24ae39666002c2ff84eb09e62c7c5954ab38cae118a505c71911bd27660e6847292d7073424a42e5824e0b92253c4a712d51eee5fe8c0503291db665e86310c6e1eec3b649c98c12160a0f3c6f30a4e079a4abc95711a11fd646782cb0fe924263b580fb14b9191631f8cd70c89239604889c89157234c0ee812d115521be09288008e3f1c7c43741098dda042245fc8df11ba143c46a482b849610cc47243cb85620f2c15647f5919e015447744e5802e03dc27284908b271d742c947c38b7a22fa0ebc9610b4d050e0a181d68ae7012420841b5839a04642b981b48c072424469419791a6065c3e1417b91a60e8c095860303aa01540bd47c391a607543fa4663911a2762103cc3b0b7a081a326c607105505463e1864d02a2198a376c6ed0dc512ee24685db0ed612ea063c43f018e139a085c8cd0886042a017c6f71415008e011802f01b5295e469850b028205fa4b2c35d08a524be15e8a568c07234c02a83a30c0524b61028964921b1e5c496479f8cfe08bc19a877111bd15de112840506fd10c6218892e836f2364263890c836b2acc46841b391a2211421d8562836306d40d981b1036e1e7c2bb4ae190060e744c141fd91c21c640fe4adf8f2e05c20bcc17b02f12666478899882e705cc5738af9159d) (q (ReplayFast.packedGroup 6 0x64441787df04be2b5a10ec8dd0c16238438c84d706d614420ebc283050a04fc2768ae70016095c27581dd0e0e0c3457882e512a6003c5658bfd14aa0a8c3148a79078503ee076840c808f33b446f801d0c3a188c09981b11a36188446784f311ba0adc63d867b05fe13b42478c39189e2b9c005850715ee2bbc4e7825709d60774305805712ce268c14a82eb1666075c58e8b27167a1c8415180fb119e237417f8797091e182c02b8393043608ec35b89af0bb2177c2ed835513f6000c049843f0c6a10f427380a3008e03940e587f9115a261207dcbe70bc21b6c36f83a3045a24f40bc80fb085e0f4c29982ee83af182c46e848f11be0bfc1758b33003a1874311813319da06c414a850715ce2bdc57789cf04ae259c68d84f3056e31ec2768c39189e002c2758b1d164e0c7c31088cf056e0acc311861d0c3219ec3cb848f0c160e4c535823f135e296c1aa85d90bb6087448c882303ae27ea10ec5d908e21e5c247860b0c6a08743ae83050d520a7a18fcbe70c1e2cf4390861b16be0fa451884e885df14144a742eb8b6e1c0a0ebc82f03ad0a7e32d8588852b23743cb848f03ba182c02b81af0c6a088c1ee8701060e240c4bf899e84470cec19b81788363188446786230c3a237446f82b718f6186417f84ed091e30e400e84cd189e2b9c005850715ee2bbc4e7825709d6077430580571006214442686dd0dae05e412f812b08322bc438e822317ce0e4c2d381b1052a08fc11d82b2852b2374247860b135e0cbc52d8863133e1d72111c6e117fa346c307862907d21db456582ee8267237430c848f10fa1c6409989010add04ce46e848f0c1621f409988dd0f2e26ec29085f10c6904560ee801d00ae04ac0bc880311be237417f81250f2e123c3058559065a06bc31a8115050a0a0c143830d027e0c1c0e882230e020a7c14a83270cae1d7c2a788eb090a099e1d385288447015c358896d0652029c479411590a223743cb848f136a1bfc4bf871b131e267c08a84f101161a9421085f8835f13142618950826308bc11140fb919e07741d18179085e00ec13340a590a2254201dc8cf05962004052803a803b2344305801d107a221a00ec8df003a0fec27f81ae803b237c46e80fb11a2110c0ee80570e1e103427d88cf013603b420583a70fe20fec182883d03ba13ec02b88cf013603b4125843308160e9c46f88dd003a23843cb848f11a2110c3058aaf11321c9409882b7006504c635c8a9907ee04c42bf41af898a23743cb88bb05b219243af41318e6e045207dc8dd0f2e123c46884430c1621f438c842d0c9203ec2b580950c6a255c29f88ba81f723442a281310b0d035e3c986f30d6900ee01d80d6803b234446f860b07f620f444388dd0f2e26ec47088df07f6182c468883d110e23743cb89bb0c32123c221845109fe077402b82e101f60a1c39184030ebe1c044428649117610341d689090a4e06f430b81af003a07442cf830d00b2060a07dc8d1107a0b8446f83fb0c16221c46e8797060a123c1bd811909fe19ec22180fb11ba182c4cc8797091e20f433d84430c160ea44b786c7047a1af432b86490c9e0c7c45d89bc81f70e543ab84b515be0fdc20686c501f615f41758114937b045420649bb91ba1c642b54999898e160a4c5c43915b921be3fa886e890b026416c848492df028c2c142bf906a114c410415b8b2a0d22015c8cf11be015c36d86df04360b2c4ce8505146a0afc4a784e7112e00aa0a7c15b029e060a177c6c70dc20bba4b3cb1d13e925262db83da920f25f437847fd98261ff210eca6b0439076e1f682cf03b509c652a827091f3246c4ef473f98721fda384cbf102ed13a65f8873e843b087427447078b6e0bb4381c2e1136a166237fc9b5060d17865fe84f3163a2c9c59e87210bc226441f4876d0fee304460987030e121bfc38385e5120523ce27d88ce91d7116c24e4889816e0c4a443c09501221142283ca610a0e297a07ac54f038903ce467843d01ea03ca42ac12b074605e2418c8d10a920dea3fecbfd14411f0e3e287250cd51cfe3b68177950a05da206c79708190e561ca8aaf11751b5661d86d48da7213441888228d6f08ec52d463b90a223e231ac09301221032177cc1317fa212213ec2ef04f90cf6311821e86730ce419e81788bcb188c30e888a8bab028c2c14573919e01fc072840a8027183448f40118026004446782f3013615ca23cc06900d611e22e7c8df189e13b462c8c7318de1752138c7f704e226f22e6cc5d0c6231cc31b8927133116fe1f683e711d515ae55088dc8ac321444f3448995e22c7c4fa444f91a22b7c39f440d8c16113a1e1c7f70ed90e6646886090f1a1c2a1c6c96703790d0633587c4854b028c155400d801a1a9c08742118422233214cc0910d6d081e3e1820684ff0d044a4834484f72114444878b0ac109e62e788ab0b9909ae1128a6a84a32d7c50d42279a360f0c68c41c7871a15da0e1ca7902ea18b20bbc7f7137a05d62f28c048097233c165804a812f233c040805505e6025c20641739006234c0ea812b009205e20b7c6d30d921aea0b5cb27020b09e44dd8ae7095102ae219839712860ab203cc8df09422bf2031ca41116e089c186822101420d8446c80b711a610041fe829900c6235403c860913e501e633f8a410436089445b8227061a0884050807d06c2) (ReplayFast.packedGroup 6 0x444141828505c2237c46e8329189e30e468d84ed111a292c2f988cd00ae0b9409f830d014207441c887b70d620a7c0108453093a2f9c5fe82a119da121c5308aeb099a31ec4e78b5f15b218a41f4862f02c20fc41eb89650a6e0c4418c89d882c3292c2f98a8315e209444c887f718ba31cc49383c70ede243c6378c59188628546028bf114622c74593413991a218244438182825f04e4143866505c2015c172830d053e27f454082ff1006279440981f9025d04e646886090a921f9c443847d0aca06cc07881390ece05843af831f08321df421981df0a5619ac17f41838366114c09ac487063e1d9c51c411185c2237c46e888d106a23341e9818d026a063417088df11ba0ca412c8a4b0be62c7404e8af1115e13cc59985ff07b20f8c28c83ed13460f4c6278c391a3613b432a888d106a23340c782d117fa19ec266811118f6060c29e86d10a86248c3f68ae7025a2bbc50b8b27167a1c84151862907d218bc03c88cf1152026c5338a0916be16944cd8a5517e61eec3fb8c4318ba173c62c8c7318de249c487876f19da0e7452b418391be0b8446e888d065206346278259163a14641f683d907c60b440888c7b099a2ff452585f3013a2bc445784f3166617fc4d18c3909da233417588cf14c22bac4e7825116be2c9c1518a310c5229541f487f70c5e31746398927078e08845af82eb031e0ca468d84ed09e6292c4668057128a023c57388a91412266c5f987bb18863164637890f05de233c04d814103050bbe67689fd0edd04d646886090a921f9c1ae841d110e11f409a89d708d21c2c15381b302c227244a289230b7229744a787350866099432840798c4201e44ac8749041a1b5c23741118cf6195441a87850e2a0bbc5638647105214f441081c702210b4605286e11501063617088df11ba0ca412c8a4b0be62c7404e8af1115e13cc59985ff07b20f8c28c83ed1346313c61c8d1b09da233402b87bf0fc61f243e5832d031e06345fe84cd05d60c1c4678a6115d631ec04d89cf04a22d7c59382a3146218a452a83e90fee18bc62e8c73124e0f1c16888df11ba1f2c17588cf0f920c1c3f1832d05c2223411042d188a6023c57388a91412266c5f987bb18863164637890f0ede33b420981828443121c3678220831b0ca43f1832d0f961f241ec8317031a0b443e582e50f6e02840dc875b134a076415e8453128e022c4a0432d91a218240d9896486531f1c33b412f825e203c40585d90caa22340a5861d0c4611d420d88430e09024636f86cb0db6267410584190eae1ce40488a468443233404d867b111a237c41a805703b2121c38d8481063e140c19a830505660abc0488757044222dc09f81270ada0464337853702f20324226431f890e1c6c2b7430791ce0e020c6c8350f521a0c1b288cf037a24bc57f4183919e09740ee8183031a22b451642ff906a19ec19a8825109a214c36b86dd08321d943b48305012602540488a710f2a11d43e686070ba50bbe343838085d71a2447541c78282071a14fc2350d61095e170814704ad0a5602b880302f1095e1ce83870aed02de05b8aa68447243410ec649117508464cd854a83af238444d847a83630bb428c41af922e2fc2054c0a913dd064620f818a82bb229c2a84159810e0842087c113021d05363db82ec8267049447781b88263007447b41158d8e1b843fe40a5845e101449f402b919e026c2b9401d91be0074470889f03fa237200ec01d080a182c33d802b106a160c41084c50986114a015c3ff197a1884311861d003a04540c788df16be19ec67684cd189e2b9c005850715ee2bbc4e7825709d6182c02b86390b06258c26284c318f6029466688dd091e13b430c891d1a36259c50d82a3187200ac33d88df03ba04ac2e285c3129205e440183a50a4220bc0ae8a62805700ac2838ae715ee2bbc4e7825712ce002c2758a1b0546346c1ff8cbd0dc22ff431483e90c5e18dc31e895f19ca3354478892718e631743fb8a5514622c74593402b90460ea44178ad311c62834518861f07d218bc31b863d12be339466a88f1124e31cc62e87f702ee29545f88bfd17ce1abc01541158cf6234427f84430ce2109441e88bb06ae053436386bd0f2e2372023c97d13f21d3200ec8df043a007446f88dd05fe011c1c48141197a13b43cb848f187213346278ae70016141c57b8aef139e095c27581dd0c16015c173813117fa0e741ba87c307fe05e42bb8b3315e2076414282b717ce13cc63d860f0c520fa43178637022a2374247860b10fa1c6448e8457060d045668d8b1d164e2cf439089910fee3174639892711e218fc09988dd05fe123c1118331022a0f72099cccd19aa339444e849b10be33044878c6f18b2310c50a8c0517e2293428c83d5065e04564d780fb8e02029e46e87970cae29ec43b404791be087417088df11ba0bfc1ff82b718f6186433d8ced197a13b42478c39003a13346278ae70016141c57b8aef139e095c0ee860b00ae13cc310861d0c46233c0998d1b0362011c1428283050e04fc0c180a7008e0a1c67688df0c3a188c09981b10c42233c46e822b0f2e123c0ee860b00ae199c08a88a7116a06bc31a87230a9e030404c898b074e022c23e80fb0815029e66681d7006a2f9c053823117fa2c745938b5f0491029e46e879700ae029c358844702b2139c41185210126))))) (q (q (q (ReplayFast.packedGroup 6 0x1cc410a40098c460022217c4590a2e144a215cb3309e62be2047c60b0a460074047442789861fc218dc31b0f0106c60d888e08837014c42a44138dce1bac3348602880f05ec467408b997a346c6228c5f18e6249c47888a31982243c0458c6e87ef28344bd8a1b07ea2c740c843f5899a2ff44c88a79199a0ffc65e8d1b17e22a740ba86d509da313c3b643e390fa27e21ecc72109e50e4641e8390861f10744bc42df94c22d7c4d584ad061e0c72150c48b008905b61aa87ec82870b7c468814102561a9c3d98143054205b21ebca1b063904463c6811087a72f9c5fe84cd10910f0e31084bf13d61424022439995a609a45418af114362ac465e83ff02c20c721c8c7850b1d0e1e467889314c222a4413430f861e246a1bdc2eb0c1225e403a8087091a176c4f484650aea0fd21bacbf115390dce3ca891e86c31884351435d966612aa0acca310e11021646684bf010a056219dc7c908550cde146882682eb22e40ba8a2a80d701a40358a18865b29dc2978a7484df09bc51d42238f2e088c4e9431d8c3e04e41f485cc862f0b84570830b03f10c3e0c8885709790c062658ac485d7182403b8089153509ee30f827b02732ff452a813885af177c09d42af86020c3a14fc7d90fae18020cacbf3180a065213dc3e90ed9093e3038772844304941b0420b91a2063c5698a4b084e187c1f4876d02ee2c045f941a591ba0c1418f4197832e10f20cdc7e706aa0b7c54941398fee133208ac00710f6237a088c88d0c1215241ae810d04410306505889f0d6502565068b5f1461022e6278c5880672f9c2d584af145500860ae85050181001e00388d10c12125408888df119a001c04a802110ce022c46788dd11a2182423e88370a922234344835d08a6251448a87e703be26241738355073200cc1ce812d0cb6066c10583470cda1e543c7861707820abc16b873513e1044646f80070222234441b860910ce022c2a4878d022a2372088c8df012a001c46888370c1215243c688670116093c20384db0222237208ac4a112b215241758965062d0446468835d13fa23442a4888d05c2219c045860908a61f6c26c89450fce200c36b86dd13120d5409683470c2e253c2e0835a812b001c46f88dd11a2219c04586090222025429e87e910a61b5c13d88370e2a007c514411189a60c7425940918f16210a003c007108101e65418a031595001e46e88df0042223403c8931000e116c17581930a861f2c41a865505c21fb41aa8a9303f2200c3ed4007804201e4095819d033e237c00388cd00ae233c04d81d515b60a54048867b106a00bc4678689111a015c0d381a5082210cc07684bb0f36151c29e85d90d9e189c0de808b155a29cc36187390e6a1062048c19d148224d203cc88d11be20d433d86550122116c17581930a861f2c29e898905c21fb4096835500f21fa2048cc39119a001c46f8115119e313c27684cd149617cc4578b3309e617fc5f38aeb14c2273c5418a030c1e2b2c30d8337012208245fe899114f218bc3fb8c5d18e631ec49383c70652346c666818f163a0cb45938b3d0b4a2fc46028a1518863164637890f076a3354321870d059a16b44508b5f133501e640186e1068e185c03c409180ae23340038337053e008446f8115119e313c52585f3115e2ccc27985ff17ce2bac53089cf1506280c3078acb0c3620d433d865502220ca468d84ed111a31ec666818f05060a1c61c809107de19941f48bfd16be0cb45f88709116218bc4cd891318ba22846218c730b5a173c103892705760b3409c43379872233400388df022a2f9c52585f315d629844e78ced0652346c276818f189e292c2f988af166613cc2ff8a831406183c565861b07d218bc63d8b1d065a2c9c59e85a517e20cbc27a8b5f1335045646f800718f6063c525862b05320cdc22c845b12b20bac0c984a108a62b9c5af8c4f0be62bbc50b84f31506280c565854319da0ca468d8b3309da2c7418b8ad3122e12a430f8a0913362fcc54281c30c5e045461c832e866f001c14c8ced119a0af401e862b11be0ca468d84f309da223463d818f149617cc4678a6115d6026c05a899d139e313c58e81b517fa2d7c5418a03164e27043148acb1462295453c862f065a266c5f987bb0e7e31746398927078e1dbc4878c6f18b230e4621432f989e05dc6218c5d0b9e0dca08ac11508cd0cb658e88cd1666292c5048ae711510bfe40b8a688517176c14540a9924e346c3ba4007800e237204ac1bd08a6192c0a240938b5a243c16687aa800f001c3418835135a022c32a87850d761b1c36287110f961f2447380a8800f233415e800708b2188446f89c905d614f450f832d146d001e14c832f0126025400388df06ca0bfa198c60d10661e1a197c8cd119e00f444682bd013602d446f89c9036a0712196c51d0fa50c5e304831713d10c6657388e2862f16ec5474311857a0d842d442ff91be1c5422b868b08a6130423586fd0dae214c41982f784be28a2177c30d07b10b465068ae709590a8603e8672816f0bd417b80b685330e7417881c684431b344d8418d8f0a2b1a0c1cb3314122b9c2564161963a1e22003c6070c3a175c003408f811e181209cc63d0f5504be19a8588822302bc14c402191be20d446688dd111a19540888285050e199409788df11ba223441a87e302721f2c3e487e30f7e) (q (ReplayFast.packedGroup 6 0x208415f8853109a1f2c267845b015a26cc32684490c1a00fc05f825f01720ddc161846280d301a42668bfd149617cc4578b3309e617fc009818f15d6285c5418ac317ce183c314800715ce22a4506842b132229e459e88df11ba050c63d83291a3613b46768b1d141216945f88a9d02ea18c45af899b1142311462f8c7303e230e41034069800e19ec41a8823109a233c04d82bd11ba223446f81b5002600f405a8335000e19ec41a882100d2001c46f88dd09da2ccc2798a4b0be6004c0c78aeb142e2a0c5618ae7115228342158bfd16be28c452a862b0c3e133453c8b1d070e266c5f9819502ea18c40a18c7b119e224c53083291a3633b4569825b188a317c1ac406992ca195430485490b1607b421d83db15921e3c35e4041909a214c1b287150f4a0cc4446806909aa128c3c0864d14861e0c18a825f008226fc44b85fd0b2e1f743f2846a82871a2418387cb028505b632a8835111a05b455b41678cf60cd42094151831e28345af8a30829707244b44143906a11aa09acb3316be2b9c46088cb15a504be17a892c8223238c57184a8821f2f9c5fe8aef142e2a0c03c8a0305460f4c4c8861b18ba29e4507410d827a049c0bf40ad89961c9a009c00711a218244c384b70f92160c41b85490fc21852006cbe706e9001e46f8007080a21ea003c00711be0b9c43d4007801a233c46e8013000e08bc38f400791be143c46f88e1000e21aa009c0ad0f8a237c056801310f608d41ce83f103f21bec092830b08b9037626882a481a71edc0dc40ad801a233c00988df11a218242a481b311ba22340c980290f5e02b436686670fce2514396894d022a1fcc1d940ad91be064c46886090a9206cc056839d11be064c44688d10c1215240d98ab706aa114c3f340ad91c2197406940ab98720c72006c8df10f60b9c00687c50155003605580130062075404d88df045e0034003810f0cd60c340408a53066610cc3d78445015a0372006c00d002503c61768142815702ac43d88de81a7237c38c8549111a156c0cd40ab85ce237406988dd0156004a069c8d10a9218240d98845022102ae46888450c1215243c6839d06da19a44468ab70caa237c0868a51054e0244408812e801b0e741f8812b0df608d411980ab061a0abc00640ab873a2adc1f8830b07bd024e3d280aa81231e340868a510389004e46f8013080a21ea009c8dd002600a422b88d08027237c46e8093012212d446f88dd0126024446787af03261884250888d01e2195414c88350cf60f0c08a840f01a6004c467862111be151c0a585910fd9004e1bc820d0a360a2c30b88a5112e04b442e86690dd62aec1de8475002503c646f88dd0126024425c409391c2227c0fe409191be237404880070126199c04d87bf053219ec41a88510dc600bc37480f10cca1dac246871d0032198a078c6bf13ca0cd2049c8df0122199c46e888d11a218242a482e302a221140f681b3037a0b6424f84870b5e177442c897708821eb43d185668123237c46e888d073a0bc407881410caa0a6457a867b106a0454048818d0c1a059c238809303c2199424c876b091a1c74331866d0d360acc1b78597138e150c33982d9041e17dc1a5409381e20a6446f88dd111a195457a8835022a04d40c6860d02ce1bcc37b86070cf6024463d8c39099a2ff42798b33149617cc45785ff17ce2b4c0828a8315e2183c31483e9031e333427683351162151c57384a9141a10ac25583d317e218c454e8c4318be31cc49383c70c7a06843f687c70f921f2c68d8c4f1432316423d8c6f1142024a1a5c5d105fa04b403041a18296188c5604167839a050414c867b01361b9c3ab86bb007e19b43c78525020e02e40b380e90cf600c41ce81db05e2026c1c1838b026e16fc1a588e90032049c186416782ce26fc2cb418d91ba03c432a82990cf620d40488c7b187213345fe84f31666237c57a8a4b0be622bc2ff8be7026a2b4c0828a8315e2183c31483e9031e33342768c4f0c5e21e468d8ae70952283421584ab07a62fc462e8a9d18e6310c49385cf18b231bc48783b519aa190c38682cd0b5a228424a847a8123223446f87150f0a0d940488381031a2bec06684d50dea11c4382854d091504d646f80f105322bd408a88350cf6237432a888d0c12152419584b3026a2374175413592f20de419a8305038a25cc3d686e70b120684406824f08e903c633d88dd01e2237c57a811511a207b442286550a921824446832b096604d44bc8379066a0c140e2878f12e61eb4373858903421f341ed413591ba23442a488df111a182409a81b30d1214f40de40f191a221142a486090136223446f82bd044a1e3409a84b309a61c543d280f089a709ac055871d01e306cc468884512ea114c07887e68973233c31088d10c12150225ac9a1119d0576453815d14f9034e06984b4841b233c25087af0e9208341bc84b58f6a1d5a259c0871549001e098800689572d7c518448b8bc612e40de4481912e257223dc8cf112629845af88c083731a4449681b888df17740f544698b6616d42ae44678f1a1e9438a83db054e27a42d985b50f9d116646e8c3918860d62087c19d021d115e46f80a510f511365798233046a1d4a223cccd17ce0ffc68d8cbd141a28c45f88a9d1886317c639892711e23354672889d0936217c660890f18de313c62c443f8be2) (ReplayFast.packedGroup 6 0x26743158a6115ee237c46e84ed18f6313c05a894304ae30e46768ae715de273c5418af1008200d45af830d14360b941e8800f1a3609ea020c8cf133a20f433d8005016a095c41188530da633b446f88dd0e3a250c1708c4f03da182431582bd0136298463d82eb003e1ab45af824f0a82158c09481191a360eec44f8847008224dc52e856f06a20d4c1aa85b306ee0bcc1b880bd0f4609141208090816b233c4ce867b199a23740f686090c560af45308af7013631ec46f80d103960e4c14c8b5f049e15043698ae70c462bbc12f89cf15062bc450d80b5080230e46768c4f000a0ffc17086090cf6237c2768cbd163a2c9c518831d1a361c641db889f008229742d983db126604641bb8135064902d612788df11ba07b433d82990da618242a0862304be2d7c0028393039620f41d282e10c560af404d84ed03b609945358433047602d43048005008224942d983db126604641bb8135064502d661c80b481a3233c4ce88dd0c12026c63d8137080a0ff420085831872162c31188df03da19ec369824f04be2d7c3388a6115ee2b440678a8315e2286c3118ced189e00141ff8ccd107a0b84304867b0c56237c2768cbd163a0bac5938a31063a346c38c83b7113e211c26b88c50fb2297430a83a7093e16cc08c891d126e10ec4e2835508a210cc0f580d10e8504de5308af715a2033c5418af1107a233c33d88dd03da09ac4118853187229ac11d809b04ca10cc135823d000a182431588df09da2c741758b27085602445af80b4826b04dc05d4091803e0b8438c889f108e24944ba87910122110408c8451064603441aa846e8043229c01041278cf6214441e802f0cce22d42ac88a7066a0c142118aad093e245208acb3315ee22bc27985ff07e630e446f84ed11a22b4401480cf19da2a0c5788a1b0c360fa43b681150e11017614282e1071214541ce80cd117a049c1dc83c1067e017413e412998722bdc2768ad1019e2a0c5788a1b04f604565188b1d164d03e63ac8414819b0e243358514816f346c63d8c4f0ed902d668d8c7b04d626746768c4f02c209ea056c4f316662d7c4cd8b1d066d0236467841101be015c230408185c219ec41e83a9074a05cc40340718ffe0bfa034cc6f11e2243c66a8cc119ca217c013404191be202401fc08f087d001e11c8a16800b19ec003800510a2260a002c8dd000a237c344890680270af405b82ab14820962002c8df11ba004c003887b00821edc1d18835000a04bc3538407032600fc03489431042269c17c8317073501a600388df10f6237402083a3000a004c2038193007e269c46f887b0082001400987b7025e1a9c1f881b0807f1a144a384530a8605b2002c8dd000e20d446f8005032601ac229867b1041001633d88df11ba13b452585f3115e13cc59985ff00d22f9c009818f15d6285c5418af10c1e001c467803f16be286c30d8a6111260b445188bf1150a070c0408c390e1218c41498c7b058600141948d1b0caa20d402083a319da250435d80e30cd2313c62e84590b5601c438d8135011a0afa038c655106a2234281879900e214f407c81348103237c003887b007e250c020800511ba050c4cb403f80820b2c04d800511ba01a432a883500261edc44688df10f614ac01f80810136010416588dd00d2001429588df000e195441a871506620d9434188810d761a0c41a8a6510420afc0d187cb09aa161418d408189921ca4040830d085a28440ef8487128d020604d82cb0a56195441a83a30f6e22342648729061a10b40ef8487128e13f435d81e310da038c0e6820305f500fe04d82cb0a56195441a82b5055a1c743418a11016a0332002c005000e237c46e81930cfe01ac15f4005808219fc00388dd00d220d4002803f0eae1b244c14005800e237446f814300d2010433f800711ba195441a8983000a0b0c0b74005800e19fc034883510420be400988cf0136010449e88dd11be223443d808107fa100405680ed01d203ac0738137097602fc1f385bf0a1603941d1867f106a045413f8121024e06fc400800503b2114c05a8335038a10d43ab408196be020208ac255071e15a205fc13707460ae40908342815b04a405c4081949617cc45784f3166617fc0348be70026063c5758a1715062bc430788df000e094430d8c3907d2237463d83291a3613b46768c4f163a18bc5938a3117e20cbc2d5899b15ce0e1a034c8df000e01a446e819300d6114c235883480d3001c46e88df008221ec467899d06621c54260824f0db2214c42682f68083237402088df000e064c035845308d620d2020c8df000e2374020814318f60ca468d84cd17fa292c00989ab0c522f9c5af85f3031e2bac50b8a8315ce22a4506897b1436264453c84ed163a01a45f88a9d02ea18c46768c4f18ba1162034c5f315d6285c467889314c20b445af819115ce22a2020c8df000e21ec020840112860ff40098069119e00f446e888d057a02d404d81b50cf620d446781d5013604ac4118ae110420a5417c816703f210cc4a589c5010219ec41a812b07e2208c57082950302059c09e8a888083233c00988dd006a237c003887b00d2026c08a8041024a2222020c6890e2a0cc41b284c1049e214c426804108a6097c0de85430a7217242e38a5c80d3237446f80070d12223403481930c4212843d78a1d12d620d432a867b1306))) (q (ReplayFast.packedGroup 6 0x186c2c58623049e23740f6840519da001466688df17fa19ec26686d31322097c53c8be717fa264433d883d07fe13b463d8cbd189e18bc31b863d189e18245f384ed163a0bac5938a3117e22a740ba8c5d18e6249c4788cd519ca257c68d8719113e231452e83350b661d5c2ba83da80d30e3c192403f801e2f9c5998a6115ee22bc27985ff00122d7c1f98ae715de273c5418af11436186c46e8609080a33b420083fd000a0ffc1708ccd119e026c46f84ed18f632f456888e3007e0b2c51a80e901d602fc62783bf0b7e346c0cc8a0d14622fc454281c30c5e18dc31e895f19ca3354478892718e63174019899b163a024a01fcad1001e2f9c5998a6115ee22bc27985ff00122d7c1f98ae715de273c5418af11436186c2c58623049e18242c1883d11ba07b42028ced000a0ffc66688cf1126237c2768c7b197a2ff433d84cd0ce21b4c4c8811b04be29e452584b114622fc454e81750c6218dc31e867b107a18242768c4f18ba31cc49388f119aa33944af8d1b0e32227c4628a5d093e247421d88fc8013003c5f38b3314c22bdc45784f30bfe00244688ad3019e2a0c578860f007e02945fe84cd0c522d7c50d899114f2001446f88dd09da31ec65e8c4f0c5e18dc58e8ccd000a0ffc31e8be711a202945fe8a6115ee2b4c0678a8315e22d7c50d8991031e13cc59988df11ba13b463d8cbd164e024c255899b17e222842d58033188a317462c8c7318de249c48788f11982335442f886109360f941318a0508fe17d41668c390b5900fe67680050012003c46f88dd09da31ec65e8c39163a313c66683ff1666298457b88af09e617fc5f38ad3019e2a0c578860f16be286c30d83e90c5e18dc31e88d1031e2c9c04984ab13362fc438485ab18ba310c6398c59124e01a2017cb5f19da2bdc0678a8318f6237c047822b15ce247447183f6803300fc46f4009801e2f9c5308af711ba001441e8009003202945fe84cd16be20b4573862915de273c5418af11436264453c805d14c22bdc5738aef139e233c0028b5f05c2029433d818f07fe333444988df09da31ec65e8c4f0c5e30e431b863d15ee2a0c5788a1b07a60e242768c7b05d60dec3cb893b12e2292c19584ad060a111c49287190f2100660048609119e026c00c8285050604fc01782cb13da0e142a0402f8032002461c88dd000a003c5f38b3314c22bdc45784f30bfe2ff42668ae715de273c5418af10c1e18a41f4867b189e30e467682e111be13b463d8b1d05d62c9c21583d30eda346c11383d1077621f446282e508ba0cd40e88759034a223a00cc019119e20f404d867b074a076c5338009039623740f6860905c2003c1658055146a2a4407480bf074e185c2df827903d2150419e862301f10066467809b0cf633b446e8005001e2f9c5998a6115ee22bc27985ff11be2ff42668ae715de273c5418af10c1e18a461c83e90031002646e800507fe333400788cf1126298463d8cbd005e313c46f84ed18722ccc57b88af09e617fc5f38ad1019e2a0c578860f005213345fe862907d218bc31b867b107a07b43048b1d05d602f45938a4b08562cf419b83d30b4a31745f88c73153a249c6218c5918de243c2868d1b0cee21f4462800910360cd400f8aad063e0faa017c02f189e2374304800505c2003c5f388cf0136298463d80d1059628d407280e7016a089c5af811481a333b444980050752214c5998af7115e13cc2ff8be715a2033c5418af10c1e13345fe86290cf620f40f6860911be2c7417580bd164e007c525842b167a0cdc2d283f510fa231418f83351546247205ac3a302b500be61c8a61001e233c05a82090cf600141ff8ccd1126237463d8cbd16662bdc45784f30bfe2f9c56880cf15062bc430784cd17fa18a41f488df09da313c3178637107a2c741758b2708562cf41e98c5d18e6249c05e8a4b066e16945f88a9d18863164637890f0a1a346c33b88c5103625e4017893b13ed02f6175883d0c12110c3cb844f0792035c1ca841d0bca1b0205ac67b001e2b4441e88dd016a233c304809b11be0b2c51a80ed0976233c04d89a505d625e205acc3914c22ccc57b88af09e617fc0078be7019e2a0c578860f099a2ff431483e919da233c04d867b000a237c00c88dc80830cd43ac4019989e20f42768c7b163a0bac593842b07a61db468d8719113e23144bc833500321d643d8400f89e62ccc5308af7119e237c46e84ed18f6001465e862b133a2ff42668629001e2344569818f019e2c745af8a8313ea2c9c50d8a3114aa29e4049899b17e606540ba86310c6e01042878d1b016a10146278ced11ba237c2878d1b000a13b463d8cbd18ba31cc49388f1114633044878c6f18b230e462140b591a213b463d8c4f18ba31cc49388f11872310c62c8c6f121e330411b829919d90106467800f11a22d7c4ce88dd18f60a646278c39199a00141ff8cbd099a18ac5fe862914c22bdc56980cf15062c744fa8a1b164e28c452a8a7911be13b431786370c7a33b42798b33119e224c09c839918ba010468d40939412024657388e2808319dc639892711e2335467285e707ca098c502847710be33044878c6f18b2310c0ca899b066e00fc525400f919e267433d82bd0136237446f81ed107a003c55e88a71552199c112826b01261c743b8855d0af6057423886f50b821c12007c005119e) (q (ReplayFast.packedGroup 6 0x33b43148c3907d2313c31786370c7a024401c8ad3132a12c44bd8a1b012600240078b5f14c22bdc5258aeb139e2a0c467889311ba00fc04888df000a1014200803915a612c44bd8a1b132a0ffc6668cbd18f62ff426689ab0c5230e41f484ed05c20fc409587470396313c31786370c7a33b4092818f01360af403183cb163a0b1c0c8802d02723174639892711e2335467285e707ca098c502847710be33044878c6f18b2310c0ca8a231335024e5f383d318ba31cc49388f119aa33942f383e504c6281423b885f1982243c6378c5918862a745f88b1d032100e617084050cf6233c04d8609107a0d5c404808107560e94301886501ca07e433480388123298457b8a4b15d6273c0028b1d164e2d7c541803f12ce286c68d8405187233b41ff8ccd119e224c46f88dd09da31ec65e8ae713be313c16f403f9496003c004812b07e2001417088cf0136237c46e84ed007e01a4627806107fe333465e8c7b099a2ff45af8a6115ee22bc5258aeb139e2a0c27588cf024a00645f383f30c52224c56984b112f6286c4c88a790c5e18dc31e8995031e33b461c83d318ba31cc49388f119aa33942f383e504c6281423b885f1982243c6378c5918862a745f88b1d03210186018839d0f8a2a4c030823301e101a60e5867b05c2233c04d88df107a0e940fc836d03b603f433480690ced00fe5fe84cd16be298457b88af15d6273c54184eb119e049400c8be707e618a41708c7b1a362c7461c89f507d2286c1e9802b19da313c3b6402b80621f1411987528033026c01a8888801f19ec004812b07e20b8446781d511ba237c4688609107a0e940fc836d00c20d4c33482f3001e0fec27f844308a2006402b802b032d0066467809b05c2075429182d9011e10f4001804900220c1412583a713b9003e467800907e20014170812b11a220f433d83a500c207e41a982f30136313c1b6866914c22b4444988df11ba13b4525800f080a20244d58069007d003e467800911a2026c56888df11ba13b400788cf11a220f433d83a500120fc4170812b00c207e41a982f306da19a430488dd11be009c40480190e3221941d588cf013607544158049087a252c21985c3129d0066002862b0012313c56888df11ba13b45af8018801f003c46f88cf07e20b84095883d0cf60e9403081f906a60bcc1b686690c120eac01c889e801f2ff42668a6115ee22bc0678a8309d6233c4498a4b096225ec5f3860f0c52001458e8c39097a0f641e9800f16be23e2047c1e1129610cc0b340698c120eac4328038807f2bdc0678a83096225ec5af8a1b080a33b41ff8ccd18f632f468d8b1d097a23e461c831c8073237c38c88cf03aa20ac024843d129610cc4a785c2804f095c135401994c22bdc0678a83119e224c52584b112f6286c04d8c7b1a36004c61c8b1d04ae12f4676818b04f5003e1ff8ccd197a31ec61c83e90c6218dc31e8d1b17e22a746218c5f18e6313c4344009800a32f463d8b3314c22bdc45784f30bfe003c5f3801915a6033c5418af10c1e009c01c8b5f1436186c0c7806914622fc454281c311be237427680090a1e02443188637014a33b468d803f0b5630e46218c5f18e6249c47888a31982243c6378c4f18b100fe5af84f31666266c58e8092807323740048039080a19ec31d803f000a32f463d84cd1666298457b88af09e617fc0078be700322b4c0678a8315e2183c5fe862916be286c4c88a7911be13b44678893004e063c0348a3117e22a740ba86310c6e33b42878d1b011e228452580ac811f311462f8a8b124e23c44518cc1121e31bc6278c58807f237c0478adc80732ccc5308af7115e13cc2ff800f17ce006456980cf15062bc430784cd17fa18a40048027189e00145308af715a6033c5418af1031e237446f850f1a362f9c2798b3309da31ec65e83ff163a30e4593809307d22d7c21584ab0c5e266c09c8bf10c6e22842d58c5d188a081c2d68c7305a6243c16688f11982191200cc8dd0012003c00c80290cf62af200cc8dd03da006446f402791ba002400788d1004e00a433d8abc804f234446e81ed11be0066428867b00e620f430482eb024e0b64556815d0de61bd419a861d0c4612342d34009801e2f9c5998a6115ee22bc27985ff11be23742768c7b000a32f466683ff001210146768b5f07e600fc4688ad3042e063c5418af11436186c0348a3117e2009c54281c3017a1edc1d188cf00aa0b2c20083fd05c2026c46f8677079a0efc00c82e50b2a0ae406f824b03a606a41a1833f0582081401c80ba817b346c04886310c6e18f44af8ce519aa23c44938c73189e3172013cc4f004d02465f38bf1150a063c5af84f316662984019899b163a024a013cccd000a0ffc65e8c7b099a003c5f38b3314c22bdc45784f30bfe00245af83f3007e085c5418af11436186c5fe899114f2237c46e84ed15a623440c7806914622fc454e81750c6218dc31e840519da2c745f38b5f15ee2a0c5788a1b17fa264466684f3166632f459380931462266c5f888a10b5600cc6228c5d18b231cc6378927121e23c46608cd510be218401340698122283201fc00908020ff400282e1119e026c304858b03ba00fc05e82cb00aa28d40a780e901d602fc07e83af00d216fa05ec03f001e2f9c5998a6115ee22bc27985ff00122d7c1f98ae715de273c5418af11436) (ReplayFast.packedGroup 6 0x6ac61c80a519da0e8c627800f17ce23742768c7b0f5e2bf4547803f0cd21d74569827f000604141a881bf150601845788a5f0c1e2d7c50d8ae7041500be034871d061a077c172894707a22d7c5728aed1a36292c45785ff07e600e4304883d05d60c0432487af12ea0cac01781c480d330e4004862111ba237c4d28069011a0794525408d89e62ccc2f988af0bfe00141708041014a33b40078be707fe333446f88dd09da31ec65e8d1b07ba2c74380809d15e2183c016803881030a7c33b4069845200aa01cc5f315a6245c0828079038100b633d883d05d60c3a015c193123a19dc4dd84cf08aa10d434286e48017313c0078be70082063c46f80090c42237463d80050072003c33d88df00121ebc6278be7000a0ffc66680410396063c250862109e62ccc46e84ed18f632f430b81ab07ce0fb417e88170e8a253c54780710bba177c334803f0eba200c429884d0dae04ec13f8ad3000600ac573821706a209a40df8a4b001612a454185ff141a2bc4215860f00d212ac0308c3900ba089c0164039807219ec3d784a10c42064c48e80c1099e020201ccc39010e0174676803903ca292a01cc4cd17fa13b42f98039142e2b9c57740879872346c2668bfd17ce0ffc1708ccd09e62ccc2768cbd00d62b4c13488af0bfe0f7458e89170e0202745f88af1153a183c621862918b20fa4637862f121e18dc660863d10be021c525810500f20f4c62e8c73124e23c466a8ce50ae1021e310860b097e10bc07f89f90f39020622d872e80d719ec3d78609004e20f41ee82eb0e02140419a89790eb21d5c3c7879513ee15d44df83da80d319ec3d784a1041a0934207406194ce142c1a681c901dd003e02088df001200140078061152e0022030c0691286100438981ef00c2027c05180a1027e0d844d440618746086c15e82e103960ac4162806104c203840d5827e80d31edc10d8393007a0af40e580690f6e0e4c01e809f08fa07342398113061a07bc566406985921d6c189898d027a044c172816907722742030c0fd02960d32007c00500c22c745698c4f00820a64676862b07fe333446f88dd0012064c2768c7b197a01ac48e8d1b1872003a030c009152d010600488d1152d00fe33d8041038900e668d84f3166622bc2ff8a8315e2183c31483e90eda1fdc4c8842b163a2c9a017c4970efe0a2a016cced0639003e134809d15e2003a015c621097e10ba013c609121619da007cb5f15ca286c525831d020a1e22004c009119e075404d802709260154165824b0fea003c015886f029a02943db8a2f10a2265c09980b1016607cc1798673022e19ec016402b8cf600aa016cabd140e0592015c02711ba23440148abd001d009e46e800f0056009c33d84050c7619e4098802e804f2c742668bfd005600240138a4b135618a45af8a6115ee1014007867b157a2b4c0678a83119e224c258897b1436237c00288dd128600b45f3899114f22654676818f0a1e346c2768c7b197a06445f88a9d02ea18c431b8c391886317c639892711e2228c660890f18de313c62c402f91be156445d866710a219ec29186e70dc61a7c0178484805b19ec31d812510a20af41108393006a0e5c3b886f90d42094c48281f50f7100ae0048027000a237c007866710a219ec46e850f119e075404d802b0c16123c30c802d11c20b9c1c48405089900b6098852308c21b9c371894b0df21eb451d828105c200b42cc883f104a237c17c8421136a109c13382ec805b182c1ed8119091e1664380843d064900ae4678009004e003c46e88df0a1e00b4173802a805f13e4206402d9496233c0028009004e0494007831111ba237c28784ed197a33b40168ad3132a2c745af818f1a3630e463d84cd17fa2f9c5308af7115e2bac4e78a8309d60fcc31488cf11262b4c258897b1436264453c83d30c6218dc0c88bf1153a310c62f8c73124e23c44518cc1121e31bc6278c58805b002401388cf024a003c18888dd05d623740078009107a0b8433d8aa910a2233c0ea809b11be00b409381ad0e3a29144da841d0669009e468867b001e2af446788dd001e0024468883d06be0fc433d8aa9004e00b641e82e10cf62aa4304885111be01cc0168335155a0b64093402d891a021c03a88cf0136237c48187d305b603b40d3808c801f233c00481d501360b841f8800f0096124c05a400f8012237401c800f0c162a342db88f6801f0014004800f005e1004627840519da250c5af84cd17fa0ffc6668a6115ee233c46f88dd09da31ec65e8d1b163a027401684050cf604ac17088cf03aa026c46f883d06ae020414a808f05d500b656980cf13ea2c9c2fd8a1b0c522afc01f8d1b16be04940e583f105c204ac3a383ff199a026c63d8cbd057a018c15882c7005a246c055403f97ce264453c862f0c6e18f44af8ce519aa23c44938c7318ba22e40d78a9c805f003c004812b07e20b84467809b11ba00fc034806117fa1334004800f16be233c002812500322f9c5308af7115e00fc46e8069042e2a0c27583f30c522b4c01c818f005d00fe5308af7115e00141708009163a027427588cf001e00ac6768c391a36049400c88dd031e13341ff8ccd11be13b463d8cbd15ce313c08740398012003c5af8005031e13345fe83ff199a298457b88cf1126237c46e84ed18f632f45258aeb139e2a0c01f84051356)))) (q (q (ReplayFast.packedGroup 6 0x237c46e87150d16026c15b80051466012c3c2883d074a02b4024843d005a10f43048393007a0af402e86ad01720e4c0b18153048e27fa05cc969020e03b44d784bb0cae2732016c05d005a0dec38087bd12420c8432b875e815b237400488df119e1a2c41e83a5000a072c30480f906ca160c26a891d0e2a026c15b8a33019202b406a8297053a0a3c06289a3115a05f40a981550171035612580ed097601741c840ad91ba002446f88cf0c1202b407684bb00ba0e4204fc8dd11be00141ff8ccd19da13b465e8c4f02a21f0404f40c9919e03e406480f1052e0a7406280d5134625a4456815302f903261c988cf015a2a4407380c902f2053c07740f983ba1502078c393119e05e40a7824b0242091c16e40ef8242102206ec6950d260d9448a404b91a2012c004892881af1f0462c829101ad012e06e800911be237438a8a3301de048c54a81bf119e026c02540ef91a2233c06e82cb00121a2c36988df0f4a18244b783a311ba1c5451988cf00aa28d454880e7074e02d421e86170aba157c33486d90eca0d14411812d0b9620ec564870481bb002406e88d10cb214b206ec0ef01b9000e1f88003087a07e407088030cd21bb2077cc3914c22bdc56880cf1506233c44988df11ba002415b8a4b005625ec03e842b0546024c1f48365000a1c541ff8ccd0d161e94468860919da13b465e883d001e27bc1d484d510a6223c00f81490c920c1c29f85630d522f9c1e98b5f0c6228c45f88a9d18860624148863d00ea098c03685e719ca1a3452c8c4f18b103761f8812b11ba002446f871514661a2c4688609107a003c1d483a510a6180c1a3801f0cd210f41e2801081af18f452c8a0081a70e8c3f540b190be02c204fcbf105222a7431e8c4300ea31641318a59013d013e46781d5033a1a9c47a804f0ae5034642b8ace818301b413140bd96be28c205bcc4f0167020c62c8637010e02ca056c5d5015a102a003c0cf10ae001a059c63d124e2802058c49b00d902ae304800911be19a432d866101550236660808c815b07742a040ab91ce077c29f811d0f1a164a054c62f0f8218dc054401f91a2007c2a2836712ad02860478a00813f17b4036408d997a023443085e700da09dc1f283ff011d024e5fe86290999024663782ba811f23c431f408d91e2335a043cc5f18e9020e62e8632810322bc2ff407d915e13aa03acd1b0bd101c668d85ee80db346c2f5406b84462332034c4210719019e08888d880c7043446940618802076a02ec2eb11a9013623c88cc808300ac25e403f8106272201cc68f00cd00be138813880570414258402782ae2342004c8df001221fc46e401990a217e2005c83d0e75002646e800b00122682007c83d0c120dca005c00b02560b841f887470012003c1a1812f152a0d3c00c88d1039604940a687b701a60284353807d016a19cc0268037004e100407e806d04ea073c42a40278d4e234409283f105c21174181830912d6059200cc9810011003e00780090146188412e401391a20fc41708a930f8a08d4119835101e1003e46f88dd0012003c040800515da2a5c10b8a8312ce22bc2758b5f14360a8c68d840519da313c1ff8ccd09da31ec65e8c39122e0c72007c4f311be00243d78bfd189e00141ff8ccd001623742768c7b197a003c5f384cd004e063c5af8ae515da020452588af1a362c7461c809d09d60fcc00c871d00ba25d4676801304922b4c593860905d600fc50b8ac511ae12ec27b8a5f047100661708c391a3604945f383f107fe333446f84ed18f632f412c806b033e006401c40278f5e313c27688d115a21824013883d0cfa2944015871d12ea00fc03a849713d2198454f402b85c230e458e8d1b0c1213345f38bfd07fe333463d89b504b200b45628013033a067c336885b01b900660668cec802709a404e88af09e62d7c5728249149605aa007c005001630e431588df0012128431087af189e0ffc1708ccd11ba13b463d8cbd0cf6003c0c7812507260a645af8ae515da020400c8063126a33b45258d1b0026297c02b8b1d0e3a104c04e89750ec21a6437c869d04a61d7c33a81f705d60404569821709620a344fa819107ad003e3d782e111a21824013883d0cfa004c528871d12ea1ab42b1853f093a198424b846d02cd002e004800b13422372005c00b15da2d7c0048a97042e2ac40078be715062bc450d861b11be23740408d1b080a33b4627800507fe33342768c7b197a30e41f4862f0c6e18f44af8ce519aa23c44938c7318ba1c245188b1d164d002e627800f17ce0014020818f0012237c46e84ed18f6002c04d80a308fa2d7c5768a5f0c122b4c10b8a8315622bc450d861b0102346c015860915a6297c6278be7031e237c2798b3309da31ec30b802f014a2c746768319164e2824518899b17e216ac2578a850c5a05d43b6402f894218843d7867b15fa084c36b8070805730e41f4802b014a33b418c876d141a0562015cc3907d2237c2768c7b07a602dc043805d19d9002e627800f17ce00141ff82e1199a0104004862109e62ccc46f88dd032613b463d8cbd00160e8c05287b719da30e4017804100161edc01583c105ca0c32015c00911be185c40b8621001623744d2802b03ca346c2798b33149617cc45785ff07da001402081cb07ce002c00488df0c2e205c250862105fa177c09d88db0e8a) (q (ReplayFast.packedGroup 6 0x6004800111ba13441c088de8003000400588df11ba0014004845f080a233c17387150f4a1a2c3338851001e214400887d5118d003e4688031014a0bb437689b50f0a00442a784028017001446f88a711ba002422f88cf00021c5404d800b11a20e2405285610f4a199c02b8763080a2bcc14d80210f3d002e00288df114e000400488dd0e2a00a406e8a3d0ac21e94057805d06c5001600588cf0002001446e88df0136003c2028012801f23840fe889e800b237400488df06ca21fc2798a6115ee002c56980cf15062bc4599807d11a2063c000839d000a1c5451983ff199a233c44984ed197a02940e38bfd17ce0adc1c084cd0c1e292c26a86290056094405e8c39123a2d7c5f8813907d22b9c54e8631163a0a242528c430b7a02440c48a5919822894148808f10be2184038849b0181002e00580010712002446e868b0c120e7446f8715146621fc2c181c70ef220f41bd400b919e002446e868b0c12002c46e800911be000438a8a33005221fc1c084050c12095c15e8541001e0d9430b802d09aa1a2c3d2871511ce198402e81091036008a007c7a50e2a25d41b284d5123a1a2c04d860907ba1c0402e802d036a07144738661083211a4376859910361cf40a2400b8016237c46e800f107a182400487a5005e007c38a81490c9e1924183853f13d100be3118556805b14fc304846707b620642d8894c804719240a2400191ba002446f80010f51001e31787c1000718dc4938036800300044678003013625544dc802d11a2008c0028cbd11be237427688cf0012000c000809b137225540ee88c3005a234461c8b5f14c22bdc4498a4b000e2a0c5788a1b1356039416580df008602ec569899502a2187c1f482bd17ce1c243188c4f0f820a445f8818f06ca012448e89df19da00dc52c8c59188616ac4cd8b1d030500b630480f8800300b446780090d16237c46e87150f4a026c15b800301ca0784017807f0822037c02b8297053a0a3c05d837700a228cc4da83f9037621fc209804f066a0e04000853b11cd00be004868b11be2374017863b002100be00283ff199a237400488df06ca298457b88cf11260adc525800715062bc45998003005a30e40c7807d0136277c67684ed197a0e0426684d5123a2b9c4548a0d08562cf4151809307d200bc46f88dd00120adc001868b119e1c540168c3914c22bdc4498a4b000e2a0c578807d031e0d941c084d515ce22a4506842b0546024c1f4891d146621fc04d84ed0da6003c1d4883d1006214c627862f007e237400488df07021e143d280e50e2a0af44b4803500f628dc05d815f0c3a0ddc031825f0b020c3445b84190cae02aa01fcbe707a6027a017cad30b46169409c8631007e063c467889314c2292c00388a9141a2cf44ef8ad30b4616945fe80e511be23742768009000a32f415e80bb163a010c5af84a701be096c5f987bb053a313c017403f97ce2fc454e8c43189e035a01bccbd199a0ffc050402f988a16b42de87c101222964148808c805b237400488df00060d9446886090d161e940f08715001e0ea41c0883d10a6135400f84190cc21b5c448805d06f1000e00488dd11be000c1b488e10fae1c541b588e70701000e001802c8047237c45388dd00121a0c33c8839105e008c3d087a70ef61f340fd864d01b2222c12f88ed074e07ac44a87ef0fe6207a011c0090d06237446f83650ab219e44178839114e1c544f784d511ce254403485531006213c01781dd004603e2017c00911ba1e1446782cb0136015446f80d904960e9c07682790bae087c32f87cc805b237c00488dd0d1618ec00840238b361742008c559060d000e02588cf0012237c46e8715146600bc0ea812b07e2000c1d1812f02462a541a48097027e0612001c0050012237c01788dd0e2a28cc34588cf01360adc025802d07e204ac3a388cf000600dc51d80e70022008c0d38297053a0b1c167828f0f6629bc4c9400383961e9400183f102561d1c46781d50e2a10f40fc80e110060e8433484190dc60c1402b81e3037e017c193806507c221d406d840b0e560a5c0d38258805f298457b802d15a6033c5418af100fa00bc5f3860f119e224c46f88dd00120adc525802b0856186c002804b0e2a28cc04d805b00c21ddc5f88a8503862d7c1b2838109aa247427983ff199a063c67684ed197a313c01f8c390c5e1c243e082910c7a01d4131806d0bce33943468a5918b2310c1088b1d0305018646783a300c20b2c02a81cb01b2092c1d380e701d203ac05f861707ce16fc13c850b071e177c1398a8680b7237c46e84ed005e13345308af7005a2b4c0678a8315e201f45f3860f119e224c00482b7149600ac215861b17fa264453c8b33167a13cc025818f06ca0e0426a8ae70b4616945f88c05153a28ac318891d000a33346768b5f07fe063c65e88c1114231140c482910c7a01d4131806d0bce33943468a59189e3162017c0050096237400488df0e2a28cc467802f04de02d401e83af076224ba017ca6115ee00b456980cf15062bc40028b1d164e10ac5998b3d09e6233c44988df11ba002415b8a4b09c616945fe8a550c56187c1b283ff199a33b42768cbd0702133426a8a79123a2d7c4cd8c39032a00bc621863103120a4431e807504c601b42f38ce50d1a29646278c58809313540fd403d8726016a016c8cf0012) (ReplayFast.packedGroup 6 0x24e41ad81dd02f20194029808900a206e2002c8cd11b200642638c7b11ba237c0438035000a08b41188047197a13b452485f311aa13cc4698ae7001601e41f78be717e22a145af8b3301020fcc30d81c30cfe1e5c021818f163a28244cd80330c6218dc2d580a519da2ba4467805514c208ac02284390116006c2ac806115ba24540ef855315a600ec28f81dd09ca0b5c2e8401b87fe31ec6668c4f0151001646688d90032131c63d88df11aa2bd465e88dd09da2d7c5f38b33149217cc279808107e600d404388d315ce002c03c861b18720fa40518c4f0c5e18dc48c8283050a04fc1e083cf014a33b457488cf00aa063c530822b008a10e41ff83a301a6006c2ac8061122a139456989171182001200dc035149217cc46a808700f2237c4668ccd00920fbc04a801b095a005c1a4401991aa233457488cf11a6015446c860b006a0d6c0ee8019007601641c24019919a235446e88d90872237c043860b06b60adc52485f309e6234c573800b00f21c3c48b8be717e22a145af8b3301020fcc30d81c3003a188c30e81dd15d2233c022891711a60294676805504561864305848f0746023421083390cce038c00c867b10a220bc37787a30b4d02361ff8c7b199a313c024404791aa10e4466860b091e1e5c32a80c7111a011a043c8dd11be238438c88d511b2233430589e30be214d2041c1d512b60ba2021c8d5119a2ba45308a4900ce12b40218ad314ee1374277407f94c2010e52488cd095212b40218ad280fb2894320807d00eb01d42f380c080fb0ffc672405b8676293a025c8e1119a237443e848f087207f438c82190ade08542f887550e8100d646c804b11aa00d446688df11c217c410c887d11b9012e46a88d9119a182c2c1402591c217c4470889f14fe1552010c8cd11a2110c305879708720094010404997ce237461c8af509da1c2465e80a8807f19ec466860b11ba00fc2478797141621f437b806b11ca0b8420987d9009500d646a803511b2237c46e8045919a10e4115891c807f23743cb89ba806b237401a88cd11b201144a1804911be13b446988cd11b20114202803511aa00fc038896318f62ff42668b5f17ce29242f98ae700162a0c03e83f30c5233b457889eb00c2286c4c88a79187201fa024c2e107361c044fc403591ba237c46688d515ea30e4276848f006a2364022840511a601c401f896318f629242f98ae700162a0c33d8ced16be250c30582e112ce0e6c50d870107a6012431d809900d60692024ccbd17fa13345af8be7149217cc4698ae700162a0c03e83f30c520fa43188637006e249c62787c0806b237401f84cd17fa01145af8be7149217cc4698ae700162a0c03e83f30c5223545788a1b132229e4466871314c2236420280710cf633b446f84ed00b600d41158c7b197a00840c7807b189e18bc31b8037124e1f0445c800d1462283402484ad15a62b7c248407f997a0f4c3188637006e249c62787c080f719ec31d8adc80e3182c2628523003a09b2036c7cb104100d646684390069019646e83050f2e123c39181c5050e26d44cf40638cce237421c88cd0f2e123c30588510a9e156437383b305b2026445d80250e961a5c3a8858080c3153c56e405b898e0e02022c03f11b2237c02d88d3119a235446e843900c219ec469804480c32374247860b0456008404480770f8a0b9448182350e020bba022c8cd11ba08ac46a84390f2e123c57a82e70c1600841c487c505ca08d418683d50e02029c07f89af066a01141aa881513f62394373405f989e02a202dc67b11be235446c805f0c76016a02fca490be6234c573800b150601f46278ced11be236401f84cd17fa23545f388cd199a0ffc46e8c3915ea13b415b8cbd18f62d7c1f9862907d202a41e98a1b163a27d202dc8cd11ba10e456e403f91ba235446c8439119a182c3cb805b119a235401f88fb02f6233a02dc8d108860094010c8d1088613fc41e80210379015e428895080a3156421c88cd0c161e5c2478939010a03d424e404b8ade1d3c438403f919a237446a803f11b210e446f822b123900fe01f88cd11ba2364263838111bd00fe46e803f05ce101411788d90e3e234a01fc8d5119a23643058583119a237446f88d904562354051803f11aa23344168be716be29242f988d315ce002c54184891436186c38988cf00aa0b2c46e88df11b208ac21c860b0c3233b40258797091e0e8c0278ad300a2229c2ac895100d21504127884b109e141412f8279159216744b08a6c80a3234c0c785f315ce002c5418489143613b463d8cbd17ce12a45068a3117e22a140e18c4f0c5e18dc01b89270f8230e4384404f919a234c1d18713119e015446c86190f2e110c41e858b049e188c45585050902105a01fc8d1107a046c01f404b91aa233457a88de807b233446c87131062233c4698055007901260828b1d164d010e0b88490807f234427f883d125500f641a860b0b06150426284c3057e114c4a3839f1156248a01ac67b04560afa018c5bd0d5500b651f80868057313c041402981ee00f2011c43305960422010c68106f9007e30885828027027403e400597e616ac38480048023233430888dd11fe0874085400f8cae15e2001c3ff197a33340598c5109da18c40c4800280170344082400980e2244413b8cc1016100163e08c43124e31644888cbd0119))) (q (ReplayFast.packedGroup 6 0x17400840159492233448d801503210046466861311ba123c3cb84ff004e207400880290389003e00688cd11ba00144ea82e115ce13b401288d5000629241c988d916be2ba402e8a61005a12b419684e500120c140078428805b29242f98b1d013a234c573800b13ea286c2fd800d00060a64676818f18f6233446e89d507fe32f459388d509e630e4666841f0316187c1f4802b189e02a2015c8d3031e04e40bb817b06ba2fca002c8cd11ba001415b88d8800b29242f98b1d013a234c573800b13ea004c46a84f3164e23440c78ad30952107c39082a311ba13b40128c39001a333400188cd18f60a6467688d916be2ba40c58a610c3e0fa40028cbd07fe0b8400d87010012129c5f98177189e02a200dc3ff197a30e452485f3163a027400589f511aa13cc59388d1031e2b4c254841f0e42004c151818b0c3e0fa4466860b001a000c14c8ced18f623742478ccd13f216642ef813b09ca129c5f98177189e02a2002c8dd04562354305848f0186006c344888d100a194c45d844b000a06f2014c0cb13b5009646f88dd11b2008646688d5113e21f4505848f0c1627e411588c90b3224742f880390c0a0c142d98a5c8033123c30586891395003600688d4802f29dc00b80f709ba040a006c8e1119a236430588df11ba1c644f185f10b05002600b8028800b10c40e2400391b2006446688d50006237c46980710a9e2b7446e4003800a13345fe803500122d7c5f38a490be6008458e801307e618a446688d5080a258c63d8ced079a234c573800b00f226441ff8a79000600142668bfd11b200d40048b5f17ce29242f98021163a004c1f986290032234c573800b00f2264453c88cd11be101446a807112c631ec1fd867b19da0f346668047106a30ec03683d300b600ac5698917001a310c0168927078e01f401888a1004a29dc53a8531005e00ca001c03b17e200340ba803d000630e4621403d997a333461d8c43016d00ee58e88d3149217cc573800b164e233446c801907f6063c33d8b5f122e0644212804309c213ba017c7ad005d008646c88d511be012a004c8d311b2235400480190a9e001433d88df119a182c46e80630ab2007445d835a801300142668bfd006a00240108b5f17ce29242f98b1d00260fcc314801911be236446a88cd11a600ec00c88cd11aa23641f188dc807700f4676896318f6237457a848f007613ba01ec19d033e0bc406683fa804b234c0c78ae7163a2d7c46a8a49119a129c5308ae88043237c46c804b11a9006601288df119a235446c860b11ba1e5c24784390032235446c88dd004200f447082e7006a002437d840511a605041c489e106fd006633d85590c76015c16c806b11760eb43914015802a006201ec8bf004900ee2f98ad3122e041403c83f4804b00ec6768005099a2ff40128b5f17ce29242f98b1d00260fcc31488d315ce002c04e89f51596264453c88cd11b2237c66688d511ba30e457a84ed056e0f4c65e8c7b0c620ffc31b863d007a01d4672868d124e313c3e0403d8012237c46c8005007e235201dc03511b223540048025033a067c01d88d3080a0d0201dc02111b9009646a88df11b2012a004c8df119a235457a8cbd11b2237421c84ed187213cc52485f3166602040028be7008a0adc63d803b00c20ffc4698ae7199a002c541848900f2183c30d83d307d218c431b863d0082237c46688d5004a236446e84390076018417088d30bb2022403b86190042001424787970c160e240048465003a21cc4f4811f0cae00f416c87050b410106676807519ca1a344938c4f0f8100ee33d88df119a235457a88d911ba08ac21c802500760124453885115ba156421082e10aa601a441287fb023220fc020404991be233446a8af507fe333401d8ced11ba236400282b718f60114010867b197a13b43cb8c3909e629242f98b3301022f9c4698ae7031e002c541848900f2183c30d83d307d218c431b863d00ea339434689270312310c0068917012a20f4150807e8077235446c88dd0042237c4668af5045610e401282e7071200ec453885115ba1564210855300d21fec08c80408077233446a800511b2237c46e88d30c3219ec24787970c16002430e8623003a00f42d3825f0f46079c01d404186aa0c8c07d83248013237c46688d515ea0ffc66688d911ba00841c4802505ce001420282b718f6011433d8cbd09da1e5c61c84f3149217cc5998081006a2f9c4698ae7031e14540058b1d15aa2a0c2448079001a04e4307861b16be26dc62183e9008606243188a09124e0a444cd868d011e228467285bd001100f633d86f5109a1b9a01dc96106f100ce30585d910da284c29e82011106120c1de8186804b237c46c88cd004a233446c88d50c16160a00dc88d13f100662728040800b237446a800500422362002c8dd11b2237c01a80870032067c0ce88cd000a101446a84390c16234c041801b0ab2015c03786f08037234c20d81b88033233446e88d911aa10e446f8087000a101403d88cd11b200d446e88d50c16237c04380050e26101401e8583098e31ec0518cbd19da233c165882d17ce29242f988d315ce002c03c861b079a13b4027891717e22a140e18c390e1218c431b8037124e313c3e04005810e0b8401a8005033a067c46688d911be235430588dd091e1e5c469817b074604ac4678085097e) (q (ReplayFast.packedGroup 4 0x274279848f1872000c46f8c4f09da10144a183fd08022a5c67688d916be06dc00f8a61004201744b78c7b15ce03e400589f5164e17ec50d8013149217cc04e8ae7001627d450d85fb164e2374276800d05c230e400188cd0726063c00384ad14ee0cb4004801709be0042003ccbd083e246c30f802b07d2001a009cad10952005430f83e90c5e18dc01b89270f8204e410d82cb12aa28d455580f3047e090c4d74011860a1c04559400f963a29245698105164e17cc04e89f511a2003400288d509e630e446e88cd11be313c276840519da23645af88b300420adc50d8ae7157e31ec033891b0056187c3e083e9124e18bc1e38019006d001646f8025119a237446a848f09da234c0028715001e23645af8ae914c200443808733009a0b6427f800d119a23744ea82e115ce000c524802d001212b2008c8d90e361c5c46a8613091e18942c6843705b2112c45d8a27003a083a007c8dd000a1c5463d800d163a234c52485f315ce002c593809d13ea13b4012801311aa13cc61c8ccd00062344569818f053212a420f8ced0e420a8c5af891b0056187c1f4800f111a32f41ff805e801f23544668ae914c22374002871711b2182c5af871515ce234c2768025091e006c06188bb0b05001646e88cd000a0adc46c400591ba001446a800f11b2) (ReplayFast.packedGroup 3 0x11aa234c001800111b1000e46e800b11b2234c46f80050cce2334004801300060a6446888dd001a003c26284c30022229c48a807300ba1c5c003401391ba237c0048005080a238444d81fc801b0024173800d0006003c11282a9028e07fa008c8cd001e233c25f88d8801f2364466860b0b05003616a88cc8017238446f80050fa2075a004c8d511b2237421c800911b2001446684c300ad002646c88cd0c16160a003c8510866008c4bb844a800b235400288cf15722332002c8d3001a233446e800f13aa0b8465e88d50c26001452485f3163a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008000000a0000084440000000000000000a0085000000410000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008000000a0000084440000000000000000a0085000000410000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008000000a0000084440000000000000000a0085000000410000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 58, 84, 86, 91, 101, 103, 170, 174, 178, 183, 205, 207, 235, 250] 0x40008000000a0000084440000000000000000a0085000000410000000000000 hsat ?_ (by rfl)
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
    exact (j5.mp hpred)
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
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j8.mp hpred)
