import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1822f45d89d)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12781e))) (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1b235c64859)) (.fork (leaf 0xf21a433849) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ea3545a895)) (.fork (leaf 0x1c22844e891) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1a23346588d)) (.fork (leaf 0xe619c32863) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ee3a473867)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x104147) (leaf 0xc758723e)) (leaf 0x1de2bc5582f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1a632c61883)) (.fork (leaf 0x1b21642b849) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0x10a131) (leaf 0x2023f470881)) (.fork (leaf 0x19a2744680d) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfa1b43582d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xb6d66234)) (leaf 0x1762b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e636c69893)) (.fork (leaf 0x1ca1a432825) (leaf 0x106605262))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1622bc1882f)) (.fork (leaf 0x17e2844f88f) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xee1cc33857) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xd55a3344)) (leaf 0x1e62ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(inc h 6 5 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(bitC h 23 0 4 (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 1 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 10 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1822fc5d8af)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15226444809) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf61bc3584b) (leaf 0x13683c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ee3cc6b8d3)) (leaf 0x15a2a452825)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1c61cc35863) (leaf 0x130830))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1422741081d)) (.fork (leaf 0x1422644a889) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239c728c9)) (.fork (leaf 0xf21d432855) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0xced96242)) (leaf 0x1622bc54831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ae31c61847)) (.fork (leaf 0xc217c2b81f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x7506a)) (.fork (leaf 0x16228448889) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021c428831) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xca15424845) (leaf 0xbfd782ee)) (leaf 0x1da2f45682d)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1be3646b857)) (.fork (leaf 0x1ce1a433827) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1b235c2c857)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ea3cc59873)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe615429843) (leaf 0xdc5b124a)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(inc h 8 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 4 4 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xb215c23817) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x14622c41803) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b23544c859)) (.fork (leaf 0x1d21a432829) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1c62cc51883) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe619431823) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xea1541a815)) (.fork (leaf 0x10f195) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xf21d439855) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd212422809) (leaf 0xcad8e240)) (leaf 0x2f8580af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1aa334648c5)) (.fork (leaf 0xfa1742a81d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x4e01c)) (.fork (leaf 0x11318f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x116a2b)) (.fork (leaf 0xfe1bc3582f) (leaf 0x139842))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xbbd702de)) (leaf 0x17a2b45582d)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xea1942a845)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xd8daa248)) (leaf 0x16a2cc52895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 7 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(filled h 13 (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 3 3 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 11 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xb215c2a849) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x110a1f)) (.fork (leaf 0x19a2444688b) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba36c6685d)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xb2d5e2ba)) (leaf 0x1d22a452889)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e635469893)) (.fork (leaf 0xea1b434865) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xee19c1b827)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f23a473869)) (.fork (leaf 0x1ea1d432835) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xd259d338)) (leaf 0x1622b454831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b234464889)) (.fork (leaf 0x1be17c2781f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x11620c05803)) (.fork (leaf 0x1a625c49883) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ea3a472865)) (.fork (leaf 0x1e61ec3b873) (leaf 0x126e46274))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xc357f2fc)) (leaf 0x17e2c4578a7)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2023f44087d)) (.fork (leaf 0x1c22844f891) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1021f43d875) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xdf5b724c)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 0 6 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 5 4 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 13 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xbe1642b853) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x2022043c871) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf21a432849) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1622bc568ab)) (.fork (leaf 0x16629451883) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xd619431843) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0xde13c1780f)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ce38c53867)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12c651278))) (.fork (.fork (leaf 0xb212423809) (leaf 0x120810)) (leaf 0x3b85f0b015e2984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1aa324628c3)) (.fork (leaf 0xc21642a849) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x5)) (.fork (leaf 0x15e27c4788b) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1be36c4f85f)) (.fork (leaf 0xe21bc3582f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xb8d6a236)) (leaf 0x1762bc5582b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ea35462895)) (.fork (leaf 0x1ca1b432825) (leaf 0x107607262))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1be2844f81f) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de39c5786f)) (.fork (leaf 0xfe1dc33857) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x124818)) (leaf 0x1e62ec598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 2 4 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023e47b8f5)) (.fork (leaf 0x15623445883) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x11762744c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xb0d5a2b2)) (leaf 0x1ce2bc53827)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ca1d432863) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x15a29416825)) (.fork (leaf 0x1ba2844e895) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e23a4738a9)) (.fork (leaf 0xfa1d432835) (leaf 0x133e604be))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xd0d9a244)) (leaf 0x1622bc48831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d232463889)) (.fork (leaf 0x1be17c2b84f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x2402803004003004)) (.fork (leaf 0x12e25449883) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1da39471865)) (.fork (leaf 0x1e61ec3a873) (leaf 0x125e44274))) (.fork (.fork (leaf 0x109145) (leaf 0x11e80c)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ae34c4b857)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x10d613266))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xde1ac33863)) (.fork (leaf 0x1c22844f89d) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e638c69873)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xdd5b324a)) (leaf 0x17a2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 0 2 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 9 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(pinD h 5 0 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17a2d45689d)) (.fork (leaf 0xae14c23817) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3545a875)) (.fork (leaf 0x18628c41803) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf61b43584b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1c234466851)) (.fork (leaf 0xe619c31843) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xee15c1b817)) (.fork (leaf 0x110197) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xea1cc32855) (leaf 0x13065927a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x121892)) (leaf 0x1e22c4578ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1aa33462845)) (.fork (leaf 0x10615d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x5d03a)) (.fork (leaf 0x14224447889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0x2023846f8a1)) (.fork (leaf 0x108a0f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xbdd742e6)) (leaf 0x1da2f4588ad)))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xde1ac2784b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1ee3d479873)) (.fork (leaf 0x1021e434839) (leaf 0x13be70280))) (.fork (.fork (leaf 0xae15429843) (leaf 0x12589a)) (leaf 0x17a2d44a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 3 7 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x118a2f)) (.fork (leaf 0xc21642b849) (leaf 0x12a824))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023fc778df)) (.fork (leaf 0x15a2744888d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba3546685d)) (.fork (leaf 0xe21b43582d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb4d62234)) (leaf 0x1762bc568ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b635c69853)) (.fork (leaf 0xea1a432845) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e23b4668ad)) (.fork (leaf 0xf21dc33857) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xd45a1246)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1b6334658c3)) (.fork (leaf 0x1021842e851) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x12222408809)) (.fork (leaf 0x16a2644a893) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf61cc29833) (leaf 0x128649276))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x11f80e)) (leaf 0x1de2c45788f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xd219c32849) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1da3345688d)) (.fork (leaf 0x1822844e899) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1021fc3d86f) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xe05b924c)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 13 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x2022043e879) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c23646a899)) (.fork (leaf 0xe21a432849) (leaf 0x11161b434))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1da394568a5)) (.fork (leaf 0x14e29451883) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x19a32c6288d)) (.fork (leaf 0xce19431823) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16a2744c895) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee39c71867)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xc7d8830e)) (leaf 0x17e2bc4782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1b21e42c857) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023e470881)) (.fork (leaf 0x15e2444788b) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1be36c6b89f)) (.fork (leaf 0xe21bc35867) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xb7d68236)) (leaf 0x1762bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3646a895)) (.fork (leaf 0x1ca1d436865) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1be2fc5089f) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e23bc738af)) (.fork (leaf 0xee1cc2b837) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xc214427849) (leaf 0xd5da4346)) (leaf 0x1e62d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 6 6 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1822fc5789f)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1922a444809) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c23746d89d)) (.fork (leaf 0xf61ac3184b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ea3cc728e3)) (leaf 0x1ce2bc548a7)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ae35469893)) (.fork (leaf 0xd219431825) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x7a0d416825)) (.fork (leaf 0x1b22844c889) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d239c72869)) (.fork (leaf 0xf21d42a835) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x122814)) (leaf 0x1822c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a232463889)) (.fork (leaf 0xfe17c2b84f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x2102202402803004)) (.fork (leaf 0x1a22c448889) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e639c718c3)) (.fork (leaf 0xf61dc3a873) (leaf 0x125643274))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xc0d7a2f2)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ee3646b857)) (.fork (leaf 0x1ce19c23827) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0xd219c32863)) (.fork (leaf 0x14227c4e891) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ee3cc69873)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xdcdb224a)) (leaf 0x17e2f45d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(prev h 4 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822f45a8ad)) (.fork (leaf 0xbe15c29817) (leaf 0x128820))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14624c41803) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xde1b43582b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x17a1041e82d) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1a233464851)) (.fork (leaf 0xd619c31843) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfa1d439855) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xd214424809) (leaf 0xcbd9031e)) (leaf 0x1822c4578ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ca354648c5)) (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0xf15db256))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x5602c)) (.fork (leaf 0x11718f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x2023846f8d9)) (.fork (leaf 0x1de1bc3584f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x9611421803) (leaf 0xbcd722e2)) (leaf 0x17a2c4568a5)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x390360680ca18822024) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xde19c27847)) (.fork (leaf 0x1be27c4781f) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x2023c4688b1)) (.fork (leaf 0x1021e43a859) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xd9dac248)) (leaf 0x1ea2e45a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 94] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(filled h 21 (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 3 5 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(inc h 11 7 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xb215c2a819) (leaf 0xeadce252))) (.fork (.fork (leaf 0x820c416811) (leaf 0x2023fc7b8df)) (.fork (leaf 0x19a2744688b) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13783e))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x11a804)) (leaf 0x3a05c0b015229852028)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xda1a432825) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1d239c54869)) (.fork (leaf 0xf21dc39857) (leaf 0x13666527e))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x123816)) (leaf 0x1822c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1d236464889)) (.fork (leaf 0x1021842f821) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x14620c11803)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ea39462865)) (.fork (leaf 0xf61cc31853) (leaf 0x13b846))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xc4581300)) (leaf 0x1de2fc588af)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21a433865) (leaf 0x134838))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1822844f821) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1021f43d83d) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xdfdb824c)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 5 6 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 13 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1ae1642b853) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x2022043c841) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f23646a899)) (.fork (leaf 0x1d21e434865) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x17e2ec578ab)) (.fork (leaf 0x15629c51883) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1c61ac32863) (leaf 0x12f82e))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xba1540e815)) (.fork (leaf 0x1aa2744a815) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee39c53867)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12d653278))) (.fork (.fork (leaf 0xa212422809) (leaf 0xc9d8c240)) (leaf 0x3b8580af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ca334628c3)) (.fork (leaf 0x1b21642a849) (leaf 0x12b826))) (.fork (.fork (leaf 0x760d419823) (leaf 0x7)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1101df)) (.fork (leaf 0xde1ac3382f) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xb9d6c236)) (leaf 0x17a2c4568ab)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ca19422825) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xf61cc1d833)) (.fork (leaf 0x1be2fc4f897) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x114a27)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xd7da8248)) (leaf 0x3643c85b0b416628849032))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 43 [44, 41, 107] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 7 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 2 6 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 11 3 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x2023e47a8d9)) (.fork (leaf 0x19623c45883) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xb1d5c2b6)) (leaf 0x1622a453889)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b635469853)) (.fork (leaf 0x1ca19431845) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x7e0dc17827)) (.fork (leaf 0x17a2744a81d) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23a4738c9)) (.fork (leaf 0xea1942a835) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xd1d9c244)) (leaf 0x1822c4568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b232462889)) (.fork (leaf 0x1be17c2b81f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1a625449883) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ca38c62865)) (.fork (leaf 0x1e61d439853) (leaf 0x126645274))) (.fork (.fork (leaf 0xae12423843) (leaf 0xc2d7e23c)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1be35c63857)) (.fork (leaf 0x398370680ce18823026) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x2023c440871)) (.fork (leaf 0x14227c4c821) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e634c59873)) (.fork (leaf 0x10817b) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x12689c)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 0 4 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 5 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fa2f45689d)) (.fork (leaf 0xbe15c23817) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15224444809) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf61bc35863) (leaf 0x11562326a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x16a2b4548a5) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e234466851)) (.fork (leaf 0xe61ac31843) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1422644b889) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ea1d439865) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xcdd94242)) (leaf 0x1822c4578a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1ce35c648c7)) (.fork (leaf 0x10c15d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x6a054)) (.fork (leaf 0x14224446889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021c434851) (leaf 0x12363f272))) (.fork (.fork (leaf 0xca12422843) (leaf 0x11d88a)) (leaf 0x17a2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ce1bc34867) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xea1cc2a853)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x141852))) (.fork (.fork (leaf 0xae15429813) (leaf 0xdbdb024a)) (leaf 0x1ea2d44a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 12 4 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1b21842c857) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x19a2b44888d) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ba3344e85d)) (.fork (leaf 0xda1ac3282d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xb5d64234)) (leaf 0x15e2b45582b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e635c69893)) (.fork (leaf 0xd219422825) (leaf 0x105e04262))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xfe1dc39857) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xd4da2342)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1a2334658c5)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x15222414809)) (.fork (leaf 0x16a2744a893) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1e61ec39833) (leaf 0x12964b276))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xc658523e)) (leaf 0x15e2ac5388f)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d21a433865) (leaf 0x110619430))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x17a2d44e895)) (.fork (leaf 0x1422744c821) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1021fc3d83f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe0dba24c)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 10 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 6 3 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12789e))) (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x2022043f879) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b235c4c859)) (.fork (leaf 0x1d21a433849) (leaf 0x11161b268))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1be35c4f897)) (.fork (leaf 0x14227448821) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da334658c5)) (.fork (leaf 0xce19431843) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x13a2340e80d)) (.fork (leaf 0x1aa25449815) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1de39c71867)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13c848))) (.fork (.fork (leaf 0x107147) (leaf 0xc758730c)) (leaf 0x1de2fc5788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1c634c61883)) (.fork (leaf 0xf21642b819) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x2023f460881)) (.fork (leaf 0x19a2b44680d) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfa1b43282d) (leaf 0x138840))) (.fork (.fork (leaf 0x10ca17) (leaf 0x11b806)) (leaf 0x1762b45582b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e636c69853)) (.fork (leaf 0xea1b432845) (leaf 0x106605408))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x720dc1a833)) (.fork (leaf 0x1be2844f88f) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1da3345686d)) (.fork (leaf 0xee1cc33837) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xd5da4246)) (leaf 0x1762d459833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(prev h 6 5 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822fc5d89f)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x19226444809) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf61bc3582b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1d239c728e3)) (leaf 0x1ca2d4568a5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xd219431845) (leaf 0x1308b0))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x14227c1081f)) (.fork (leaf 0x1b22644a889) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d239c728a9)) (.fork (leaf 0xf21d432835) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x10314b) (leaf 0xcf597242)) (leaf 0x1822c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x19231c62889)) (.fork (leaf 0xc217c2781f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x79072)) (.fork (leaf 0x1a228448889) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e6394718a3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x124e42274))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xc05792f0)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1b235c63857)) (.fork (leaf 0x1ce19c31827) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x20238440861)) (.fork (leaf 0x14227c4e899) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ee3cc698b3)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13de74282))) (.fork (.fork (leaf 0xe615429813) (leaf 0xdc5b1360)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(inc h 8 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 4 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17a2ec4e83d)) (.fork (leaf 0x1ae1642b847) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x18622c41803) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be36c698cb)) (.fork (leaf 0xf61bc3686b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ba354668c5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e2344668c9)) (.fork (leaf 0xe61ac33863) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x7e0dc0f817)) (.fork (leaf 0x13e2644b893) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xf21d439835) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xb214424809) (leaf 0xcb58f240)) (leaf 0x1622bc568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ba1742a81d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x4f01e)) (.fork (leaf 0x11518f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1181df)) (.fork (leaf 0xde1ac2782f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xbc5712e0)) (leaf 0x15a2ac4682d)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c0700d80a) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x10960b414))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xbe15c27847)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023c4768b1)) (.fork (leaf 0x106a0b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd95ab248)) (leaf 0x1ea2d459835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(filled h 14 (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 3 4 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 5, 29, 45, 77] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 11 6 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xf21642b855) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15a2744688b) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fa3746d89d)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xb355f2bc)) (leaf 0x1d22c454889)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b635c698c3)) (.fork (leaf 0xda1a432845) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x620bc1682b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1d239c64869)) (.fork (leaf 0x1ea1d42a835) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xd2d9e33a)) (leaf 0x1822c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d234464889)) (.fork (leaf 0x10aa13) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x12620c09803)) (.fork (leaf 0x1a62cc49883) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1da39452865)) (.fork (leaf 0x1e61dc39853) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xc3d802fe)) (leaf 0x1622bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1be35c4b857)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023fc4087f)) (.fork (leaf 0x14227c48821) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1021f43d85d) (leaf 0x142854))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xdf5b736c)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 0 7 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 5 5 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 13 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17a2ec5689d)) (.fork (leaf 0xb215c29847) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x2022043c861) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b235464859)) (.fork (leaf 0xf21a432829) (leaf 0x13583a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1c629451883) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xd619431823) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x7a0d40e815)) (.fork (leaf 0x1aa2d44e895) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee39c63867)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd212423809) (leaf 0x120890)) (leaf 0x3b85f0b015e2a84702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1aa334628c3)) (.fork (leaf 0xf21642a849) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x85)) (.fork (leaf 0x15e27c4780f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xde1ac3384f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xb956b236)) (leaf 0x15e2ac4582b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ea3544a855)) (.fork (leaf 0x1ca1d432825) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0xfe1dc33837) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xc214427811) (leaf 0x124898)) (leaf 0x1e62ec59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(inc h 2 5 (by decide))⟩,(up h 85 [87, 69, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x17e2ec5783f)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x129822))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x2023e47a8e9)) (.fork (leaf 0x15623c45883) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xb155b2b4)) (leaf 0x15229c52889)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1b635469893)) (.fork (leaf 0xca18c22825) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xea1941a825)) (.fork (leaf 0x17a2844e88d) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e23a473869)) (.fork (leaf 0xfa1d42a835) (leaf 0x13466127c))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xd159b244)) (leaf 0x1e22c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1a232462889)) (.fork (leaf 0xfe17c2b81f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x640a813024043084)) (.fork (leaf 0x16625449883) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ea39471865)) (.fork (leaf 0x1e61d439863) (leaf 0x125e44486))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x11e88c)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1be35c63897)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xf61cc35863)) (.fork (leaf 0x14227c4e821) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e638c59873)) (.fork (leaf 0x104a07) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xba15429845) (leaf 0x12681c)) (leaf 0x17a2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 0 3 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 9 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ae15c29847) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13224444809) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf61b43582b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1e234466891)) (.fork (leaf 0xe619c31823) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x4207c0e81b)) (.fork (leaf 0x13225c4a889) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xea1cc32835) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xcd593242)) (leaf 0x1622bc56831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1ce324638c3)) (.fork (leaf 0x10815d) (leaf 0x12c828))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x6704e)) (.fork (leaf 0x1a224447889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e639c728e3)) (.fork (leaf 0x1021c436851) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x11d80a)) (leaf 0x17a2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xb215c2a853)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1021e42c839) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xdb5af24a)) (leaf 0x1ea2f45a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 8 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 12 3 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x2023045f8a1)) (.fork (leaf 0xc21642b819) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023fc778bf)) (.fork (leaf 0x19a2744888d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1fa3746689d)) (.fork (leaf 0xfa1b435865) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb5563234)) (leaf 0x15e2b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ca1d434865) (leaf 0x105603262))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xde1ac1782b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xf21dc2b837) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xd4da2246)) (leaf 0x1e22c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1b63346588b)) (.fork (leaf 0x1021842c851) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1322240c809)) (.fork (leaf 0x1aa2644a893) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1d239c718a7)) (.fork (leaf 0x1e61ec39853) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x11f88e)) (leaf 0x17e2bc558a7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1f23646b8d5)) (.fork (leaf 0xd219c32829) (leaf 0x110619268))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1c22844e899) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1021fc3d85f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe05b9370)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 13 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x2022043e841) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1c23646a859)) (.fork (leaf 0x1d21c434865) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1de39c578a7)) (.fork (leaf 0x15629451883) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe61ac32863) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1aa2744c895) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ce38c63867)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12be50278))) (.fork (.fork (leaf 0xa212423809) (leaf 0xc8589310)) (leaf 0x3b85f0af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x19a324628c3)) (.fork (leaf 0x1b21642b819) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x20238460881)) (.fork (leaf 0x15e27c4888f) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xe21bc3584f) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xb8569236)) (leaf 0x1762bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ea3746a855)) (.fork (leaf 0xda19422825) (leaf 0x106e0640a))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0xea1cc1a833)) (.fork (leaf 0x17e2844f81f) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ee1dc39837) (leaf 0x140850))) (.fork (.fork (leaf 0xe214427849) (leaf 0xd65a5348)) (leaf 0x1e62d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 6 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x17e2ec5789f)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x11e23445883) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf61ac2582b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ee3cc738e3)) (leaf 0x1ce2bc538a3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b6354698c3)) (.fork (leaf 0xda19431845) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xda19416825)) (.fork (leaf 0x17a2844e895) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e23a4738c9)) (.fork (leaf 0xfa1d432855) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x122894)) (leaf 0x1e22c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b232463889)) (.fork (leaf 0xbe15c2781f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x610a212422843084)) (.fork (leaf 0x340580a012223846010) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e639c718a3)) (.fork (leaf 0xf61d439853) (leaf 0x125643484))) (.fork (.fork (leaf 0x105145) (leaf 0xc157b2f4)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1b235c4b857)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xda1ac32863)) (.fork (leaf 0x1822844f89d) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ee3cc59873)) (.fork (leaf 0xf61cc3583b) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xdcdb2362)) (leaf 0x17a2ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(prev h 4 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1822f45689d)) (.fork (leaf 0x1ae17c2b853) (leaf 0x1288a0))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x18624c41803) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf61b435863) (leaf 0x114621440))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1c234466891)) (.fork (leaf 0xd619c31823) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x13e25c0f817)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfa1d439835) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x121812)) (leaf 0x1622bc56891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ca354668c5)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x5702e)) (.fork (leaf 0x12223c46889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x2023846f8d1)) (.fork (leaf 0xde19c2782f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xa611421803) (leaf 0xbd5732e4)) (leaf 0x17a2c45688d)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xee19c2b847)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1021e434859) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x10c151) (leaf 0x12581a)) (leaf 0x17a2d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 3 6 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(pinD h 12 0 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1161bf)) (.fork (leaf 0x1b21642b855) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x19a2b44688b) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba3546689d)) (.fork (leaf 0xe21b435865) (leaf 0x1378be))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xb4561234)) (leaf 0x15e2b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b635c69893)) (.fork (leaf 0x1ca1b434865) (leaf 0x131832))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xda1ac1682b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e23b4728ad)) (.fork (leaf 0xf21dc39837) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x123896)) (leaf 0x1e22c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1021842e859) (leaf 0x12e82c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x18620c21803)) (.fork (leaf 0x13a2644a893) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ea39452865)) (.fork (leaf 0x1e61ec39863) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc4d82302)) (leaf 0x17e2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21a433865) (leaf 0x1348b8))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1c22844f821) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xdfdb836e)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 5 7 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 13 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1ae17c2c857) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f23d4728d5)) (.fork (leaf 0x12622c41803) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23646a859)) (.fork (leaf 0x1d21a432849) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1662ac51883) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe619431843) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x13a2540e815)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xf21d439865) (leaf 0x12de54278))) (.fork (.fork (leaf 0xb212422809) (leaf 0xca58d240)) (leaf 0x3b85f0b015e2a85302e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19a31461845)) (.fork (leaf 0xc21742a81d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x760d419813) (leaf 0x87)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1141df)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x10210418821) (leaf 0xba56d236)) (leaf 0x1da2f4568ab)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x20230440841)) (.fork (leaf 0x17e27c4b81f) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1161ef)) (.fork (leaf 0xee19c2b837) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe214427811) (leaf 0xd85a9248)) (leaf 0x10f1b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 7 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 2 7 (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 11 4 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xc21642b855) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x118629450))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xb255d2b8)) (leaf 0x1622a452889)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ca19431825) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1721041c837) (leaf 0xde19c17827)) (.fork (leaf 0x17a2744681d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ea1d432855) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xd1d9c336)) (leaf 0x1e22c4568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d232462889)) (.fork (leaf 0xfe17c2781f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16625c49883) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xf61dc39853) (leaf 0x126645488))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xc357f23c)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023e440879)) (.fork (leaf 0x1822844f891) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x10a17b) (leaf 0x13f677282))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xdedb624c)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 0 5 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 5 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 13 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17a2b44e83d)) (.fork (leaf 0xee17c2b817) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1f23dc738d7)) (.fork (leaf 0x19224444809) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xde1ac3182b) (leaf 0x115623444))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1be36c6b8d3)) (leaf 0x1ca2b4548a5)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1a233448851)) (.fork (leaf 0xe61ac31823) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1b22644b889) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23a4738e5)) (.fork (leaf 0xea1cc2a835) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xce595242)) (leaf 0x1e22c4578a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xc217c2b84f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x73066)) (.fork (leaf 0x1a224446889) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021c434831) (leaf 0x13a844))) (.fork (.fork (leaf 0xca15422843) (leaf 0xbf57723a)) (leaf 0x17a2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1be3646b897)) (.fork (leaf 0x1ce1a433847) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xee1cc2b853)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ea3cc69873)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xdbdb035e)) (leaf 0x1822e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 43 [47, 59, 11] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 8 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 4 3 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1a631461883)) (.fork (leaf 0xf21642b849) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1da1b435865) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0xb6565234)) (leaf 0x1762b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e636c698c3)) (.fork (leaf 0x1ca1a432845) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1622b41882d)) (.fork (leaf 0x1be2844f897) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da394668ad)) (.fork (leaf 0xfe1dc39837) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xd55a3246)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1da344668cb)) (.fork (leaf 0xd619c32863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x19222424809)) (.fork (leaf 0x1aa2744a893) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1e61cc31833) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xc6d8623e)) (leaf 0x15e2ac5382f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21a433849) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ba3544e895)) (.fork (leaf 0x1822844e891) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1021fc3785f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe0dba372)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(inc h 1 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 6 4 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd362a58a5e86971f2c3e481fa869322f445d81fa8423084452b434789aa2b4426b433f94c6092419f42af99ea0abc67b4345831e153410941c38386297219fc59b0b110cde41387f2866b22fc0fd433394b60cc456a83ba86630efc52d432f8b0a298a196ca51125e1aca195ca57031e15341324329831e139a190ca0b13e10c6e52b87270f0d0c3621a843103f90c2e1058a56861325944b381fa860f1adc5284305927e250c537430391f20c0a0e1c1c311a60c0e47e820086031aec52842ff8e4e259c38942fd94ae1e44583878a85f704c409981fc85f31714053829485ef160417ac3e707ca07d2179c29f15620a6a0e1ca5d119e070c46942f187c60f840fa42ef9142246a176cf0d1e390a0e1418d5c85d70a0c6ad42e985063562173c2831aad0b961418d54849f093c63342e3849e3192170c24f18c50b7e1278c6085bb093c62f41938326316216dc19318ad0b660c98c5485af064c62942d583263142129c253186d0b4e1298c3485a3094c61942cf84a630c2166c253185d0b2e0058c2685030a045e942c985022f42163c281179d0b161408bcc82bf057c5d6426784ce2e7215fc267173509a61348b8e84af09a45c6425196fe094412b8b70857b09445b642b9949a0dfa02dca4d00b50ac652980a908ce048a150ca5b0a960dec1db42938dde1bc45374291840a1a044558674851b049c529428b9aea35dc144c37d14b50a0e6a880011aa509be44b889b14dd09961038a56805f294c091802f0251097e044808284b72e945d380998d1a026452e42539856088c6164193989a313c0c8c1910e52064c52f41918322295a127cc5b04563172126cc17182a2fac5508bec80172f64005825d050230441268bc317a62f94005828102be30441268c1317f22fec5f58bed17c22f441418bbe849b300c6008bb5152e2eda005c28905160a045ea825d178e09bc5d9826717460994127825304b6097c126800b1e363c64599400b80162d02126c24d169d097e12f8b5884b7096c5b3425384a62dda127c24f170d09961328b9485172f645f44289850209740af8bfd17fe2fac5f68bd917ca2f4c5e28283975a2e945478ba684a309445ad820316b909461288b5e85032f241138bca84bb057c1378bb082bf0a04141825d04ae09445c08b8316f62dbc5b88b6b16be057c5ae428384d22e42140c267173d09be137826904ca2e4a137c267174109a65c480031715099e5cb820517310996127825d1709093e129824f16e9094e12d825316c9096e12f825b16ad097e12f82651e323c5c598426580162cfa12fc24d16990976127825716e5093e129824f16c5094e12d825316a9096e12d825d1e2e3c54597425d80162cf212dc24d1695095e127825116c1093e129824f16a5094e12982571e2a3c4c596425780162cea129c24d169109461278b5104a2094c7888f0f1651094e0058b3684a309345a2424f849e09447898f11165509460058b38849f2d1c126ca4d1685002e5248b3480130024579800a84870024578800a84830024577800a847f0024576800a845b0024571800a800f0024567800a800b001453f80068457001453e8006844f001453d80068007001453c80068003000453b80028447000453a8002840b000453980028407000453880028403293c5258a6a83fb29345248a6883f7292c5278a6683eb29245268a6483cf28f400541e59476002a0f0ca390015076651a800a83a7275400541d193a6002a0e5c875000d07264398006838f21bc00341c390da001a0dec869000d06ee43380068373219400341b590c6001a0d6c733000d069e3888002834b1c1c00141a38d4a001a0d0c6a3000d067e3508006833b19c4001419b8cde000a0ccc66b0005065e3348002832b197400341638c5a000a0b0c6290005057e313800282bb001c312800482b7001c311800482b3001c310800482af001c30e800482ab001c30d8004829f000c30c80008297000c30b80008293000c3098000828f000c3088000828b000c307800082830024303800a825f17f400441218bf6002208ec5f90011046e2fa8008823317cc00441138be20022088c5d7001104362ea800881f7157400440f988f6002207bc477001103d61cb800481e70e5400240f187260012074c391000903961c7800481c70e3400240e18712001206fc387000903761c2800481b70d5c00040d586aa0002067c353000103361a4800881970d1c00440c9834e0012063c1a5000902fe0d18004817b068400240bb833e001205cc19d000902de0cd8004816b066400240b3832e0012058c15f000102be0ad8000815b02fc002409b817a0012042c0bb0009020605c800480ff02dc002407d816a001203dc0b3000901e6058800480ef02bc0024075815a0012038c081000101be03f800080db01f4000406b80f60002034c0790001019e03b800080cb01d4000406380e20012030c06f0009017e0368004807b01ac002403980d2001201ac067000900ce03280048063018c002402f80c20012016c05f000900ae0188000805300bc0004027805a0002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x265c52f410b82162942302c6b314a1180e35a8a508c031fd452c45ff8fe229622fec8d514b917ee4688a5c86b300041ac45f991a6297223ec22302c90fee1fd8a5c87ff0ffc52e440188022972202c40514b908b6116847c8bef08140414105820a2942087c10f14a1041e0838a50821304245284037840600da106c20d14ad13a62748a5e89e313c452f44ef89de297a276c4ed14bd08261048a5683e707cc52a45f583da2952039c00300e507a60f48a548be707bc52a41f183e22952298c53114c114ae2958a608a5f14bc530452d8a5a29821a8c2230e25001e003835087730ee452d45338a662982121c24314650f061e08a5a8be30edc52d45eb93ea298a2f3c9ef14c517964fb8a628bc327cc53145dd93e2298a092c12514a5048e0918a528b07160c5314501840a19d227fc7f314b10b463f78a588013002430042c789fe1404536404380862952134c2d1058e307c6108c17182a09342ee82c7183e093460a8c1718421bac6018c0717e22f6413445dd94a204e46008c0717e22f6413442c7858e17742f082c717b209a45f98bdb058a14fc12d82bf04ae161415e8b6915062daa2f0c2c717da2fc45ec82688bbb2fac5f88bd904d1176e52c87f1161a1fd22ecc427061a10cc2178225045229b20f5c1eb14a9175e1cd839d03e9175652f85cf14be063c16545d394ae07140c482648b9b245458c891a8b97122c0fa434580c600cc1a241298252294a1ddca5b076e0eec1b7806103f916162c28b7c86ab0d5477045c786aa3b7a163c2c71819096e12d8ba88a7f14fc5dc45bb81520ce414a45b78f12295a2d9c277155609ea2d5c177019209e22d2ce1d11fe387a236c34108da1b5c09245a3925e102448b887b03f516761cf89168b2b1ea411d82010b2300140fe458f9a6e0d0469a45879a0a33846744555904e1fba29ac55514b5140e1bd84f0841f083c52b43d38aa606c429a434194b20f4c1a0882b14ad0f4e4178a5286fb0df453143bd877a296a165c5570a050976101862e84a722ac45381fa849f10cc2178a6c8327371c1e98dc882bf246458d89148017161c2c7824f0326099c625825300162f640af8be1059609345fa400b8596093412e8bf9181e002c614458f838231d22c3cc8918f10b4e0e08c7284cf0b4c2c382c7181e099c12e8bfa8b0f30941638c0b1802300c6118c1715463052163c26717ee2f64134c25117b9099e128815f17c5094616385870b1e099c134858504a1163e12d8baa8b0f14fc5dd458594b6161c2c28a5316f6192c5bc458794ae2dec02c8b788b0b2de402b8b7a8ae7350c0038d448ac7360c0028d848ac336441cf8d928abf39341c28e4e8abb3ac422b8eb286ab0d5476e859d1db50d561aa8a6285933bf41218efe85033c140048f0684bb057c5f382810a7e09745e1415f8592157412d815e8abb14fc5df425b974a096c5288095174d07066348a5518d60704530455b8122023452e892b14a1150652b821900920c2a29fcbb501562eda1c4cc15182e1c0c37e8200841723b41c4420794ae081c059820a8a53089c0fe452586ea0e6c1ac4517916219fc33a451594ba120c58e88d48907233452e447b8b9e120c23d850d814207f2241c1870905142e53189ef163a27d2284c07500f209d2283c0ad010209d2282c58714c50cce025833281c3108407084268a070dec27344eb94b6119c272c051076d13563728200899b091412381f48993281c4ad89f6898f0c6452a44c394da0c94151829a89831ae452844bf952209e225bca55036229540b9821503e112d6152817304f512ce0c68294896314f424484d0895f13e427d81fc895b127c24e81f4895714e42a08a6c8953296c1c283c0894f225444f8200894b297442b89271152281c250439f94c20e7c52d44a394ba234c58a88d48943233c52e44958b32121c2c64483854a0a7223dc295053602d423cc2a703f911de37f870114dd11d64d1899f133a268410086f90df629ba238ce93134a3a52234c90b1222080222cc275151609e222bc53f14c111360ba8346883f0e7c297441d8f0e295a20cc4fb02ea135220bca610a622b64295436b87b60daa02bc05714b50d4e2e28352882b19fc359438d94ae296c1c6855306b60edc10380df082702cc0fe433591820cd201dc03b14a9103e43c81fa881322fc204440b9dc61744772440990f2245a203c8c1122d0d5676d8edd06aa283452e4403955a08321fbc3bb14b50fb66538cbc87d733d41558cf687031b9c374838087d3294435f86b8825704ac52943c394c2124c2a583a6877f235c52e43ad890e0cfa1bfc48106fd0eae53084930a9a0e9a1d4ca610a522b9c29643a78a5229821d2cec5047e3b1a1d1c72504010e8670e84371c3d0e667498e95136626d4100412d825a294a1cbc20110a2235a093ca531526049a1cacdef1c090e4e72c822d1cb50e2e773838a87232b742c443838ab20e0a1c7c7f514b10e3652d8553077509061208ef0871709047774389916a246a1b2c36514b90e1e4cf899d14dd0e162348a5a8703288450d8a6e86ff16642c5437d8b162b1c2c04379932a297a1b6ca5f13222c9c4ca436b8b3216121b4c59f0492161a1b3c7bd0e250d962008ad108050d6e52b855306150d5e74984fd1d290d5676d85af1db90d4e124858c84833bac1208eec869f21e445f88471089)) (q (ReplayFast.packedGroup 6 0x302379cca10f42328a378cd5f06c63582229ce4108a6390a0a9cd5f10b235820a6cc17182a05340a981fc8ddf0d440fd46ed9c0218c670a8e28872f152c29943038c6209720e1ca5d03860c0c34483968dd318ec37284c08dcf298429e84168b77173c0c785ba8dc30a64556829a8dbf07ec361825c86770cec107452d8a6a14b22d7c5990b5d1b7652a85f5154e07ca36dca5d06c210c420246d98e920b42369c63504b91b3e26386008d970a940c1829e8d871d1c3a281fa8d4f1a9c52b86c18e9214aa35ec1b703e91aee52e8681142e1ae2342ca51100a1b8c342892f060d1ae652e88570cf11ade52886870dc60c1a112c95d12be07ea10fc21f044a0c3235ac9a113460802359c1b114a9025e04b80998132294214fc29d15320a7a201ca5708060c2a354c59f0b5f16bc2ee46a78a562aec29945cb8912172a19dc323067629b21bfc37f14c51a960ba81f08d4729742cf808b07f90da61b48a628d43098c13081f48d3f0d7c1ac469d90461ff4300469b842a0864186431f863e180234cc18908f9126624d849903e91a4e10a821903f91a4652a831702da07aa229c45312722972347c09314b91a364b0896303f51a0e7148e2b0742384433dcdf31bf919e652e8927094116e652c874705a1043e52f84f70b7213c2084ca51021e2a34084464d94be173c0c684e685cf39a472282e68c73388471946379bf2384a319cdf91c1918be6e68de28c5b368c6db45739b4636f22b0c5730ac1165e67d8d108b2b33ec68b44c3898633922c7ccd119c916166688cea85bb0b7465e41c1838232622b1cc7d19310b960e08c9285af31f464942bf857e163c6e742bf8516158c6dc428b85160afc16b82e51acd0a2e1458da4857f157415f86391a5115762ae86371a2515762ac863319f91566261862f19cd130e261862d19a5130e16e8585197d11ce56385970b26130a16ec2d505ba32a216ac1c105aa325212fc20500260bc412f41c1859a070463f43a58f4208cc2ca436794b21d1c41387ee86871d144af82230e4e1c6c1b342ed94621a6206cc34301b101761a1805c81af11cc06b41d78ab2075a128c2510c99096e1288c0704b6157460e42cd84a20b341768c0886ab0e941aa463f874a18fa31ec63d0c7d19de7488ea08ceb3a3c75046739d223a7a338ce8f1d3d19be7378e7e8cdb39bc73e466b9c7a0baa334ce1b1c5d199e70c8e2e8ccb386c71646639c3238b2330cdef1c0d197e6e18dd88cbb37146ed465b85c236ba141cd1d0505196668f82828caf33cc683465599e2341a329ccf31a1119466648cdc8017002c65a464f801632ca326cc0705990946326825117bd19365ed8bf285033bd414042e39de60a0216dcef51df10b4e7798ef884cf099c64e42bd84ce326a005c2670016327a134c2bd1901099e32682d305c60b6c13482671891193615e8c868c870af464142819dee0a02120cee904810d5676c83548c7f3b5c1aa45c79da6171a1d2ceaf074918f675683a48a7f3aac29f455f9d5214fa175ce4b05d50ba672482e88727391c1c9855f1ca50e4e1c98e5e8b1f36d42b1c28b1b410b866b882e085bf35b416f42d99ad20b622b0cd6505ad0a2e17285610ac6358c1458d788ac7158c6c345618ac23652141cd3105050b3e69682ce858b34ac16245739a4e0afa172c63905ca15cc692858f1a7115ce2b98d468c73343c31bccf90c67338c317cccf0c5b32ec2c2cca505bb324416ac1c118f50b3660d825a838315740e082dd05aa30f460c82cc83830704636455d980a0bb65ed8bee84af2dac12b42c996d2095a140c2ed05020b24781428185023c2a176c2ed0aba0b24780455d85023c221d2c3a51d86157475c43a5874a3b3229fc53f1d82157475b453f874a3b2a175c2eb0abe395a175c3931cc50ba6174855f1ca90ba61c98e6085cf0b9c2af8e5085cf0e4c72e42e185c20b9c1458d8085cf158c6c742e18ac2367216fc2df05c20a2c6bf42e18ac6363216fc5611b350b6616c82df051635f216fc5631b150b662b08d9885af0b5c16c828b1af50b662b18d8885af15846cb428385060b5c2c78d4085af15cc6a742cf85d60b3c2c78d3e859f15cc6a642c585d20b142c78d3c858b15cc6a542bf85ce0afc2c78d3a857f15cc6a442bd857a0b841348c4305b10af60e08c7084b7096c16f82d7059e30fa12dc1c118dd095e162853f04b60afc12b82bd0b0918ae75d85351d790a4e00187a90526191c333462986821fd217bca630b8a0bda0b2c223038a06240b24627840a1a0c33a4083840a021c041462594b2209c3f7450394be1704281452580021492242c223090a05bc0b24623840a030c05180828a2f1fbc52c44c9840a145a25fc2a502e612fc25a436b86d6298a226c4fb089911de2648a6288eb26744cf847708e91886102808907ba020a20ac41514a10d3e000834e8653288c52f8a2506510bfe11182fe8c3f1e841198c17182a1bb43758595029a294230ec42715ae10a230dc7bf0521186603b809b0849185e2158a95084907be52886b515fe0c020d4c22b09f6061410a8175035107b652a81ed154a07ba093c127025518563f98a588183089c06045898b12298a2c0c58114c5162e2c58a6289cf139c52f46138f1e295a1fec3fd14b9184600088448c1f264452f460d9332297a305c99314bd18264c78a5e8c0f) (q (ReplayFast.packedGroup 6 0x1a04250853d10b213423dac5db062a295a3d9c7c1141627e235ac9110d6a1ec6001844103f91e2e43c809714ba22a4493891688970a243bf431382e209ca0b4c0030401025e0b485230896025c2ef85e30ad215dc2be878b0f6229643e08a550f66176c4028a5100820c4a3d9ca570aa6296a3d8c7b104462964057827304ea131c066854914ae176c3e589ed0b4629443d68a548f6311f40b68a548f5f217c308434d869a296a3d1c04b14b515262a4824e8f170c343c5847d02ce29523ccc5db14ad0c4e52c8a550f3a1eb42fa87c10f120c4c2ed824f0a92295a0b4c44b012e177c2f185690aee15c42be87a30a4e05a452a429d853a2a4c14c418994ae0834542820e82d31e8c3d7879914b21f0421888050f0e176c1868a570d2606240b447998f321e7452c87c102d2294402080af0be51e663cc878b08f91ebe1cf87ad02da294423e827504e602d406684c7061a093c11c85f3005a1bc44f687a48f5b05b43d3c31704e51e9649789168f4714bc0db8a548f3b08d411c824e82d329643ce8601100a05a43c4479f863a09ca224c3410891112e04b85df0bc615a42be844b14a91e761a0820f104e1124529478b82fe0c32225c53902da093c18782a304f911260548294862b02bc0b241698082294204bc5df0bc615a42bb85710afa025c28d851314aa2964111878b089205a418a816d08f905a60498a5102d20c3218ac53914b202bc1278235062a07cc0208a51100a0a8c13c4449871e176c1a08a57089206241074449842e1a4c225844909551e6e19c82648f2b059452b432d8952173204bc5690aee15c42be879b012e29540db878c812f2964111878b012e024c528832d0bb619042ff8a5714aa06cc3ca479b812629440b4830c8f1f288c3c7479982ce0c323cbc95b144627e23c6ca55098e1e323cac21903d91e4e02f80350be51e462ed8601068208423c7c76d14bd1e360b680388f171f2c4f680930b4629423c4c8090be91bc61c785db06820c2a0b4ca590f161f040b48165054a05fc52b827908fa1d2437887888f171e1c52a4789898e13fa3c3ca59036e059c23e80b502fa295c2ed8805102609e23c2c17509f6136a3c1c28d00ee048a1a4ca23069227e23c0ca530252049c04e804b095d08ce6508ca3046608ec0fe477f88ce02a4210477d8ac2099c6588c790ac5135637184d4817307ac05c85f48ef709cc05d82768ef304d409b8a6c830305a40c0847c8eef03d40fe4621814e188202cc05914b51d6e12682cd0e463002378c34105390fee52e86f107f51c1e52e80930eb616b4378cadb07f919ae52e83db0b3e0ff2321ce9b0abe171a315c22b04010b763158c8d14a21c1c5f68c7905b909a63158c8f14ae295463c821d04d2325c655445388a619aa173c6f108a60b9a1c9c4530725158631586428517054c2b042578c56054c12b828b1b790b660a982d885bf054c16f465b82a6196a3bac62b04d1070612b862b0381099e3158266898718ac12b84c28ab318ac12b8558857f095c3158153057e378a172c2570c560b922aec62b04ae1572328c62b04ae0b7216ac62b04ae0b52166c62b04ae0b32126c62b04ae093231ec00b0ca10b26164863c86ab0b241aa463f859218fa29fc2c90a7d157e164855e8cdf1bc4337466d8de219b2174c45305d10bae2298e3f05d51dce3788e6a8ee31bc4736476f9276090a1b1c85906c629723b6c18d08f900e60f5803903e115562aa8a588ed70fac68147698fc61f841004767870a251452d837b08411d962fd8b130bf11d8e221876181ca07f23afca610aa607341d3471992561c62179c34104920bca3aeccf5058633da221c43b088629b23adca5d012616b41fd4759982e1bac60a425194ba37d41d082508eaf173c0c782968eab024c04a84a08ea721ec3a8c927122d1d3e04682a704f51c262d687088e9b36cc6eb874b9b761d0e6cf8da68e831bc42298e711b6636a46dd8dd71bd6380470a8e291c720ba47368e790c9e39d473583931c6a38947088dfd1bce1cee6e98d9f0c59193e1648e8d0e1a19dc31f855f057b09042e3838b0e79002e315864f057a323439f873b00150af615e800a8e7f087463b46f194c239942468e668c5730e40bd8c3a859318ac530425784ae1c1c52886410591054e0a986f114b9114e7218e4108a624f4528473d9df60a0239dc26904cd1ce652f837b0e6f152c273473594aa00fc29e873382f207aa398c9e913ca1822165c2cb14bd0dfe53185c106fd1a9610a86a48e5f24c448b46db86ca1b6c0fe472d870a2514215472b8c920972394c3730862185a391cc17027230520dec1bd0c0d1c860298a5a8e3f014438ec03f006d1ba652886e50c761ba438dcafd0c051ba63748a508e331a2c250471786ee0d620dec1bd0c111c5629e852a8e27031c0fe4711879207f2387c0890c4514de29b8a6c8e1b3a6c74e83571d023a1a385c8490c211c2604986fa84b73a1c74b42519bfa3844712424d84a2093412d47078592010c12b46199b4e36ea083c10b020e186401a81fc86cb2974047843506c90876650821d19451c1670e84471c3d1c0e52a81fd0d26010436e46138b9e0dec2108ae1085906b652b87250c0e06b430947019cea3a1a37fcca10f52328a37dc17904e51be62cd858c88d338742348e1e8def05e426b41a1877e068425046f5813a) (ReplayFast.packedGroup 6 0x1356454836d9256245a18ec31d066f0cdc52c424399ea1da467b42398a36144c1854061807a0184082423586da246a0f3c235047229b20f0c0a50bed076606180c503e905a627e850f14be07f44d9816882fb1dc473c40b38152109204bc1710aee15a40be80b30d1e05f405980970ad215dc2b8857d0af607644548a5d0f0e296426a8a55036e11f40f38223066a063452f819110f622d44ef8a5912320e14213842b05121cc40f080a914a6250434e8243070d1e1e04987ad14a91a3e52a81b70a7a135c287851103fa010434844ef86de10aa1a4c55304c9090e40389bb04850d1e055842483b313bc2bd8569012e05f4111834914b20d1c2bd85710aee15a404b817d09aa02cc2be81d91412281c347879f0bb61f5a0ecca5b0b9a0e144fc81d914be29540db878f06f610aa1a4c1fb10f6079c48b41d993f207640a28385044629641a4842701560594054850114ae294c04a85db12821e7c40387fd070d0d1e2bb857d02e21e1c2bd857d0aee15a452c809702fa135427789e90f16088c43d81fb02e2277452a853d09a2135c07487dd068e1eda3c5c9e90af615a404b817d03ce245a3c3c95b0fd6297a277c57b0ad2025c0be81e7081113564f681e503cf249c34787b483cb102448b887b069505f60598097044629642b485770ae215f42bd8a5102fa1f2c4f685a282fb05c40be8a5914a21f54277847d100a204c13c8a55016a14f426b878d0a1e07f20beca51125e1eec2778a510f761e1c52c87d508fa06440be8223100a2004409881104f209cc04a8795031a079c52f88b5066a26844d1879908ea13540f2878b14a51e66528863509811e563ca87d508fa088c2dc833513f21e3c3cc8a5a8f2b059452b478b8f161cc23c3ca590faa11f44ef8a01141224bc48d8a5b09de200440982790f32250c49f83870eda297a0f3ca5b123606340f38a5f070e24fc3cc44ef8bb6059452b436d922e0e143ef431594be1534277417d82e21e1a059c5690aee15f418a87b90af615f42b885770ad2296404b831502e227ac4f489dd14aa06dc29e847d02fa0c643f685cd0322295429e8809007207c405981fd0fd2249c3a989170fc60e7c52d879506da14ba3f6c2730fba1c2404a84a509a105f652a85db14ae06340be8a5f12b6135c26880e903fa1a4c02085f28f7305c43c3ca5914a227ac3ea89e90fda1e941cf87ef1026295429e84d709a200e43c387b88fdf296c2ed8a570aa614bc29e8a548fdb1f544ad876d14bd1fae3b681b714a91fa652e836108091f8e184868d14be12bc26b47e18126025433c47d782ca295a3e8c123153604923dac931124e10023cac61b0c4e1e7a306c5350a96297c511860c8f170a2430b4315862a1e2c04b85690aee15c42be857b0fa229440b88a5914b611f43ca878f0f6a2014409879904f11e56111833514b229543eb87950632201413c8273012a296411183350fae11f40c8818d14be182c52d879910be07ec28088eb0b991e562ed87948faf088c3e585a28fa306dc52a47b593ce1ed23ccc285084b109c5698424862b05c43eb87d10f32088c3c58335012e29642b485770ae215f42bd8a55036e11f43ee87c113f21e3c18a842b14ae03742ed83190a7a104a3efc39f0fa5104e0f8803908251f7652a87ad0126025452e88590cf11f5e3e887990f16025c2b485770ae215f42bd8171080a088c19a8a5914aa249c0db847d08120d2c0fd89f9062a1e3c52b84270bb602ac18c86270c3609ca202ca5d080a2a341ff47d184461e2c19a83850b991e6604b85690aee15f42bd89e10fa21e645058a0702e2116452a81b70a7a0c5c23e84d7007202d43dc47d18afa15a42bd8577012e27843cc8a0702e2134429e8a548f7303a40fe479994ba1ee454683ff0f3228241b083468f73297404984008f331eb452a434794aa06dc29e816f068e11f405b81fd008200e42f983190d261e623c5c097044615a42bd81450f16277c3dc878b13be1d4a3dcca5d10f6168c48b8a511262024c200478b812e15c42be857b0aee1ee40a28097044615a42bd89ed0fa21f5c049875310f61e2c20047d78ea629723e8c5a314a11ee652a81b702da11f40c887b9116a27940c6860b0512185c529836702ca295a3dcc47d14b227e43c7831514ae1d1c2aa8a530152109c2338a5a8f1724c448b476194be1834583860a813302a4213409794b2025c52e88a90f1602643a9834a813302643c580970ad215dc2be81710ec205c43c5809714ba22a411185690aee15f43a981fb0fa11d8652e88a914a224ac52d859d0446168c33f84a514aa06dc3c3853d08fa1d8429781910f7214d42a589dd13b2181a3eac1b714a90db605583850a6a152c1b6828911d610823e9ca5b14ae01342a983f700c60d6a3e8ca5d115229540db847d0f6e116405a87ad062e1d8404a8a070d711ede52e89271152282c3db47c78a7a13423e2c04b024d1eee0b68a548f73245c52e875303f6131c18b8a51082a19fc44284a08d6b2014345860481331e2c04b85690aee15f452a81b7013205b452a409988fa1ad452e88a914b202643a9834a81332974454892714aa06dc23e87b901320c642ed831514ad1ad60c68a5e813329741398279016a1d8450386b50bf2025604a80988ec3295429e80390ec213423dcca5d124e2954454822314161d4c0fd87b78d76)))) (q (q (ReplayFast.packedGroup 6 0xb36166824d0eb2300a42fc63510f624bc447485994ba249c1df437986f22c5c303462b8882242c315403194aa010401881e890ab0dec2e7877e8c3b10d404f861c90a7296440285da90a329643e085da909f02a4423484d858a33fc68a43d987b207d2424c4c71ce9211e2108adb0845211612884c690870c343948427013e07f229dc53b14b921060b784d08b6f1e842db4485831a1212162c66f05890a2e337828a859f19bc16746598cde1962141c66f05050afe33782be907f297450584a0907b24bc490462b8c5607f2273ca5f06f6140c05b84e6907711f441cc2f5065d20de528804102110f7e1ef88ad14b920d61c2872d00f61da2419ca590e8a1892418ca61092614ba417ca6108fe20b629e852e89e7063c279406b80d601bc210482b816a07f203dc42b00f610821d4c55307510c8653188a9064120a653188b50bcd020e12c83e7014a020a27dc17709f6135a39ecdfd1c2e19a438e86710592090439e838b0b8e157c74d8e8b02fa1e7c7148683104b1694704481d8b5a09ca246c48d14c11b4e32486d285bb335466b8ccd0d160b72406c3eb19fd183e52f86091646183a26ece8109ba3a0a388ce931d2a26d440643c39b8e37240c98710872f281c3cb435194c20e5c55b83c285ff0bfc40e83508e6f297c39b854b016e13c2411c54b09e520861528278903f0d2c3cb4639811a18e239bc73714bd207652f81910e6d0aa60c8829c85470aa41518a6c825b0274096481b802e004417a4819854a061c14e43bd94b60f0454383bc902f371c2538dc8902b296c2ab80550be119be69183191a41099e33782671026325a133c267195d204e6508ca3191e2b04646480f9bbe37741ef88ad14b9203674981691d29202e34686ee8d831b0452c476d94b60dbc21580f10661033613980cd04e9125e12284970ed920260498317100f09cc401cac304e11ffe29a854b0c0d1ff643d8302872f124c1cb47f9837e1c7a3fbc1d904bd0eb61d68a628437086c10b8a6c8f1b19fc280465783fa0b1c04884e98cae1df43c680c08597297c165855706f62b9427447f598f2158c52a8cab195a087464682d686db094c1b647f387b6141c1b68a5c80b3389471385a51c1218ca02bc05900ae294a3f8c09304e51fbe1ef88a914b91f4e320888884f7294434386e3098108a613c8a9104f50886110822906191dc645a8945122919b667a82c119ed194e531859b0df915463298ce119d9067e301819f0c0915266e3889d1b91114e2a885488677295c219842f0d360cea1c9c45307250bae175839285b30bac33642c5858a0b62337c26719610e4e3b8866e85c31dc473d42df8726388471b415385be054c1708db08ee70b7c6d6451b85be36aa1c9c3930ee50ba671d82e886330c6452a43b794b6297c4cb899313920a241db438d8fa60e3224cc015093111e6010847883ff175c0fa85cb0a3506b60d68a5e805307fc01446a58d4a295238fc0c50e3d1a9e3538a608d3b1a7452c47ed8f7e1a0428047eb94c6281c4ad89f084bf003412f41af809e06ba0b4c51102d11f8e24483d906be14923b2c76514b9158e2b085628fbf24ac48d47dd94a6027409447d7941617823eac7c10bb91f1e53184ad0b051ee642b8a1711b11ede138817914a91e7e71c82e88933126438b41bd837a0802247c48f092207d2177c92b05dd1c76229866c832b06540bc8a54835f03140d7871c879b11c452f412f879a04bc536464b85aa19441f6821d1919016602c864b14ad1e661ed8df28f2b24ac48d412d94a604a4543812c8f1b01d403c82768dd73894263c7731c6a0e4a03bc9170ab6131c03b4643924e167203bc0770c8504fe09f86eb14a51df604080ad04ed195e03e808504ed190e0108019058e028406044c7815a01ec2634077810a01dc263c277098e1e3a31cc021003e00641638478829b008400f8c17182a053409f8a510eb2294a2bac507122e24ac3c64195832a29521e8c3570732297a097cdc707a23722090c12f024204a21e6cdc91b8e0f3452d43d187a2296a173c63905cd15be73b864e832b06542e68507915a141a284c15f0a0f0f6c52e41958af2159c2b7857b0aea0654456878c832b1df42ad808d012a01fc13c83190c0a02445ec8beb00fa305416685090a0e0e1418381950c86298447086568efb15e42b382a704e91d764408dc88caf128c2fe83630f8d190e63c8d231a1636cc52d89171be6377c70e875d044e33347188ed11c12108c1bd8a5f1d020e644408ea51b3e372465b863d0efa331466c86570506196c32f83950cc6114c2b085631dc633843708ced191a340c16b8d19195a0b3c66082df19aa36ac6748dbf19fe375468a8deb058a380416c8e151b4e38a46dd8e391ba20ba46f387711bfa19bc70886711c4a0b2471a824107261cf43b9838b1cf6190a3c7c4ff06820a6a3c6c3db14b91e2e3d2840f90f6103a3c3ce711ce91bf6531858315be162209cc1390dfa29423b4c0f103f91d6e139807f04f11d466748cfe8e3316b4049827c8deb29445f6875a8c873a2c321453b94161c6223cc2fb0de90b1e152847883ab29641a582d0826b04d409b82c705f500a6058802903a914de29d85368e63249c4548753081207ea34fc3db0b8a1252347c8b5128a17322bbca5b077a2b4c1fb451b86ea0f6434f4477944611da27ec8a90ea1) (q (ReplayFast.packedGroup 6 0x4fc43b459599fe16523eec7dd14a506ee67081ba8d6b1ad4528493b8b320bc42c14779897e167c32b41098ef2042237dc59b0df524e647e85fc8b2f0fb42c244c389860fac2cb493591e223b4307491191c6239430746ed91021bb43cf48f983e22a042f9426984d2220a3fac7f51105221e6e98886821b044c0868a6c8287305c0a18c1489b3119c47c44d389b22a9c26946898d1224443b24933811e07f2496c22b07851e463c8828a83c302240f045299d263a541cc85110a1e14a2494c3890f42230a3e8c38911851a663e88a528b232fac5288c7914aa294c60087590c950ade0d5869885670ce4091424399ea33dc12182b705661642303ce8b0c9e19dc73a8e7108e2181a492c2e11d151e4646b859682d326d40b445a986321e422a1c1790a8616a4268491d8afa15a4139490f9c3a387c21e844514d9243668c82ce8c57111c31546f782f21bda484ccab11050fd61fa842f120f0a8c13b48f987ce23e21d2c3a51945219e1f38866920b3744443490384aa09640fa407980f202b421249019bfa384247dce1d1c3e2274222843d03cd23e605284208347068c46c48c991923a5247bc275154a09da477c3ed19ad23ae05086e085730a2415c48d787da163a46ac30d0a190e061c081ee853302dc14c48999b8e37242a4889914dd1dde70e8e1f0e0a18aa247c5c5091d0a7e14f87768c57244431548d39ba2221c6fe43c99b8e0f246e4473b8e76221a3d0cca1194608cc11387a0919b05f476888cc8a1b10ac213836f0a190b1668a82c48eef10ac03d877691a30dd421048cf858e09f2466ce8b0c0f3a6c2aec55f057900f652a8219007a07b202dc05700b504462da81110855123e24786f88747157414541bd8746181a0d6c1ad03792326287851103f90a5e1a08449158602a414b48899bfe384402c88891c491a6613086988b8f171c0fa47d181521f42463c2f50df11ff632287fc8fdb1a543f648c5904e155458784fe9187367c15f48bd8c5a18ba3d7c84b0f5d216e3e88a528bcb286c2f2447d82e211f2385c85b0e1522ee52c865310a5227e2a98a56833306640fd489d8e0a07f444dce1d0882387a44bc25511290e5e45183968f6331e4325473b9b6636a46dd873a82ff387470f87050f6211a20b3c17f02cd1ea61c3860c8f431e843d48200892f05b424b42c199ea0b0467b489582da11f2449c1790e81223e260864103d5162e01d858a911b26ac4d88a6e911718d43024889874237ca2e3c2f50a490e2e2e3838a90d316c450b84d0901f22844a287de8e8316c450384d08e7b0c642ff440b88161cf216ec86917b20b72325c86917b2192a2b7c40b0add193e205864e8cdf102c40787408c5f203c317425790d22f6433782568cc3203c3304395901e0e520e0cbd90381130e5ec8869098515665ec88690ab10b965ec82e48abb2f64434855c8ca32f64434865085ab2f6416a424d97b209321f6c86907d918f6434863c801721a40058cc919bd090620582408717102c1c54887901e379a442c8691989220e4348cc09103203c6f5487f8b62166c2ee4217861e085c0f8487d82f2166c26d458b808a00da2c1ca630b162b2c2c1437994be1c944d1837890ef0274092487582de11f2439c1790b3613423eec32502761f72438c17f08f90afe434880f17b236cc15f42bd881618fc15e486f861a29722cac59505891f565318a090fa921b61c28945084521ae07a80c903f9207642b885882cf059c23e47fb94c622a43eb458782f22072110ccef0b0d087e10f8221049d16be36188270ff50c062cc8a630b6216bc59385e085870c1c57b830085830b0c16081fc8d3305bc34c4869996e092c65c476b99c233b43b54863891a1b0242fcdc7112a372242ec2c70b6521267128848901b015c2bb41b982fa3a2a0dac80d14c500160da81b9000a298a406c4870f87298c2e2836a837306d40dc80050bc91af60df86bc8f47165c145474f925e21ec48c429f816e032414f41b99152297412581b914b21f0452a83170e1106e645f81b9036a294442f834b14b107262148a99085506e60dc81c90ec11c1e66683eb19aa1d4237bc59b04f10b360bc82cc8deb121c2cd834e859b0c5c3a7416582e205920e5cbd914a630043ac82d4838f2f6416686f48377335c674880c836b06d40e38760800b00145304077924e094c48b400580ee06ec3b081cb0dee0012241c51b1b7d001652e800514b22c3c3e187bd0f7e21642418927114e228428382530d161b0c43d8a51066e13fc48c85c514a60d04224838501521f4414d8427016a02b43d181fc8def121c2e28a590f821f0c1b5434f8a7a1bda18ec179101101de0dd87610392072c53085c50b36092c243885d06d20d3c125869f14b20da44f683db0b8a166c1a581e504061d1c42f887b0ea624c452880770e0e024c04b835f03ea188c529831d0e12295242eca5d10b222a4283832e8377218c1258a5f10ba171452d885b03760a24530886906d22164283859b090e0cba1b4c5c507b6167c1978aeb06d121a652c824b069627b43a382030b8a166c42c887b0d3e0f6c3f185cd00ee025c1c281f510cf029c210486394be296c42e885b03760a244314865925e2942431c5c514b22c3c3df86c3066e294c3bf83db0a0e2162329c7bd0f7e07ea2fdc4870ca5120e52e8483163617ea430c17704e9) (ReplayFast.packedGroup 6 0x294c17b816d050e225a0e1cad9142e297c49385350d76105c246837914b210f40e1434d8b8a125c1b483db14b20d0c1a68730892f249c35d8a590686103c48b434d8d02186c1a688d8850f0a1c13e4473924e1fb44a2840f123d10f61a1840f092e11ca20bc9270d76215c4a68a1714be1b9c55b86c114b20d0c2078497123e07ec46d830303861c9446e860e8477296c11d824914aa06b418b8a6114ae215c02c883b140e1f842c38857140e1f8452c854f0a8e249c40e87c70ad615b420b84670879105e529882703ca1b6426284169077016453085c507591ff63b98dbe8f8f0c5c124817904e51c7e02081ec8ddb3754376451f9c4e0ba211dc24914c21ee452f823b14b204741b4423b924e08ec529894512350bde2cf82490ff20bc44a487c6847709243dc8a5f035a298429a805914aa296452d8ad9023a08ec28f82f68477020c38f84ad047618b444b881d032224423fbc92d102d001e1928006823b249c08e47b994c2152c52d462384c6188a3d7c4ad0b8d1bbe05588468d6b1b0c3774647836e2252239c6c30ffa07ea21ec5c50152026421e84728c5f1a1c49c41ad94a206b43d242f7837e06dc17b449792ba1eba1a9c1b7092d06b65308a5b0a96296429a8059035a298452d854f0a96151c29a8059090e294442b8a550c5e1ad43238a5f14b621e443d8a570cfe07ec11187270dce06fc488846705ea171c052809906a6171421e84728c8f19e42cf83db06a518be52d887910f6294449388570c5e207446c859f0cfe07ec11186e7037e0bc41a941ad890e294442b8a550c5e06b433c831b8b3e1e4a0d6ca5714a6209c52f8a5b10f221ec343867f0d8608940fd82230e4e0c6c3738647049206fc0d682f713ce145a3c9c3db06a51d3639e82728e0f36a46cf85728d6b0924316462f849218b204cc5c5013118b62d88a070df9164652980c310bd15be1c383b685c70c7c05c42d385a60b8a2acca590f8220142ed451d8b8a219a231c67f094110de52889370c6a1ad220ac24d05ad0fd66df83979baa2212142c59f012609da02cca5514c2144c28e805910e503f63d1866e80b3298402c892701fa296c52c87c1050a15ec2b8854b0aa6297c52b83430e621a0430d86bb0f720d36055843708490a161cb834c81fb295407e892700b2281c18b88570eaa05e448e411d83ca0e5a07ec05914c2296452880fd0f82227a07eca6114b2294452d855314ae152c52f80591256246c1c285470af615f42b485710bbe04740f28409072e176c18c80fd0166109c52980ab0c4a132436140fd87ea281c252881d012a10f4483405994c229644aa8a5f124e016448b891b0ea621e41c28a5b0aa6295c1a181fb0d02186c35d87b90156237c2e283db0829016602c8a61124e177c28e85130a46047452a83170492246c1c28a5b0a8e03f452989450b8a0b340bc887d0b361bdc39a803910760a1414c4415886e109a1f6cd9f0ae503f61248a55062e05e443e859b0dee07ac01c827305460b1c26180fd01de118c4a8423b8e3e020c2e3405994c2249c4aa8a5f08e23a047688ce11a163a9471885df0a3a14d42898523023a31e43ba8267001629445f587a5038e296c6d9891b0ea621e42b1855314ae323445d82d7199a220c1f5824919b21dac3838655121a0b140a987731b7e19743a6866100b22944124893480b338241b48df3110a385433485591a1631e43ba8267199a33645f581c70ac6220c3b5890d19c21c1c162877300160fac32a81531b7e197433085c504920e1452a80a91b3e369c02c87a30b1e0fb46508ca3047621f42cd87f7053101664428e091c2a19a443c8a51124e3b4452a85730c5a37f43418e110f3e21f420a83930eba190431781ed00b218cc06384c711f615ba2acca53180216443ac858f0f4636a46dd87931b3e15623c9cc7914aa37f43418e110f3e0e4c33882c904820a041c5855f1d363a2c17084c71c4a016470e8e1f1136230c48587a08adf0b84173856e882b02a42e28249070a296452a817910fa166c197819505321e4c025803908da0c6427f84150d8524d6493891b14be24d41b488e10e4e128c33f878a92af1b0c445429992ae0b1c14c81fc92af03d41b7842292ab29842a58a5a92a70f6c127842690bf02940954559991a295c63c8a55120a15cc42f83c90ab1227e52d8853113d2546079822c910f385c7144237994208dc65145738ae6221c6d9862c8ab31e842ac87a2929f33342ac83eb0f4525364938859160217f24a5c09d10b5220605486128fef065419743a5874a32823c0ca53026a1e022aec2e11d160d5c74d86770ab9196600980150fed054e32c815285070a0c0a9465b8cb2196a16dc2830cb5090612082da85a7090416946619102198249dc8811c0522164408e0084cf099c44242cf9a360b3a441ccad1105223e4478a50907720ec531448f8492123a40fc8b5103d20d64a28834918b24ec53146898d122972445c8c514b122264458a50842f085c52a436986d2298a369c7470da51266008849888f3007c23c47cd84961f3215bc491056d0b0e1618a508107030c041486b91120942261c0ad10d50a2e261828a8f8b0864294464594a604cc3e243038c8a0c0a4a4c0870c4524f618b86fa911b223474a465394a224dc35a86350ca50e1e4088801070d23264648e9290ef26ac74a413f94a6))) (q (ReplayFast.packedGroup 6 0x294c23a829f14ad11d652c87c10af615a42ef85e315d6176c41386d90a5e016452e8405061a01043ce878887af130c37043d58ab20a7c52b4323813e029419141098afa078421a832280bb016c2be855914a2078435e8a590f82177c2f184350866025c0ec81f5007e162c18685db00ba0c6429c810886770b441a08449015202d414d41e1814a19620d7c1d9035e07840fa4323812e07d215ac1b10db2295a14fc55310590476504811c852311e415682b514d905460c1833a823b22d43cb411188ae14ba082ca590f82201437840b98172296207dc851016d016e02d8a5d06be005c008801515d6171c52d40d594be256c45a8a590126294404880951236250c4a2893f14a607943cb8a0101aa11d41c3830681ab297c51187610c1a182c52b819103621a4c0c440b98d86189205bca570362154c4be405d94b21f042ed83190171016e4d8857b019e04742b88a5915d6178c2ef857d0ad2004406a89271152079449388a91236296c1c2842b084201ec1f980e50156016c2a3855314ae176c3bf831914a620cc4aa82910f1a189c25a8a5111ee07f40a882a3008203dc082405b9152249c48d838500f6108419685f1006607f43aa807b006607f4115842b01f222a405e811101f6130c05b8a6d0e6e282c34484a707aa0f5c14e829f00ba0c8c02d47558eaa1bd40b984a5012a24423aac0ab05221cc40548a531066269c52b4737861e09e21aeca5b14be1cdc2a582a103fa00cc196411d94b2249c45481e51362035406783630af615a42b8857d15d61b0452d8a53137a22a452c86c114a6296c49381e51362035406783630ad215f4575811d06be0d7429e889f11521734454811d0a7a1b045298a5b124e0e143aa8a23124e22a43d9883f12ce26da3aac7a70dea032404a808d0eaa14540fe89dd11b623f402581690c1a17c244fca510a7605e444f84d71372295c2ed8319131e16ac0fe804b0072148c2f849bd94be1cdc2a587c71236119c40a85f114ae012c47085db03fa0c6404f842d07e625343be49b98aa6269a304c4970a96154c304872714ad26de340873089d31c9c35a4459862e0b1c274817308b126c62bd852514b526be0bc84b0862315a42be809702da0244188497992f2298a4b0c8a912c2298a2dfca570aa601542df4525893a149203ac08100ea109a4d6c01f0032027c186842680ff02b403f83fe93570c6412585fe935310d404f81310181269e4168a54934b14f435249a386f601ea0ddc1c70ac2325c48481ba857b157c15e49a194c622a42ee499f8f7e14024cec09501121d9229ace9b0a3614d474541a394a21a1c0d18306911b223474942b394a6028c15948f991f229524cdc0870f4d26661b08692932f11fc257834e91b3172c46c499594c211fc2a685308773092c2d9433194b60ee456c83308d77297445586ba93270034178808b0bed08ce1198a54932320142d680910f6f0c643db498f86321d6c0bc8a54931b295418c817903d5262e1ef89169303298c511882892ff1fbc218840486870d0c52a473594aa0c5c39a497d84320134201494f97da29445298c030e46253a2aece830aba297a4bdc5c106f613642eb49798b860cba4bbc37109e125d623382a092d3298c5038968907b103c41e47a782f21e9a4b4c68d0bb9241e5318309120d258645688a9107525763e4873092b305c422c4955924e103c48b495187ee037c2f84949851217c249cc95b14bd24d61a585dc925b0e5433143cb858e0f2c151421383621a4c10947078ff207d21e4c8a10d81064e48287070792064c16087a28b7f0ce42e9446f8b7e11bc004491f873e249c48f432194c61f041904911858e09d2485ca630f82282c30744e9858e13a40fe48dd8b9e2372483ca230a150596122816491bb0dec27948d983ea13340b24151858e0544151489f870a246a3ebca630f821f5a44bc1b1105d11de53188a308ed0c46153827484ef29b4151831104ed225604b85d6911301e40fe487d80aa0cae19c832a905b06c441646c1928a173225cc4b909e107360e686c0852b0ce414a48778e7e2422273ca5f0b82139a116ca5300aa0ce43994137826e08b218acea50abd06160c2831490bf014c2bb44e9811a13a22dec5bd14d920ee12485c5065d20e612a82590bad0a562e1818f05291d4666a875105891bb601186ec838b171441c40c982ee116406484d68317071412a818b08f904b6529813102591fb606e80e3077118ee152863a8f8f037407183bc8f730764322473394a6119c34c46ed81ca1432372c8771d251b060e281f48c7705dc22c460f8bc22c9c2ee4583900a17fa167ccff059d15b60b981fc8ad7067c1cc43f58a360fd229ac17d1b7e1bb2262ca510c761b94301437994a224dc1bc44978a6a2982239c019003a1c0a21eca6309021704197441790ae21ca1f1c14d11910f8624386e686f32224129434d8e8e094a113c3c3044e205a1a1c3170e650a0629e81790b5a136a120c24105010bde425867885d3171417a858c835b29540d684870a7a21ca143c261090908ee71282e8838721ac17441ad94c206b42a98a5a835b296c52a805914c2295c0d687b90476285c52f892710ae09241a68a5f03860a1c08e8a58850f2b64143849f05ee2964529834308e50a1e2cf858307c20f8c35e859f0492162450b88570fc20c5c52c834308e6) (q (ReplayFast.packedGroup 6 0x295c0d8855300aa041c297411181060412084c8c1117e080c1ce83350222154c2a58a5709d2297a081c57d0ad200fc4548a5d02f2022452889ed125e15c42bd88b508ce016c2ef85e315d614f408183190d9e176c1a08a570362154c02a829f020f1bc4103839d06461762081c08914a209cc04586bd0fa607aa07dc8a914ba27b446088bf116a00fc2bd85710afa2bac05c8a57014a296c0bc80bd053d039e38f81fc817b15a42be82730eb6022c44a40a594ae0c5c3678a5106821b2c4978a5b123202dc1c288d481130c5c3f8403f807e296a035c3230af615a42b8857d03c204240fa8427012e0e14047891902be24c4200405d873e14ba01fc03f00d6017452e803f116a02f402d857b0ad215f42ef85e315d6078435e8105001e025c084808f080224c422782910a7a151c20f891680d71a3c529406185f6016c04b81fd03b220da02ec03f116a296402e80610c3623cc2e6406194b21f0445a8a0b144627e44b3873080bb00fc035805d15d6297c2a5850301d2139c1bd8a0b007e22d40308a57017a0d8c52c87c10af615c42ef85e308ce04d4044809f085a23fc21a88588113119c02d857b0ae2025c0fe810500960814052859101721d9c43c891480d71a3c529403f807e249c01f88a9141615c402e8363017a018452b806b0af60224054842500b60efc41f8447012a025c31181048113282c454836314b21f045298833136e19e2035c03f14b215ec2b8805d07e61094055861b1152018452b87c10152294c4198954807f02f402d857b0ae215f452e803f08ce07844d68102807f29740308a570ab202f402e836314b21f042bd85690ae22bac5298833104e18941b3831f066a17341c280fb007e0e7c290872f01ce025c2eb808900d6081436183090c220a2428e406b94be139c1bd806b020d00fe5298a590ae215ec0308a570f82176c4198367066a017452e803f122e04741f78425081e02ac3ec899e823b294c0308a5714b21f044198367066a00fc48b857b017a209c36c805b081e08141b280970e6a07d2081c0970209039e52e843500ea100201fca5315d629640308a570f82189408189310a8e144c2bd8a5314b202f40308a570f82209c36c8a5d00b615a42ef85e306ca025c08e812d02ea00fc47c81f5045e0224073412d8f82209c171411d92621f0441386d90db601041a141038a7a129a063ca5f1346031a073c24f0f69018605e8a590f822bac0818061115222fc4608a5d023a294c05c80e70aa606c429e852e80c301842e640e78aa606c42bd85710afa177c2f180e7155a04b42128435043e025c10685d707620ecc035825e825b029c050889481cf02dc2a981b101ce235418683b3084a174c05385d6823b119c08e410380c222d42e640618aa602f402e805b070a01844a28a5300aa1fb415b81d9020504162eb87068207294c19c8a53051a1e0c17d80eb8306084a030c385017a01742bd85710afa04b408180eb063204144938a5d0ae215ec02e80fb070a06c405e85690bbe178c030808f0e05040e1c280eb0632041418c81b108e6040a030c92714ba24bc498855303621ed410f830d0082013403085f50a320fda096c22d0179047602d857b0ae215f44d681e1012e175c0d7410583622692081c38506c61bb428688d503fa297422388a914160efa07dc0e501ba1cb2075c553036229643e088510c0203ec1a086ed01ce07f403c88ea81cf085409640bd80ba0d8c52c87c100b615ec2b8857d15d629442ac8583100a295c1c781b1068202f407388b5125e0a7c1cf839d12320e140818a590f8220141c783410ab2295c2a9857b0ae2177c2f18055064603ac082410394a603ec362860302c20cd411185d705f2029c08e842681d7081c2ec40e7925e16741ea40bd94ba22a429d405d80ba02f402e80e700ba24c42bd8569124e024c1fe40e7925e294205ec92714b9017652d857b0ad215c42be80bd115222d452e80e714a6119c4d6809700ba02f44548a5d0ae222d42bd80e714a6296c23389ad012e06c42a9805501d6294408286930d3613ba02eca570ab2294420281e10bae0172075ca5d00b615ec2b4857d080a06bc1ce810881cf02f44548a5d118222fc52d8a590f8215ec2b4857d0bbe178c05c8a570362040c1cf8519123205442028435043e025c2eb808907f603ac073862081d717d4075862082a3295c2a981b114b229743e08a51100a0e3c31480fb0d8a0c1c04a83ff043e04b41864103817a22fc52c87c11182296c57580b9053e295a080c101020617d2096c183041d04760c1830c8187295c2a981b1016e047205ec91b0b3a030c05e411d94ae054418640c794b6297c1bd835c81870e1452d8aeb07aa29440618aeb14b60f54528853d14b21f042b480c7053e296a063ca570bb6209c36c8475063205d40f880c709b5030e2698a5b14a61fe429e8a590f82016c2b485710afa177c2f18aeb0676047452f854b0f0a129c16883410186191409687810909134e14f8a56890b25dc0fe40c38186076435e84848677294c52c87c10af615c42be8aeb06461094070810914ba06b425382d106760d0442d829b009602b40fe44a78e9214ba05eca5b0b3a15a457584d30a7a134405e83d514a2129c5758a5b0b3a0f5452885690a7a210402d857b0afa171c02d8a5b0ff20c8a2e3c7f903b207d404385f6894f) (ReplayFast.packedGroup 6 0xb452d8061009e081401b8a5316322964460891b070a1af443d887906960e7c2bd8571012a024428080a9012e23cc21281f500a2030c52d8051085e10cc04885df0bc61de425f879d007607b40f98513095609b41dd8006804b23dc0128341019618043678801102224740b681f500a202a402f854712a624fc4a1820b0f51017e52d839f083e0fdc29c83ca804b294c02d86bd10f6296443c834b14b60e7c01f8aeb00ea15f42b4803f11ee294c02d86bd14b6176c0548319123a1dec0b681f500a2048c0928025010a0eec0fe851300be17d203aca570aa6015420f835b00ea077448e40998bb6026430040c386321b3c2ed809986820e3201bc02d1632296402788c11236016c10286bd00c221ec43c834b14b600fc2bd85690ae215f42ef85e30d1e00dc04c80950126140405586cd07d210943678641097e195c3ce86dc813315c42bd8061005a2c6452c804f1182246c52d803710f621e41a5803f0afa02642a98a570bb60c642c34099807e296c2be856911ee081402d857b0d1e15c403c809703ea026458c88c112360e1435e839f0bbe178c575841f0a720f2c1fb4099808e0b1a03fc0950ef501ae0168b19009e230448d838500c2296c1cf857b0ae22bac03f805b005a296c030804f040a297c1cf8b191182246c1c2806b03ea0144150407f94a61a3c01b80c680eb0c640ef86f080d700fc188404f80c200b401f805b0af615a42b8857d0bbe178c575840f10f61a3452c88790696296c58c804f123622d44f2807516322964027891b116a21ec43c834b14b60e7c2a5806b14b2296c2a5840f10f61a3443c834b073e0264417406b89ce01ac52980b90baa295a03aca5f013201d406a841f14b20d2c054807f084901d652c887b10f20d2c52d839f14a602e452b8553105901ae52d846712ea012c421404f94b221ec43c834b14b60e7c1c2891300d6276450089fb00ea244c207887b0d1a296443c834b14b60e7c3608a5301b2026402780d314b6030c43e8a5681a729644a1893f070a103c43d868d10f20d2c52d839f01a629642ed87270add034e52b855301a5036643d8879081e1a3452d839f14be030c52b805512e901d603a89d9081e21ec34688790696296c1cf89ad01b2296c3948975009e031a06cca5f0132013c06c80de80eb294c05c8a570aa620b2035c91314b221ec43c834b0d1a27e44788913070a103c111887b0d1a296443c834b14b60e7c0358431085e031c03f8099083e154c2a38a5700ea093a035ca5b0856109c1b780b3014e028452986bd03ea02e452b85530d2601aa06fca5706720e3206cca5f0e4e13a44b783b681ab112c30440d394b62c641cf841f0a720e1452d85f107ee252406f83cb01aa23da027c22300a2015402781f48187296c2a58385044629641a585db0d86206418c8801060a08fc061817b02060bfc153837103fa0f2c19940c394b609cc13c808b03ea01442f883f706e20f2a04cc6bd0362013e0458a57009e13a203fc42f086614e425580c300eb0a8c274817b0e6d01ae029840280c300b443d8a5910f20d2c52d839f007e15a42be8aeb094a02540bc89b904e6295c18c85da809f05ec0d2874c805b013c2be803f005a1e9452883170e11013e27e8a5c805b00fc2bd85690ae215f42f188a9116a22fc46089ed14ba03ec1b1802d14a602e40528a570362018445f89ed118200b452980b914ae15f42bd88b51152297407d836300b6177c575892f1232296c1c2806b086a025c03a8a5b11522974217892f0822013c0fa89930d4603b422a80d301b2117203ac0750ae2219a03ac04f03e901ae2b8857b14ba00dc52b8553070a06c402d856907fe01d404580970d2607d4390840280c32944049828512fe10143bd807f086610bc34d81fd0082296c2a9804d061607b406584aa809f154c1ce882c806f10c41b7872c805b03ec1b188b5115229742bd8061125e24641c2802d08620262016c571115229742bd88b501f60d8c030892f12320e144d6809713da00fc02d85690afa177c0168319062e2a9436785db0682295c0d88693006e295c34981b1061e297413583ff08a61504083403791ee0254045860503ea190402782390be500b64548a5d01f60d8c030892f12320e1401f857d005a1de42b888a914ba15ec45a89ad012e016c04581f504061af446089ed117e27a42be85df0bc600ec02280370f3a026201bc1f303da05ec13685390a3200dc0818a5704720c9c08a8952805b22a445a80fb06c601844608a5913da22fc2b88a5d0af624bc48c8385135a025c0168a5d007e016c2bd85690afa177c2f180930106101403581d90ef619ac35e8433085e0c340f3858b0a320402016c03f0ad215f42ef85e311ee24743bd866b07fe05ec0fe80f70f3a00b429381b10a46295c36186d908920a8c0c8880b0c6a097452d83cf101900b60fe838514b224bc02d857b0ae2177c2f1845508b60e0c0168539054500b60f6802d007600d4191842108da0b443618a57065602dc15c410790560622081ca5905521ad2030c8a914ba00fc2bd85690afa294418b8093050a25fc3bd807f00c103ee52d80fb14a622d44548a5d13da27a401f805b0af615c42be8a5915d6119c4d680970206115c08389730b0e022c35e810903e9041e02d88b50ae222a452e857b08ce27b42ef85e315d60c6436785db0682))))) (q (q (q (ReplayFast.packedGroup 6 0x9a41f788b514c622cc53087f5038e2fac35883d514b2209c36182d1049617141a443ef928a1fd40e38beb0d62246a1eac945116e246a1e9c76b12190f162e885710bcd0d2645088b914ba167c197c50515d60cba13cc1b10691097e23f841882e7121c12f40bb94aa05cc05d8278821304242c743bb886229720c1c18314ad0ede400881114dd0ece01981fc87570184350437194be0dc427c80ec872322d43f78854846b19746d98dbe826f05b400e8a5d01260f6c1868401080a04dc2288235135a0e421d3c1f505ea2342030c46701520dd403042d7838e0b5a1c8c39104650e8e52b818f0f350e4606e80e508550e3664b8908870f256c4c043839412173c52f895b041d0dfe456891686cb1d244178a5486bb06fc417423d847a29521adca5d11420efa1a6cced1a050d1653183db06fd0cee4238a5c86671fbc212432b9262246c46082f8864f33341f583a2864720443b74215874229720d1ca630b82068a107c5d10b8a17aa0c1c183042a083a05fc87b0e5502ee05d80bf03e10c7e53187c913010c4e48c8b1f122d0c1e2468981060d0c460bb88208247294440288c10cfa267c09185cc843316c42cd8102818f295c10c80c6861f166c189416b82d621c209bc40508c2113c09b840101c624ca185c98114bd0c1e23f8a5e860b22a43f542ff94be151427a80ec85f3103c48c417182e2005c481859b0eb50ac6413834105610b8e531895b0fa90ae62d885ad0b3629744548102842329842eb83a6841f295c1078a89042104ce0998a6285530c244c042a387b617720ccca63115e25a2099c68d14120662039c53d1329012610c8049026601041a28072853f175c1e9429d83ea172c43a429186be12c2146ca63115225a2144ca5b08ce0dec40a428594c616642408978850318840ff427584961f0411c426d86f6119c216426594c20e743af425f86c6105a07ac0e501ea133a12ec3190c29093e29e844c847f20cc19a4239862e1c2211ac5b50b7905d652a8175042a23e210fca5f06f61932109c26104c6175a048c5ad012108363258a5482c30dec0b0401f803e00643f788a910de10920d9c5db0bfe180452b834100aa09940d98a54841707ec32486de8413000c24a420784ce1dd463c403b8ca200ea0f9c9b914c1064e0c98a5a838b07145314097812e29720f3c32b14ad07864be8a5683bf0a7c53041dd900a1eda0dec55711b906ee2a68896835f20ec531418b8936062a0d4c7450699069e3178a5c834b207452e41a394c60e442c0419994c617ac59085dc814b029452c418993ee298a047c08f135106161f2852482cb122c0b2417b873a1fe200ec01d003208ca0b6c023003e08ca0b0c5cf084505461838319111d04d64a68a5c8193135c06481f0825b161c027865682471afc1614033878200cc2f8411d94c20e9c55b8532822b07341d541098f622952083c93514c5040e3078a628203296c0d8839f0aa60e9a07dc1a7033103de2d6835f135d03b652f84f1156213b206fc08b048e09ca06cc2a5035103560bc85ad1006161a061c2a70185034e23f81fd095e0d8414040cb83622952064c0390e25031e026830a8123024413a40c3812209c205ec249054609e2052c4ff161e0b4204ccab30411025e0488435080102261c285cc80eb281c4d0406b9d9e157417084770f0e193a033c09111ed019670b86690e3a19c416482410716157c74d8e8b02fa1e7c031c3a11c51018600b801105ea1714210405b8e922962023ca51125e1ba2001c00314a900fe52d854b06ee17c201dc1bb058900be52f81fd095e0612002c0510661000e52d802f14b215f42b4803f02f2000c52e808914a22bac49780050bb6295c00388b50af615c414f839f014a02f2003c7a5073e0a7c52d400593da0792001c02f007e001c37a8aeb0a7a21cc074836300b615a42be8003005e00fc00386f515d614f443980e906c6016c2b4857d012a0fe400288a91256296c2ce84a113c2176c4dc8a56800b2944064808d03fa021c35e8aeb000e14f443983f9012a22a4017836300b6006404b800500322bac003853d10e60fe404a88a9005e0d8c01d839f09f900ee023803b0a7a0d0a023ca511256246c52d84a1070a011c4f08098800b07d40438a51125612844f08060800723dc3d382c700061af41028a590362295c4ae85da8007294452d892b115201844f081a30b3a018400c80030a7a27844f589e70a5e02dc24b854b14be00140b481bc80c318042ed8341046900be01f80070dea2bac29e887301d205e42b4857d06321d6c2d581fd0072296402d803f000e14f40bc8319123a1bd4575887301d215f42b4875b0b5607f40278a5d115202541b186bd0a4e06c4291808700ca019c52b8a511256128448d89e1070a1b640168341005d013e18c808b0d7a00e201bc8a90fbd00b652c84a70c49001e01f857d00c2018c016887b14b221e41a58a5b16320e7c02d857b0ae215f42ef85e3009e081446086bd12360e14035895b006e294c0038021012e07d4028876d0132207c49f8943100220441c389fb14de08fc4a88a2314b61ffc306819105120a7402f833080c7294418b870880bf0f14151402580c60cc2003c03714a601ac4ad802d1632296402788c112360e1402d82050d7a018443d88790696296c01f85690ae215f42ef85e315d600942be805b007e) (q (ReplayFast.packedGroup 6 0xbe458d82a114b903e62e0846706f6211a05ec03f0156256c5318a53030e08940ce86950b82296c1bd82f314c2296c2a5895b14c6294c0c38225007e067410280ab091a02f40de811506f617042e680890ece21b4019857907ad02f65298187044a296c1bd8a610a96256c53185c1007e1a540ce819b0156123452b833b0bbe178c2ed85cd005a022452a83190ece21b429c8847006612a42b3857901f21aec078877d0ada02f219dc11d14a90bce32180890675045653185c114c204541f2837c830f296c4af895b14c600fc5298145030e21ec284815f14ba0a8620b8a60830f02ac1c28b030b820dec3b38847084e255452e409d94b6018402fc37b08ce134a01fc95b14c6092401f8a5480af017c1e782c6807f29844ad8a63091a257c52d84b914b2139c25a89891306061c01f809d14c2298c1c282a100ae14f41e5409d89e222ac2e6403f94c220bc5298a63130e26244c28983037e06dc17a8a6314b606fc0db84e91142026402d80cb0b8613b41c2840f040a1af41bb803f0932206401980570f8e07f420e82c7013a0bca0c3ca6112b6298c2468a5b0972139c25a818689e3257c20744ef921a0eb21e5ca611062032c52b8827094e107202fc05f079513b647a8467110113a617a88548627245c189842710a9061e531815f070a170c52d8927122e0c4c213885506f6294c01984a900f620d40c384af1045139e1cf864302be22841c28a5506f614741a985d68973256c5318a5d07b612e2272c4770ed5134e52d85d709ca07d2260c325055a027414d44b992b6298452e841714c511ae52c87471115105e2e18249082d00262358008880b0bd420244b594c2152c52d44b399c20fac67482ce85970b2c52f44b19152298c2cd8960849b0934484888310261052255c457192e220c63c8414894311b463c43d38c7a0f4a22ec47508ee15443b5845c8383115c0e0449f9bae221224ecdd71275126e6eb8660846b1dcc11a44978ee6370224ac51b04690b1668082c4840f081c66c4485840e336a005c2070015099e1338cd888ef099c66d447584ce002a106c20d0b0911ce106858e88db083466b41c7838e158a22dc1c70ac10936126856287f70fec53043498692298a154c2a914c5114e2298a58817f22d405f427984f2295a08fc8b5023d10ae21581b487c30f8453043a9875229821aec35d14c10e1e1c38a6280eb01d453141998bf6298a0a5c14b03310c161828a62803f22d400f432f94c6171413183e7065d0f7e1ef8a5086e30cbc5314171801e05c20ddc1bb14c10a0e68581c70ac2099c3fa837105050f4e2a883d285070a0c22d890c88bb243414143d387a60a0a22dccdb0ed5115e1268560869b33841f5834c8597063c16543718016336c2a8423194be11fc1b8422f91f608bc118890e841f083c2e7893888ab086c47c44538e8a15521ffc92f062503d61b080f507fd11463a486e714a9113e124863a889b024c2cf82550f59112e00a800d1206266a0d5ca5502de06ac420899911f110ce21984c68863297421887e885f7049c064429d8d7a0a72072c36f01ca108a093c0e909a1011652981fd05f6011409343a384921be204cca570aae063c1d1833900aa0262219ce0904a105de0bb82c70e3110be25c83588857000c34f44278a0e1fbc531441994c6166c240824912f1105e2cf832f0006124c2c643a394ae01542ab83a288231a040d6440594c6166c21e43a983620ea2200c31709690fee2e586e687df298c1908b270ff50f7e38d84c087ab298c45187d682e714f40b943ad846a367c28d423d847a29644028a6304920c64530836914ba24ac1d6880f14c2298c575824906d2297452d806107aa166c53143d592c206bc48d83e70d921af413943ad94c629842e283ac84e714f40bc8273012a05421e3c59b035d0eee2e184b2847b296452d8a6314c205ec11e83bb14b608f4530817b100a298c1248aeb078e298c1248368878f297440780610106071435e87ad01fe14f434843bb8776020c25643bb94c6092437e423d8b36298a0d6ca5d047a06b2004c33d0011027e04f8c7886db0f1c02f423d86c612820fcca5d0a2a17e41b18892826f21ec369411f87be22a41dd81c8817f0f7c4548429086a297204fc2690fea027c52c824d1802298c0e38beb0d5e1ac4356811f017e102453140bf82221d1c05f411f91821f2c28086d11235044652c834b0171027e1ea87f50eea09a40fc8c8d192e242452d8a55013e071c5f58a61049a30042338ca3194208f411b839f07362964369811104460db452e859f026d027e1268c011946328411e8a55023e018404f411f849a300411b816d003a0fbc2338a6107ca12741ba8185023a17c42ef85e3023e1d8c21443ef849a300453081c717d60fbc24f811087df09346008a61038e2fac04186bd0a7a14ba04fca610a9e29540e38beb049a30040bd8237013e071c5f5824d1802127c088409f87de177c04f85230a262964119880506de0444481869101fe1eb42c985650ace29b421c861687df071c5f5824d1802298404186bd0dcd027e1268c01013e071c5f5817b0bbe178c52c8443100a06540888903011a10942b287ac83f329841268c0103f2296c233805506ea154c1cd85f083f3296c0e38beb049a300452a808314c206c418c817b0222240c25687bb0c8e07e429e81f087ab) (ReplayFast.packedGroup 6 0x11fc0768009095e152c10f801f14a6119c0198a53073e0e6c1c887a50f72294200fca5f0b9e0b2c52b8a59104e152c23f821f06f6009c1cf85d70ee2081405382f3117e1b0c27f80b91116007a013ca5914be173c1658a57104e152c23f821f06ca145c30a888b0f92009c4548335003e297410180a703fd009e52f854b06f611fc0768009095e0224019401f86321f2452f85cf08fe0dec076854b043e22a4213833514ba1d9c10185ad03fe037c04584bd06560ff2004ca5f0b9e0b2c52b854b04620dec00c80a1001229644138027003e00ac1b285170c2a222c125831910ba02042ad886d1235009e00480a114be173c1658a5708fe152c10f8a63004e0e7c1ce821305ea0dac3b3815f14b9009e5318a5906ca009c445802880570e7c3b882f28053065420c40278b9e0cfa004ca5f00120e7c52980270012297c1cf8a53005229744938312804f21941894009801214f452a400994be152c23f852f0142294c233837b004e173c00485e314c602fc1658a5714b20cf400c823100560584216806914a20b1c23d824b00e2176c4c88a5514ba1af40bc879501b61d0447885e08057294c52f80271a16300c22b85cf0596323425584e5121a117467080a108ce0dec2a580090bc6298c05f8ecf14ae29641b2833d1c623a940a68705003211fc076821f010210d404d80ad088e29746f9812105e233d414d824b00da26ac2ed81f5005624ac0ee85591b660eb42d884bb085e333463c83950bf239c42068cd50d5a38246748beb0cc62134239871d0ffa03f2015cdf31d9e297c2a58d0b180638c423f837b17da0be4674884d046a0e540158a6314ba282c49387d90bf100ae666802b097610bc738840d1c12198c38e8e3118f211cc3d18db3022900ae150817914a9009e52f85cf0596294c23380a10032295c2a5837b08fe043c07682ff004e00ac0408435013610ec0568447088614dc299810d023604642ef8a5906ca01f4042808f14b10216085811705362974493824b0bb6297453188a9019a1f6c3ec85f880fb04941a0825c8057009c52984670142297c2e782cb14ae152c1bd847f021e087c39c82ff02c210b4015853d14a900ae299852f14b20d940348a5100fa2944213806f005607d406882f503fe036c06b8a6314ba17bc49582ef14aa17a447088f11126150c1df896d031101f6060807d010a04f45368113011d030652c842714a6119c0508129025609fc14a80510182264417a8a55012a2974531855b05de23840fc40cd854205e452a408f83ba176c125878e80d318e4529402994a604c423380a114be152c23f821f0b9e1ce43f1808f03b209fc094402794a6119c0508a5f0b9e0dec23f854b043e1f7409d82ad064a0494013806914a6119c3ee813b01420c940928027055e050452f85cf0596323460184ab08ae38c4752814d14ae11fc2a5821f0e720d5c7418435088e29746f980cd084e0bd40378a631d9e07d406d80290a7a2952014c5330a5e342c2f48a590bda17bc1b28ce109ca117426081d701ae2434125802901a2176c11b8893124e0efc2fc89a118f20b743ec86ad12da36cc1d68ce9199a2fb44a78e71072a21346d4873b0ffa095c24e840a819b297c1bd847f01da152c21a8a5d0142297c1bd84670b9e1084450844701020ab41658a57043e29641b2835114be0dec38b842f06c612f409a834901990d460fa806d098101a621680c105ea01a41a8853d14a90d460a085330bd217bc06b808d01a10d264d5827086770d8c09a42f998f211b212ec2d104ba02941dc42f194a6152c1bd839d09d50bb6531824903310a8625784c3010209c214ac34109fd09b652a853d1319076e34981db06c203cc26740358d2600d40fe4261891a077a01ac03503d9089605485bb15861d5a0e3c1c71212220c40982d68437235c2ca41b38f4608cc46b41a38b2e0fac426419d94a630043ac82e4832f0b84303418d9282248c490418791ae1cfc23941158ffa19ba07cc5ad101103b652f854b01d902764bd828881331a4c21c843f043500fe52d809d12b6298c2e18099007e298424688e911ce29541a882130346162405ec5b1034902764ad8a63007e02ac05e80f9091a026442a8427013a2974124862d0d7102764ad8a63007e02f41bd85c3013229842468197044a080c1d584e90b12063425d88228133256c5318249033a0274112820312b6298c01f80ab1306257c4c48a61017a045404c8341036607d41bb81870b8612342078313124e2974178897906b20fc413640998132092c53185c314b202ac14a8a570e8e16e4052841d0f9a058c3e782ed04c20d24479891484c302ac5278696813316e404c8a54833b256c531809d044a257c05e803f0156098c0c0819d14c6066c0c0419d94a2196452e88a10ea5066e20783fe830317041bd84d8813b256c5318a61007e02ac05e8205033606041688341036602740ce88f30b9902762a5809c836709841dd41878682175c10983ba830300fc0ce895b14c602ac0c0839f122a23cc0c34181807e066c5308a590a9602f40c08b0d0fca295c0c781b2830300fc0ce819b12b6298c5308a59017a02ac246860114aa0c6415a85cd070a23cc102854b0b820dec2118421108e159c2bc83e50d761df426983bd006606043b441878b820dec1794115807e02f4368895b14c6257c2e6819d084e))) (q (ReplayFast.packedGroup 6 0xc5c0bc808d0492166c46740a18382242204cc3950cc901260d88339009101e629e81b10aa6107c1ff405382f20ae4268404d922e101c45f86c2803f007c0998a5a803f296c530801f00a61f0403c8a550142026452e895b14120a8c02640a1818e29745308a55036201e42a680530f82007c41780a114ba013452d40a194aa14f423f87ef15b60f74180810f14b605841ce81ff014206aa026ca550362044c066847f031e173c1bd882305e212bc3818693009a16a2066c47f0b9e0dcc27c80cc818f298452a81b100f201cc0298a610f82000c1f740b38d86155203cc053016628243e08a5f12b6298400f807914aa026452e82a3041e031c17188c1117e02e452d8a550a7a06c40898a5d0aa60bc40f081fd11aa10c4232845f0b42169c16740b394c2007c02987c100f2297c52a8099018e3b3c52e83a11bea06c40898e711a16367c63c877508ea029c23b855105b61a7410e8e811c12296c6d9855309ca243424a8483072a198c718871d02021fbc46088bf0172323c0f0830d1d4a05043f1833900aa05ec05985bf04f20a3c0ec82808283300420a81411b4e0a146dd8e151c521e7c0be81971d16131c33b8251057a241474d81550a5104067188ecf14ba0e846fa87c10206173450289ff128e250444c888d072e19c470a8e290f3e05f47458e9b1d4a0af2063ca5d14aa14f40018487056e10ac131829f14b502663e083ef0006040203cc01f045a296a029ca5b14c6298403c8a5d07b6007c2cc843114aa14f424380990362154c3f185c50856018c178824b0426014c349802d0805029e0eb826880f3296c530855314c6121c52a81b10a7a107c4938099122e22ac453895700f1026600f822d14b5018e350842a808f0ce4112401f803e296c0048a60803f296c528801f0ab2298c42985c50f7e1ef4125880514c2103c3f983710b62011c00f8a5110a6092c2ac8a6114c61714085404794ba1a2c329837905ed007e04c8a630f820fbc52e83a11c1237d46858beb08b6323c64b82dd08ee295410e8c7905ae23bc110890d08ea15440a98141046a0e543318a610362154c5288805071e0d040638183061a338476780a70eb2007c23882e307061fbc46088d501660e14600828b1b5201947188ea507da24bc3a780d700c620bc740401f94ba0e846fa8ea51ce238245f5845b191e325c16e847705ae23bc110890d08ea15440a98235072a198c718871d14a21d644028a611b3e24bc02386851b4e090c6d984970cde0a2c60080550d8e1b5c0f383df003e3a043ae82ac814f026453187c107de29745308a550362154c5288805071e0d040638183061a342c10e8beb08b6323c64b82dd18f20b5c0a08ce114a6300c02a81e701523a040538e7105c60e0c19940a79c62298c3e083ef14ba0e847048df517d6116c64b82dd08ee087416b88ef0442243423a855102a608d41ca86631d4a3b3c38e8a5d074237d47048d9f1b4e097470a8e290f3e05f40cb8e8b098e19dc12882bd07da3a6c1f1828a813329545308a51125e01e62e281b10aa614f4243823107c20adc20f839d0bae178c2ef82f51232029c1c28425084201e404c83b108050be670482f882bf0e140af42f98d0601a470a42f39c12199c3318e15074237cc12e406980d21272178c0a1086a1092151c42705450b960aa88bc80f3028403c83a704c61b82155ccf7055633d2010c023004202b20aac15502ae205a0aec15b02ba205a00cc019003602b216ec877038d02fe05f84c6859f132c22a42cb924e0d6a157c681114a1d920f6c7c503d9009e1298026820313f42438100855b002c32a865b0cbe0e54331871d17d6131416b839911de19c467482bd059e14d2150c6410be50a6e3e08a62828333840a040eb81d607f214ac0ad12090a163fe818884bb369c032414191de0502099ca5f0b9e0b2a036c22b0159019624b806c80c73b3c6fa8a5d1bfa385c03180650f3e39c41758197026610ca11bca61090e1c52118ca61090e077a10fc49110810826124836881eb03d452e4203878e298a0eeca5503ea1af439a41d790a62fb463c81c6818301c46468a57180229445f5875905ca03020e7cce107d61e420c4c74b093d05d61f58750828333a409ec3eb109904ee66681a28263297c2a58230825706fc52a4129891a11fc18541219b5236cc39d8dbb1bfa127470b866905b238a4715811b8b4a3824708411794c2004c00781b707f504561a0829a808b294c06280448227295429e817480bf296c2a5805e821f0e7c1c28914821b108c56f842882170f6c243820906d503f629e887281db0f741ec40d7873e2462068c47311ae05341d240cd8a9a13ca02dc1cf00b6295a01cca550a7a00e2060c8ef194632845298c010c3e0be205fce0910d502b61e18a5a813701a424d408f8d66295c41382b514a902160e38c7881030dec2e78467109d01f6152886080cf0a9c0334071991a12aa036c49f00d336cc6dd402b8b8a231a014ca5d1162118a013c40f0e1607ea00fc92f1231002652f847f0a96087c2e7801f14c600241cf839d0bae084c17a80a706d6297449380290626294a004ca5f0012119c5298385003e009c58c891b084e1062014c76702bd002652f837b08fe03b400484af0a9600ca013ca5f0b9e0b2c52b8a590a960d9400f8a6302be18942848a5d04960a1200fca5f06f6) (q (ReplayFast.packedGroup 6 0x16540428cd508b6099c3b584b314ae323416b8a611a16056c6d4849714ba22a432188271be6076c0a98235072a14f473884510a56185416881bf04961f2c3e481210e760be40158a5d14a222a452f87591be633346468a5717d6070c4618137107a328465183091282251c3d5828b076d04e66f98ccd17d6021466a845b04ce1dac25981db02a608d41ca83eb19c23a0452f8c8d05ae29747388a571a16056c0b68da90032055424b80650a520fb4128402794c2009c23f8a5b0a96295452e8a51027224ac2ce811c82731fbc4518854804f295452d811714c2009c2cd848707c209240df82e8804f296452f8a5b14ae294409c848d12ca1144013828f1805009e68580271d4a3a0452f8e3100d504e65288a5d004e296452f8a230a161f2c3e4819a820333341f68243120901ae7388df3199a2fac0428cd508b6099c3b584b303b6054c52b8a5519c233a46468c7905ae04f411a839514ba16946d982850cca1c741f58a5102b61cec6fe888704f21e7c7498e9500d6143c4d989b50dd61e841c488c30c6d009e52b8a551a16298452c8a5f0a7a297452888a90c86009c4318965051e295452b8c8d17d631e416b8ea5199a021466a845b04ce1dac2598ce119d204f46f981db02a608d41ca8a5d1c12300c0ad8da9092e01940f183ed1c620b82013ca6114aa296452b8c8d17d631e416b8ea5199a021466a845b04ce1dac2598d0b19c233a409e8df303b6054c11a839514ba22a4528864312563a0452f853d02f20a2c09c8137104e36cc14287fd1b3e369c0c687490e8a04040d987cb0fce009c41e84c50d6e1b54364820103de0b7c15041b39b7638240f1882714ba0a2c6858a550a7a05e46f98e7114a2142c08185db0d9e2884501880104da07c444c8641120a09ec6fe82f91c220b640d986e507a209bc149418d94ae209c09b892b1152189419b87cb0f920d2c207883d1096063436a82fd03a2074c448428f826e0d2c312413994aa295c52d8c8d17d631e416b8ea5199a021466a845b04ce1dac2598d0b19c233a409e8df303b6054c11a839514ba38247388c0302b636a424b806503c6367c1f682f905b2070c6d98138828700740a188c2848700840ae8242851727f42f2415982b20e22131cccd117a008400c80ad0582098a09ccc8d0272295a0c4c3970312008400c82c11099043e5f5810f14a103466468a5717d6295463c82d701a1042633286eb0e3a0b3a036cccd17d62944482819302ba04241c4814d00d9098e0a682be84871e840e7419d97d60674528418d928e06341db423b89c2138c26b41b384860a3c11d88bd199a1c1444d82ab0365095e3a1809a842b39c4740879f03720bac33a81d905a607042af870d1cea297c14582150dd5086e66680210032057416087a1043504e645e8021003205743d082c11186305c60a814d02721fda0b6c45b04ce02143b5890d07a63354674884d046a04243d18da9092e026c7408a5f1c1239c46468a5700ca078c170890504ae00740b686ff0de605fc13142e19d02297c7048e7105c1034663c80d0821f294c6008759021102ce08780b284c714a4131420f9806294c0d182cb182e30540a681390749070e7048dfd1c223a0452f8e71038618cc0dc867503b209040e0855f1d361c347498e951cea14444da817f041d0bc635e80c885c30be46fe8e110515094670482f903c60942167ce75059d0a2e38e879f037219d412881d91d263a541698511136a07040bf828a85bf295c39285b681230a9c04840d197d6294406888d685bb167c00184930f250826318879f05d618cc1738e110dd639dc104835704d1056e1f58ce1199a2fac52881cf0f460346379847301a2056c1c442cf841209a61068268859704f463c811285930d5c1e6412d8a7a05e42d6831902590af614581c0856f0e84164429f890a1daa112ce0907420892116cda705e60be412842258cc60a7a0efc1d90449012615b81c6805f007c11688a1005e251452d891f009208b452d8a55003e00bc4a288a1123e08c2024c321091a07ca017ca61003e08b44508a5314b6154c02a8a55005e08b452d8a55003e22843218230805f298c190890b07aa123452f85d10652077c0248339026200bc1d7894a83ff39c40ff429f8e3a0a7a116c22d057a1a3c00f422d845a296a13cc665110e0b6413c426983b209a2112c22504810b26332888704a10a3e0f1863305b2147c12141ff83fe1c342af818f051e090215eca610292297215bc73f07190abe0c782408547078c708871d03ce0a8a156ce1102aa234a050c24d0e7e0282151c6710f3e233214fc63104f10a3e1aa817d8cea05f41ab8e8085171bac2af8e750e190a060f18e110e3a078413cc6710f3e07640dc826984823a6c11242638c62094638e879f048719c40dc81d91d360b4c112c55f0381083e71282de841b0b84339420985c23a320bec17d0ce507fe0be8e8c83cf385c71541e39c2a199a0f0ce151c55076e23a85508017002c2a841d99d9e0b220ebcecf0c7d0706767838a83573b4416441979da218fa0c7ced10715060e04a850082ef078c0ed4035806a295200dc01b02ed02ce0598a5880e706c40394161859629720a5c2af14b904a6243812880af0db402b41498412298a060c0c114a50506455878c82270334106410f8292052a080c05b0a5903360e3846c818f) (ReplayFast.packedGroup 6 0x199438e8e8114be09e40ac82e50a5103f60a286f081f7298400183e081d30b1c13580f480d739c475281ff1c622122029ce091d02297c738805280d304f4530405385f237f43cf8153050100ce13381da804f2984528806b00663824013805314c601a42cd8beb08b6333413380850ed6342c48683d31ce2296c66a8c8d14aa31e471881790a7a1bd407e82d7125e03a46d983ad01f633841f5824904060cbc674881b0aea1e640ca86bd109a0e541428233083e05fc75281cf0e7637f400484dd02da0a8a07dc05302922972035ca610066296c529846718063824013805314c601a45f5845b199a099c042876b1a1624341e98e7119aa3234718806b14aa1bd467083eb0492080c0a485c5015233a406887a3032a37cc14c8db3075a31e44268da9072a1ff40a1873b024202fc6ff86330c6e0be473a851f1d4a07fa035c05302922972019ca57004e014c531806914a200cc0358a60806700cc530406b94b2209c034859b14aa0f241ff86c10dea03f452e8879116e03a41af80b90d86092c27f8319062204b2034caeb14c100ce034805314c6009c52d8a510a9624bc20c8427032a246c1c2800914a20ffc1cf859b14aa1bd4019899680d3298452f805314c6009c52b8a5107fe24bc43c887b00d201ac029814880d7297417788a114aa1bd40b981a7040623b447888e1032a17f40b480fb0ec101a6528802700a6298c1ff839f0bbe178c1248a530b36296c52b85db06320c4452a81790a7a1bd407e86f70eb603a402b80c903fa148c025857680a701ac029847f14c1014e0358a5b14ae014c5308a5914a2152c0948a550a7a01a43e587c901ed04a652c8a5114a621543f781290f961f243c5412994a621543f780090a96173c52c8a51043229540bc853d04760a5c16884a7073e1e9207bc78b026e0cd2034ca590aaa0d9c22984a7125e0cd42ce405394c2295c0138ccd17d6021466a8a5b08b6099c68583d30ed62434035818d000629546468c7905ae014a019c4df0065014e63c854b11461694528893706ae342c52c8e71199a2fac718868f009e246c2ce8c03041e3a946d983ad03ca0d943fe815b04ae36a439d806901ee14f40bc88a3120e0ae40298205099219fc26b836311be04a42fe40f79d0604c413c867b14b229441ff892f116a29541cf81e501ee093c1ae85db099a04b20c6ca5914a206343e587c9033506360358a5b14ae29842a58a5d0b5a294452a81790a7a03dc1ff85db083e0c6406f86bc80d701ac530417f94a224dc34386e302a105b638883990eb60c642624145863207c2094c5ad0a7a05e4094873d09a203a40a241599ce2221c31b879f0dd606e473a86750e1a077a0a9ce1103723a4c74a86750a2226d40ec817f057a0902035ca5714b229540bc8a51125e102452f806b026e209c088834b071e0ad436788c1057209b448d8641028e201a035c027000632345f58a5718f20b5c52a8a511c623a0452f83eb08b6333413380850ed6342c48683d31ce23354601820f046a01ac7048ea51b661ff412b8ce102b636a439d806905f2078c16c879f037219d40ec82410382157c74d870d1d263a5473a89b3136a143c49480be828f02541f4818280d7295c0138a5914aa14f40018a51125e38c47408a5f1a160ffc45a8ea510f6079415485db057204a4102831900a60d3c074806b028b295429e817901ee030c178413d8a9620ba09cc28504360e5a084c40514c501966d386311b761e7c48289010211013e0a381450b45009e013804f068a295c52d8a61009e009c5288a55125e11fc2a5813914a60e442ce811c809f29841768a61004e013c243831a809f2fac22d8ccd04ce02143b58d0b121a0f4c5288a61004e33546468a5700ca31e416b8ce119d204f411a868f14aa38c407b853d02f23a0468585ad1ce2054c18c80d50186013c4648d9f1b4e36cc24b809b1b76040424e8ea504a1054e52c88270c2a176c3a287470f960cd42d1413981ee14f40bc8a59104e16b422884d10c2a145c1b083190a7a05e412585870452013c163406598062fac22d8ccd04ce02143b58d0b121a0f4c0138cd5191a295c52a8c7905ae083c11a81391bea0e54718815b1b520194752815914a2298452c8a5f02a6123445a8129063e1f2c2d141599c120e840f18631042a38441f68dfc82a729647188beb08b63334133876b1a1624341e98235072a323463c82d714c2009c52a80f71d02294452d8e7114ae11446cf892f1b4e09742048ea50dce1af4102808b02b603541f683190e7a37f43e4834b056e103c1818635033e0f4209cca5714aa298429e8a51004e29640a988a3126e079409485db063204e20a9ca5514a2295c53080271d4a2fac22d8ccd04ce02143b58d0b121a0f4c66a8c8d18f20b5c107823501ee14f40bc8e8114b216b47388d9f126e369c24b809b1c6222a46d981e51b76176c18c810101aa030c116804f119104e60bc85ad09a20fe406a402794c20bb4013410f999a2fac52888bd04c60574115866d0fa101b66d38db31b7601b2015c1590fed009e52e8a6114b6294452a802708fe152c26a839f0239009e52c8a5d14a2009c529880f14a233345f583eb004e300463c8a530eb2044c670810f0b2a29545308ea50056121c71881388057295452d81171d4a0fac0138c0117d6333463c8a5114a61d640898ce1021e)))) (q (q (ReplayFast.packedGroup 6 0x294c600819d14aa1d64347821d094236cc704801f096633a41d08ccd092a0fac0c383950b2a198c6d3825d0c621e7c175807b1d0219c463c8e8114ba0e846708df5000a367c5f583270ae621144928e9b03ae09040e0853f006a39dc17380530c6501ee528800514c62964347892f0116256c0488a5d14ae007c52d80b700f5024653188a903ca01d2045c00914b501f650089bb064501ee0bc80d90122034a03ccb250bc101b617c879f108a01b2039c79f00db0bac4928268809f0ec41da852e800b296c52a804f000a296421b8a5100da295c00f83ff073e08c2036c85311761efc03d404f94ba10ac53040378f822944402892f0812048c2d7400594b6013c5308003000a0da46f98d9f1a162fac22d8ccd04ce0d3448683eb19c200dc0428cd519d221340398c0314a600cc16d8495072a38c42f185df1d4a295403e8e8100d900de0278a61000600da039cbeb08b633340198d9f009e298468582db04ce0d344868495000600141b48df3072a01cc1f58ce114a224bc71885e30bbe2bac7528a5500f2013c5308003006d01e652b808519aa33a4426808b14b229444978003047a0cdc02d874503521e2c3ef81790a7a19fc03c408b980201b47408a6106a6152c25881090b3a0d72002c02700e6215c528804f14c224bc2f185df15d6000c52a880f11420bbc529838506d223840b084a30b62025433f81af065e23dc0cd83e50836015c111800503e901ce0278a610006052452e406d97d6116c66682670ed624341798da7092e36cc01380d100da1e8c039407d80c206041a9805e80e737f417c82c900e501ee0a788a70f1501e6364815080e73824708879f05d619c42cd81ab0482063c2af8e9b124a1bac70e8e1f0e0a11143cf82eb0ce206ac120818f0abe3a6c49280bf02f2028c45e406f8742221a032cd0b01e9014e0878d0a809f013c0cc8a60809f29845288a59125e2954013805300b6013c52e84a5115202540f2873d0df5014e52a805314ba13f41cf823680a710ac530404f88562982026ca5114a61d646008beb19aa02840604047999a0b2a01aca5f1d0211c412d4027808e298c01a85c114a229542408a5b004e298c2cd8a6103e620e403e402b9b66367c0378da71b76300c6668beb032600ac0a68472808f009c5288a5b006a011c026402b999a2fac0e38cd519d2367c52d8a5101ea2414239815d0055013645487a5073e298423f81f2808f29740298e311b3e013c00c8df514ba00d41ab8db31ce22fac22d8ccd0066099c5308ea5008e1a3c7048d0b009a0b6c66a876b0cbe24341ca8064808f00d4013804714a501961d08ce107d60b74674884d00c9013e52e804f00a70524530404f804e29740278a51125e296c34780350b5a01e452a821d02f231e41d0837b1c1238c46fa8beb08b633340198d9f1a160b6c133804d0ed624341d6839519aa0d5c6d98e7114c23a940298073025a06ec23f81b1069e14f400381cb01ae13dc10b87ef03460e1404b807b00ca04642e4812e80f312bc530847f037901961428064809f29440278a6314a6297401a8a5b004e2954029ca6108fe119c2d68997000e01e43f7861c809f2984013803514a6062c0278027006a294c52883ff073e0a22027c09d14b501365f581c718f100d60138a5b009a00d401bca630b3629845758165065e175c0f9403594aa013453080031d4a294404589371b3e00d452f8db314b6009c7388beb08b6333401982671c62203c01b88a9128e250426a84090c86013c1308ce1069a0a2c1f5865b14b207940838c790a16342c50181c7121a33541d6848319d221346d3825705e636ec38e8053004e030c46583190d9e1b1416140539be6062402989050a921d741db8380811700d43478a51125e38c452a8df514ba367c7408a5f1b66296c0138e7117d6116c666803304ce2984752812d0a7a06c463c81c719aa1dac32d8d0b121a0eb4241839501860c642628ce119d2062404582250c8207b2061c1650b5a05e414881b10a7a296c2a980df03e207ac06188d90bae05dc42f408b94a238c4347892f044a13142b5404d809a022c1248a628117009c52d80e914a2022c52a40e994ba16b40138a5502f2013452d8a6107520a441ce84cc809b01340cc8a60809b29840138a5514a200d452c8a5b0116009c52d8a51125e0132045c3a9073e1352026ca5d0b5a14f40bc83a9022e0e7c2eb898b011623dc2c3831901d202dc026833681eb36cc1628619032503ae708801911a5028e056812f05761cda01ac027006a298c52a8a510b3609242e28a6100fb298c2438007084e0dc2037cccd180601561268cd519d20aac4264035804e295401a81b114c100f61b7811e806b2954530853d14b6009c2a98a5902f204a46cf8a530672015452f8beb14a238c449784671a1600d4454864303ca040c1fb895101d603f401e8df30d260b1c4658991027e0b0a01aca6102ca14f40bc8a530672296c02a8a5d1bea16b414880eb073a175c26682b30146022c037809100fa049407a803481d7296c6708ccd180631e41268cd519d236cc22d8267069a12cc241818907d621346d38dbb0066196c24a825714c214f42a98ea5043a294c19c805507ee254401e80eb0e0a053416a8187039e064c6fe8120825b29840d880fa825309242cd802714b62984001848702ca099417441219ce2) (q (ReplayFast.packedGroup 6 0x295c027874500361efc2078747003a249c1298916803b296400d87c10292297200dca59005e295c0278c7914aa1d143a3874900a202a42e28e090e46342c52d846702f60eac243800907c214f407d81b50bbe178c52e8df3014e214c7188253090a2fb46d9806318060a0c00d890d075a019c2b382f502de059c14388f91d0208bc03e892d1ce2087c26b871d01ca007414286310f3e00d40dc817d005609040c780331d2a26d411388d31b3e1862033ca5501f6121c1014063924e255448d86d10c35013e02780a480a329640178a5714aa014452e89271142121c29e80630e8a019c1cf840f0d4e129c30d80591236237c19d406780a229744508927122d018e02780a480a31714124810a809f29640178a570682209c52d8063009e295429e806314ba121c450892700ce01e403d88e10b99013e03085c50152119c02887330d42012c2248115016a01b41f382f5095a02c4057822314b200bc52b85c5022a01b4213882706821ccc52a853d022e159c03e84d70986013c086407d94ba249c35d840f122d01ee52d80510b8a121c0318a5d114204d41b1884b030a1a84224807b015e088c434814b0ea607ea03dc1850d420bd40e287af0c4616c44ce407994ba29643e080031446282c4fc86430ea60c24208811c80c7296c028806280e7045c46240638fc6018a035c5e30a9e11ba033c00914b500ee12e86190c62234c3cf8e110dd600ea014c02900cd00ee1758925041a00ac019818f0481007652c802f191a294c3918c031a1600ec00e80c70465019e30c8e0900cd00d6708803508e201aa028ca59005e295c02880c50561019e033815700e501d64728e0880e738246f98a5d0c620784075877680db038444440679be6097430c8df314ba18c40f082ad08d1019629e817905f60d3a02ac0f30765014e443811b03cd01361bb81048093172c35e816a806f00cc01b80490e0100d670881e70f3e0bac375820d124a00d2024c2c91ce1002e103800a806b00cc01a82ae808f333416540379d3a0c5201ace9b032d00ce74d831480573a940d540279d4a076200fc39503c5006e0668220800f008c00d400594c2001c1248004800f009c002824b14a2298c00f88b50ab20c1c52b800714a9007e00f8a63004e29442ac401f804e295c00f8a58805338241d08630804f009c53182490009009e52d8a51125e01540138005049600ac01988a910ae296404480350496092450388a90fd6014c0598a5f0ba20504014837b0ddd00d6529824911521fac52f8081006d00ce52c8027005600d452f8ea508e23a0402a8a5d074238246fa8beb08b633340198d9f1a160b6c1338a51000a092c2ed8c79038e1dac4868495072a198c6d9848319aa295418c8a610492091c56183eb19c233a40c4884d0c62369c6dd8e3100e6211429e87e31322040448286bd05ae02b43528c8c806b015453080350102297201aca5114a61d64600802b125e2fac22d8ccd0066099c002824b1b3e296409b808f14aa31e402681cb0226088432d8ea51a16176c2298047121a36cc4008335092a1674718891b0492251c02480050496009c0298d9f0906369c04d80551c1237d412e81e31b76294403e8a5d074200ac50d8ce102b6040444c88bd1bfa019401a404994be152c417402b94c2009c01588a914ae0014125855314aa06c403380750fd612342ea402b94c2015452e83a11c1237d46cf8beb08b63334019826714ae323c024876b0cb6342c4868495072a198c0138cd5000a154c3598a5518f2087416b813b1b4e09743188e310056019e12a82590afa15fc108406584123a02015cea5043a073c12382450ae6175c422802b03763a0202aca51125e009c002824b0492298c45a805311e2246a029ca6300f2179a002c00514c100d62418e091bea0e5409c82f30c622114015c2c900e500160158027000a298c52c8a51006a1f04429402b806a294452c800514c600ac3e08852805729440028a59005600de4978a6314ba129427e80910cfe258c207402b94b6367c5f5845b199a00cc133834d0cb60fac6708e31006e295401a80050056014c015800514c6294449788b5123623c403c882880a7382404083a114be3a0423883051d4a37d46d98d0b0bb6243463c8319092a120c0e384bf072a33543318ce9109a06246d386311b7601cc2d6884500ce0a52015ca5114b2001453180371b3e2fac22d8ccd0066099c1a6865b19c224bc71880350f961f240f280f70e62066c1c88db3180637d47048a5f1d0211c47528d0b121a31e424a848300aa00ac1ca8da705e601b201bc03514a229645298137000a298c49784090696014c0028a6314b2294401a8137125e10240328111000a298c52c8a51006a00dc09b892f08120d2c4ad8a55104e1b3c04788c112361aa406a82730bb61aac0a340658012296a029ca5d094a19fc1464035800a298c52c8a5114ae00d401387c1003e22d4183800714a900d6528800514c62964497808b12b6024452e805314ae007c01a85bb14aa087470483a11bea367c5f5845b191e012423b81db053e196c6668cd5096612541ca866319c233a41f58e8108e238c463c82d711ae165412e86311d4a01cc422806480a7298c45a81e5070d00d66cf8beb08b6295c647804908ee076c14f865b19c2001452c8a51125e298c045895b012237d452e84711c62) (ReplayFast.packedGroup 6 0x119c52e87e302f20c5c2d6809301a21334004806304fa001c009848b036e0a9c01281fd002a00f40274041800a29742d68093003a295c530882714aa015c300805d14b6001406880090fb6011200ec06914ba249c00d8a61008200e452d800514aa032c00e8165026607cc39a8219091203540fa4069800a007404985ad01a22952025c04b124e00e2032c005011a0b34068824b0189012600284cd0802021c02481f480c700140fa80ed0e1d005e00b807e8083005c0204061802e020202fc01700f6298a02ec01700e5016600b8058807b005c01e4057802e02da029c0170169014600b80b2809f005c171404b802e0c12023c0171301011600b81028087005c051403b802e027a01cc01703ca298a01bc017013900d600b809a8063005c285402d802e025a010c0170121006e00b808e8033022c00bc01714ba03045304017800a298452d801714ae154c243801b0b36032c01a8a550e6a2a040bc802d0a7a07c402e815f03e614c441c839b01a60a7401d81f706de010a00bc01714ba03045304017802e030453040178036333401883c91806115c1338a5b00721dac5298db314aa367c7188df3002e1e7c00c8d0b121a120c1cb805311a600ac30c4017802e37cc00d8ccd00620f24601845704ce076c6cf8a5b0ed6196c5298db314aa0064685865f121a0fd400f40179c620e4c01880171d0200141e48a5314aa298452d817b006e00840188a5b14aa342c00d8df30792300c01c8a531b66367c666801911a600ac30c40218062169471886eb000a006c0168a61090e166c0328857124e228470880bf049203441f280950fc20a74251896b12e2064403a88e30c15005e01883c914c2296c0028a53114229542498353010602a404480168033006c124806510ae249c4508005062e008400c8099009e0b1c2d8808d08f223fc0d2401780be09240328011002e0f940528613017900de4928675006e000a018c03114b100ee52a869300d900e663c824c8063011400d8ccd0062300422b826714c2342c243859b124e296c6d980c300720f940574039809637cc685801b199a115c133876b121a295429e8179000a00b418b80650592166c7048e3103ba1af412a8171061e00d401c8051017602b46cf80ef113a2fb460a892d008e01a401d839f1d020dfc053404b800a006c52a802d089a018a022ca6101822972018ca610062030452e404381ae0cc407984db0a2614642f8403194c2006c05c85df090e12c452d806b00c2166c05782490142001422784670086020c0328857124e0654321806f008a07f40fa804b00621a6402b827f07ee148c23e406f94c2296c03580a90b8a006c1248467000a0dbc063842301e2110421f832d0bfa151c06640438036001452a806f14aa00140418a6114b601e41cf839b0bae190c35e8223114e22ac021407994c2001452a808314b636cc124806900c21af2037c07914b901a600d80b10bbe178c52a8005047237cc069831718f21dd4666826703b614f40bc8d0b00ca0b242cd8e091c62014447c80bb1b3e2fb411780ad05b6021432f80690ed624b4740890d005600ea032c01b000a29540168a61090e0192029c05300de297202ac0550781035e06e80e306610356123899a81a7023449e40d182f20c5c40187a68133008400c8458803f007c4128098819b025413b40c788c210e4086406594aa0c5c03280bf07ca077203cc5ad063900ae6708174804f01e400d83ee8007000c015802680db01b452a407394b201cc53140c58b360ae4531406b867a01aa03cc0790009030e3b583d309dd000e12081c10006063a020c04114c500ee001803a8057000c015403d807a298a060c003029102fe00182028173000c17640b784ea298a05ac3c514c502ce0fc8a628163000c0cc40af800606ba053c0030879029600181c48147224c53140a180061f0a04fc1e514c502763988a62813707545314097964e298a048c96514c5023e4548a628117256c531408192ce298a03fca630f9622c4081407194ae02140388bed1806027c19b40419152190a012c53d0082009401c83750d79000e0018a6080fb0e1448d40658b36121c0b88a55036e00560028a55062e0192001ca5b000600541f08a54802b01f4002801501061af452a407d94a6016c2e2848714b2000c18d83a314ba0f941f3812b039a07d452b82230c4a1f2c39840158006005400883e5091d01ee52c81e50c49006e00d800480f3006c14d4031848a2562012c1e90062009203bc501017101ce41385b9047d01b618b81b1096e039a033c53d02f2049c1a740638fc60772021c20b008600d202cc5b304e216c412585e080a3295401a80ff0df5013e52e87f7015a23f40d085fd0b6201fa00ec01d000900d652a853d068500be1b187e0805b166c225401d805e296200dca6114b200bc00d8a5714a6007401687bd0f7e103c028402d94b200743e0814914b9007652d8a59005e006c5298a57104e29540278927090e14f4031801d014a20cc15a860100a206a4207841f0d021f6c0d6401d8b8a007452c882714aa14f424383db006a10ac10980a51066014401681a9081e016430d83f3068d018e5298927128a228448d405188d601da027ca59005e006c52b8a5314b629742438599003a0f6c0d740358dce06fc039401d890e2964413800308a2145a00dca59005e))) (q (ReplayFast.packedGroup 4 0x184246801314aa05e407c800b0005003e007801103b9002e04a8a6114aa14f4003801b124e173401b80510076237c0c14003800e006c044800514b629846858015012a002452f80191ce212340098a5502f203e46f980651d0236cc18b853d1c62007466682070016001c00d8003000a296c5308015010e29540bc83170049000e4648021004601241ba8003000e002452f80610b62005c01b400389a2367c1b180db124e0b6c2fe81c90c56055432f834d121a120c1cb801f0e3a19c4001803303721e7c014802b00e2016c064402194c2001c00d800914be00642468a55124e07f403380390189005600280070012297c030801314aa03442d88017006d002652d8a6100120054003801b0c85005652a8a5b14c2152c23f811d105e295453081790a7a001c00d8015000a296c530854b003a295c1b2801314aa11fc0bc83170a7a001c00d802d007e018401089891306009c4138a53006a0a9427d825f00b216c40174035800a004c52a806514c20d4c52d854b08fe001c00d892700fa00e401b80c5040a0d3c0268054804f001c00d801d006a10740b18927122d0056493801514c2001c52d89270a96007452b83650036017a00aca53009600e443f82b500a608ec14b4013800e298452d80270011001e52d80050082294c5308a5502f6) (q (ReplayFast.packedGroup 2 0x10843bf80ab00ee294a005c013000e000c52a800914be0194530800b124e13340068005000e004c00d8a550012297c530800b124e13340fa899b00760312006c00514aa05e418b8a610a7a001c00d848b036e191c209804b007621fc033400b800a00340074003800a298400a8087001e001400a800914be) (ReplayFast.packedGroup 1 0xa59000a002452f8a5b14c2295429e8013000e006c00e8a570006002c0008489124e00ec022887f008e00c402180d10ba2033c06d80950112))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000400080060000040100004000000000000200480100004a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000400080060000040100004000000000000200480100004a0000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000400080060000040100004000000000000200480100004a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 58, 76, 87, 90, 101, 154, 172, 182, 205, 206, 219, 234, 250] 0x4000400080060000040100004000000000000200480100004a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j13.mp hpred)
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
    exact (j6.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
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
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
