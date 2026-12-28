import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fa3746d89d)) (.fork (leaf 0xd219c31847) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xb155b2b4)) (leaf 0x3705e0a013a2684a08c))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23dc798e7)) (.fork (leaf 0xfe1ec3986b) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1298a2)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d239c728a9)) (.fork (leaf 0xde19c2782f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xd159b244)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0xea1541a815)) (.fork (leaf 0x340580a012223846010) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x103e003fe)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d2394718a5)) (.fork (leaf 0xf61b435863) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x11e88c)) (leaf 0x1822844f821))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x7)) (.fork (leaf 0x19224444809) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xf8dea25a)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x2023c4778e9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x144681286))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x12689c)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xea1cc2a853)) (.fork (leaf 0x17627c4e89b) (leaf 0x1558fa))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x10fe18268)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 0 3 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 9 4 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(inc h 20 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 27 3 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ce394718c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0x13a844))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xb956b236)) (leaf 0x3785f0a013e2684701e))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xf05d9256)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xf61d439863) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xa212423809) (leaf 0xd85a9248)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x10a60d264)) (leaf 0x1b235462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ee3a473867)) (.fork (leaf 0xe21b43584d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x10ca17) (leaf 0x120890)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x12620c09803)) (.fork (leaf 0x10f18d) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xfedf63ea)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xf21dc39867) (leaf 0x14968b288))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xe3dc024e)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x1da394568a5)) (.fork (leaf 0x1422744a88d) (leaf 0x2b9))) (.fork (.fork (leaf 0x10218428821) (leaf 0x114e22442)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 2 5 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 18 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 11 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(pinD h 7 1 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 22 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 14 6 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ce19c31847) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xb5563234)) (leaf 0x1be27c4d81f))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1021f43d86d) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xecdd2254)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1021c437851) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xd4da2246)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1422741081d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x150870))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x107607262)) (leaf 0x1ba35469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1d61bc3584b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x11f88e)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x79072)) (.fork (leaf 0x19626c45883) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xb215422815) (leaf 0xfbdf03de)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ea3cc59873)) (.fork (leaf 0xfa1d439855) (leaf 0x146685508))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xe0dba24c)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x2023fc4087f)) (.fork (leaf 0x17627c4d88b) (leaf 0x15787e))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x111e1c436)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 1 4 (by decide))⟩,(up h 79 [77, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 17 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 10 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 24 7 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 21 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 13 7 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d639c718c3)) (.fork (leaf 0x1d21e434867) (leaf 0x13b846))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x11d80a)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x12622c41803) (leaf 0x159eac556))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xf45e1258)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1e61dc39853) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xd216424809) (leaf 0xdbdb035e)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xba15426845)) (.fork (leaf 0x1722644b889) (leaf 0x1538f6))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x10d613266)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xe21bc3382f) (leaf 0x13666527e))) (.fork (.fork (leaf 0xa611421803) (leaf 0xcd593242)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xba1340e80d)) (.fork (leaf 0x14224447889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x101dfc260)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xe65c5388)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1b235c6a8d3)) (leaf 0x17a2744681d)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x117e2826c)) (leaf 0x1b634c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 19 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 8 3 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 15 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 78 [70, 94, 14] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 29 5 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x1ce1dc34867) (leaf 0x11de34270))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0xb355f2bc)) (leaf 0x17e2844f88f))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x15069928c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xeadce252)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1d239464869)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x107145) (leaf 0xd2d9e33a)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xba16c0e81b)) (.fork (leaf 0x1a626c49883) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x105e04262)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ea394628a5)) (.fork (leaf 0x1d61b43584b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xc3d802fe)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x5702e)) (.fork (leaf 0x11e23445883) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xea15429845) (leaf 0xfadee25c)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x145683504))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xdfdb824c)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xf61cc35863)) (.fork (leaf 0x1762744d88b) (leaf 0x15687c))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x110e1a432)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(prev h 0 7 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 16 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(prev h 9 7 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 5 5 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 21 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 13 5 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 27 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1d6394718a3)) (.fork (leaf 0xe21a433849) (leaf 0x125643484))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xbc5712e0)) (leaf 0x3785f0a013e2684b08e))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x2023f47a8dd)) (.fork (leaf 0x2022043c861) (leaf 0x149862))) (.fork (.fork (leaf 0xc214426811) (leaf 0xf25dd256)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1e61d439853) (leaf 0x142854))) (.fork (.fork (leaf 0xb212422809) (leaf 0x12581a)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1528f4))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1338b6)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1da1b43584d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xcb58f240)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1322240c809)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xffdf83ee)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xfe1dc39837) (leaf 0x1458da))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x128820)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x17a2844e81d) (leaf 0x63e))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1368bc)) (leaf 0x1ba36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(prev h 3 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 18 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 12 0 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 7 6 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 22 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(finish h)⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x2023846e8d9)) (.fork (leaf 0x1ce19c23827) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x11b806)) (leaf 0x17e27c4781f))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xc214427811) (leaf 0xee5d53a8)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1d638c6586b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x141852))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xd65a5348)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x7e0dc17827)) (.fork (leaf 0x1aa2d44e895) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x10960b264)) (leaf 0x1ba3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1d61ac3182b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xc758730c)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x640a813024043084)) (.fork (leaf 0x15a2744688b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12f82e)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1e638c59873)) (.fork (leaf 0xf21d42a835) (leaf 0x148689288))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xe2dbe24e)) (leaf 0x1722dc59837))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1422744d895) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x10aa13) (leaf 0x113e2043e)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 17 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(prev h 10 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 25 4 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 6 5 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 14 4 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x2d03a03c0700d219832048) (leaf 0x12964b276))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xc05792f0)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x2023c470881)) (.fork (leaf 0x18624c41803) (leaf 0x14a864))) (.fork (.fork (leaf 0xe615429813) (leaf 0x12d8aa)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1e61ec39833) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xdcdb2362)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xda1ac2684b)) (.fork (leaf 0x1b22844c889) (leaf 0x1548f8))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x10e615266)) (leaf 0x1ee37c6c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xcf597242)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16224446889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x102dfe3fa)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1021e42c839) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xe75c738c)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1da3ac728e3)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x107163) (leaf 0x1378be)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 52 [51, 50, 56, 60, 36, 116] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 4 5 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 8 7 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 15 6 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(bitC h 48 0 3 (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1ce1a433863) (leaf 0x138840))) (.fork (.fork (leaf 0x720dc13817) (leaf 0xb255d2b8)) (leaf 0x1be2844f89b))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23dc738d7)) (.fork (leaf 0xfe1ec3585b) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe9dcc252)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e23a472869)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1408d0))) (.fork (.fork (leaf 0x102145) (leaf 0xd1d9c336)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x13e25c0f817)) (.fork (leaf 0x16625449883) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x1318b2)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1d61b435863) (leaf 0x12c651278))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xc357f23c)) (leaf 0x1822844e899))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x4e01c)) (.fork (leaf 0x19226444809) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x12e82c)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x2023c4748b1)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x144e82502))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xdf5b724c)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x20238440861)) (.fork (leaf 0x13e2744d81b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x110619430)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(prev h 0 5 (by decide))⟩,(up h 79 [80, 77, 111] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 16 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 9 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 5 4 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 13 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 27 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xba56d236)) (leaf 0x3785009f1342584701e))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x10ea1b)) (.fork (leaf 0x2022043e861) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe214426849) (leaf 0xf15db256)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xea1cc31853) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd95ab248)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x720dc1a833)) (.fork (leaf 0x16e27c4b893) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x10ae0e264)) (leaf 0x1ba35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1de39c71867)) (.fork (leaf 0xfa1b43582d) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xca58d240)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x18620c21803)) (.fork (leaf 0x13e2444788b) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xff5f73ec)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xf21dc33837) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe45c124e)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1422744681d) (leaf 0x2bd))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x115623444)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 2 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 18 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 11 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 7 4 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 22 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 14 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ce1bc33847) (leaf 0x1398c2))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xb6565234)) (leaf 0x17e27c4b81f))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe214427849) (leaf 0xeddd4254)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1021c434851) (leaf 0x13be70280))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xd5da4246)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x7a0d416825)) (.fork (leaf 0x1aa2744c895) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1328b4)) (leaf 0x1aa34c62855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1d61ec35863) (leaf 0x13065927a))) (.fork (.fork (leaf 0x10213d) (leaf 0xc6d8623e)) (leaf 0x16629c51883))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x610a212422843084)) (.fork (leaf 0x13a2444688b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xfcdf225c)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1ee3cc59873)) (.fork (leaf 0xea1cc2a835) (leaf 0x1448d8))) (.fork (.fork (leaf 0xba14426845) (leaf 0x12781e)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ba3544e895)) (.fork (leaf 0x1b62ec4d893) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x11361f26a)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 1 6 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 17 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 10 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(inc h 6 4 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 21 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d639c71863)) (.fork (leaf 0x1d21a433829) (leaf 0x128649276))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xbf57723a)) (leaf 0x1822844f899))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x2023f470881)) (.fork (leaf 0x18622c41803) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xf55e3258)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1e61ec39863) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xdc5b1360)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xa213c2684b)) (.fork (leaf 0x1b22644a889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x10de14266)) (leaf 0x1be3646b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xde1ac3384f) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xce595242)) (leaf 0x34c3985b0ae15029c43026))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xda1341680d)) (.fork (leaf 0x1a224447889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x1025fd3f8)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1021e43a869) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xe6dc638a)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0x118e2a26c)) (leaf 0x1b632c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 4 3 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 19 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 12 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 26 6 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 8 5 (by decide))⟩,(low h 83 [84, 87, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 15 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(inc h 29 7 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xee19c31847) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0xb4561234)) (leaf 0x13e26c4b88f))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x104a07) (leaf 0x14785e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12a824)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1de3b4758cb)) (.fork (leaf 0x10a16f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x123896)) (leaf 0x1da2f45688d))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1aa2644a893) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x106605262)) (leaf 0x1ba354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1d61bc35863) (leaf 0x13d84a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xc4d82302)) (leaf 0x1c22844e891))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x6a054)) (.fork (leaf 0x19623445883) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xfb5ef3dc)) (leaf 0x388350660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ea3cc698b3)) (.fork (leaf 0xf21d439855) (leaf 0x145e84506))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xe05b924c)) (leaf 0x1ea2d459895))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023e440879)) (.fork (leaf 0x1762744d81b) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x11161b434)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 1 2 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 24 5 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 5 7 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 21 4 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 13 6 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21a433849) (leaf 0x126645274))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xbd5732e4)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x20220438841) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x12c8a8)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da3ac728ad)) (.fork (leaf 0xee1cc31853) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xb214424809) (leaf 0xdb5af24a)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ae27c4b817) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x10ce12266)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1de39c63867)) (.fork (leaf 0xfa1b42682d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x121812)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x19222424809)) (.fork (leaf 0x11018f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x130830)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ee1dc39837) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe5dc4250)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ea3946a8c5)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x11762726c)) (leaf 0x1ba36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(prev h 3 6 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 26 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 15 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d639c728e3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xb8569236)) (leaf 0x3785f09f1342584701e))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe214427811) (leaf 0x12b826)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xee1d439863) (leaf 0x13d673282))) (.fork (.fork (leaf 0x104147) (leaf 0x124898)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xee19c1b827)) (.fork (leaf 0x1ae2644b893) (leaf 0x1518f2))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x109e0c264)) (leaf 0x1ba3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1d61ac2582b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xc8589310)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15a2744680d) (leaf 0x14c868))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xfe5f525e)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xe35bf24e)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x13a26c4681d) (leaf 0x2b5))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x114621440)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 2 3 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 25 5 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 6 7 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 22 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 14 5 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1e63ac71863)) (.fork (leaf 0x10a169) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xc157b2f4)) (leaf 0x1c22844f891))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x5)) (.fork (leaf 0x13224444809) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf7de825a)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1101ef)) (.fork (leaf 0x1e61cc31833) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xb613425843) (leaf 0xdd5b3364)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xf61ac2d84b)) (.fork (leaf 0x13e2744d893) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x134838)) (leaf 0x1be35c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f23a4738e5)) (.fork (leaf 0xde1ac2782f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x122894)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x7a0d40e815)) (.fork (leaf 0x16228448889) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1035ff3fc)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0xfa1ec3985b) (leaf 0x14685c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe7dc838e)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1de3ac738e3)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x11ae2e26e)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 4 7 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 20 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 12 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 15 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c23746a89d)) (.fork (leaf 0xd219c31827) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xb1d5c2b6)) (leaf 0x14227c4d897))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f23dc798d7)) (.fork (leaf 0xfe1ec3985b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe95cb252)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d239c72869)) (.fork (leaf 0x1de1bc3384f) (leaf 0x140850))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xd1d9c244)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x7e0dc0f817)) (.fork (leaf 0x12e25449883) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x131832)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xda1ac3182b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xc2d7e23c)) (leaf 0x1c22844f821))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x87)) (.fork (leaf 0x15226444809) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x101153) (leaf 0xf95eb25a)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x2023c4778b1)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x144e82286))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xdedb624c)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xf61cc2d853)) (.fork (leaf 0x1b627c4e89b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x110619268)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(prev h 0 4 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 16 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(inc h 9 5 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 5 3 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 20 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 13 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 27 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ce394718a3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xb9d6c236)) (leaf 0x3785f0a013e2684b01e))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x2022043f861) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xc214426849) (leaf 0xf0dda256)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13e675282))) (.fork (.fork (leaf 0xb212423809) (leaf 0xd8daa248)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1622b41882d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x10a60d418)) (leaf 0x1ea3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d239c63867)) (.fork (leaf 0xfa1b43584d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xc9d8c240)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x14620c11803)) (.fork (leaf 0x11718d) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xff5f725e)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xf21dc39837) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe3dc037e)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x2bb))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x11562326a)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 2 6 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 18 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 11 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 25 6 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 7 3 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 22 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 14 6 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ce1dc37867) (leaf 0x139842))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xb5d64234)) (leaf 0x17e27c4b88f))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1021f43a83d) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xc214427849) (leaf 0xed5d3254)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1021c436869) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xd55a3246)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x14227c1081f)) (.fork (leaf 0x16a2744c895) (leaf 0x1508f0))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x10760740c)) (leaf 0x1aa34c62895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xf61ac3182b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0xc658523e)) (leaf 0x16629451883))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x2102202402803004)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xfc5f13e0)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ee3cc718b3)) (.fork (leaf 0xfa1d439835) (leaf 0x144858))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xe0dba372)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1578fe))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x13583a)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 1 5 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 17 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 10 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(prev h 24 7 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(inc h 6 3 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 21 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 13 7 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d639c718a3)) (.fork (leaf 0x1d21a433849) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x11d88a)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x2023fc70881)) (.fork (leaf 0x14622c41803) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xb615429813) (leaf 0xf4de2258)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1da3945686d)) (.fork (leaf 0xf61cc31833) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xdc5b124a)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xde19c27847)) (.fork (leaf 0x1b22644b889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x10d613424)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xe21bc2782f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xc611421803) (leaf 0xcdd94242)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x13a2340e80d)) (.fork (leaf 0x16224447889) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1025fd260)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ea3cc72875)) (.fork (leaf 0x106a0b) (leaf 0x14c691520))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xe6dc6250)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x11862926c)) (leaf 0x1b634c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 19 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 8 4 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 15 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 29 6 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x10f1dd)) (.fork (leaf 0x1ce1bc33863) (leaf 0x11e635270))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x11a804)) (leaf 0x1be2fc5089f))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x102a03) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xeb5cf252)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1d239454869)) (.fork (leaf 0x108a0f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x10c145) (leaf 0x123816)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x105e04406)) (leaf 0x1e635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1d61b43582b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xc4581300)) (leaf 0x1822844e891))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x6704e)) (.fork (leaf 0x13623445883) (leaf 0x14b866))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xfb5ef25c)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1ee3d479873)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x145e84286))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xdfdb836e)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x2023c440871)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1568fc))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x11161b268)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 16 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(pinD h 10 0 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(prev h 5 6 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 21 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 13 5 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 27 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1d21c434867) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1721041c837) (leaf 0xbcd722e2)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x20220438861) (leaf 0x1498e2))) (.fork (.fork (leaf 0xe214426811) (leaf 0x12c828)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1428d4))) (.fork (.fork (leaf 0xd212422809) (leaf 0x12589a)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1722d41c835)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x10c611266)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1de39c638a7)) (.fork (leaf 0xe21b42682d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x10210418821) (leaf 0xcbd9031e)) (leaf 0x1ca2b452825))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x15222414809)) (.fork (leaf 0x10d18f) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1005f93f0)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23d4798e5)) (.fork (leaf 0xee1cc33837) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1288a0)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ee3cc5b8b3)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x116e2626c)) (leaf 0x1ba36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 26 3 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(prev h 7 7 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 22 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xb7d68236)) (leaf 0x1be2fc4f81f))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x112a23)) (.fork (leaf 0x1021fc3d85f) (leaf 0x148860))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xeedd63aa)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xf61dc3a873) (leaf 0x1418d2))) (.fork (.fork (leaf 0x101147) (leaf 0x124818)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xde19c17827)) (.fork (leaf 0x1aa2744a815) (leaf 0x151872))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x10960b414)) (leaf 0x1ea3746c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1d61ec3582b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc7d8830e)) (leaf 0x16a2a4528a3))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15a2744888d) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12f8ae)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e634c59873)) (.fork (leaf 0xfa1d42a835) (leaf 0x148689510))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xe2dbe37a)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ba2744d88d) (leaf 0x2b3))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x11462126a)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 2 2 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 17 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(pinD h 11 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 25 4 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 6 6 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 14 4 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e63ac718a3)) (.fork (leaf 0x104169) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xc0d7a2f2)) (leaf 0x1822844f891))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x20238460881)) (.fork (leaf 0x18628c41803) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf75e725a)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1e61cc31853) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xdd5b324a)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xbe16c2784b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x10e615428)) (leaf 0x1ee3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e23a4738e5)) (.fork (leaf 0xfe1bc3582f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x122814)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0xde13c1780f)) (.fork (leaf 0x1a224446889) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x1035ff260)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1fa3d4728d5)) (.fork (leaf 0xfa1ec3986b) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe7dc8250)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea3cc728e3)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x10a163) (leaf 0x11a62d26e)) (leaf 0x1c23746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 4 6 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 20 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 26 7 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 15 7 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(bitC h 48 0 4 (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ba3544e85d)) (.fork (leaf 0xee1a433847) (leaf 0x1388c0))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0xb2d5e2ba)) (leaf 0x17e2844f897))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0xf61cc3585b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xea5cd252)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1f23a472869)) (.fork (leaf 0x1de1bc2782f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x103145) (leaf 0xd259d338)) (leaf 0x1622b45288d))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x4207c0e81b)) (.fork (leaf 0x16625c49883) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x105603262)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d2394628a5)) (.fork (leaf 0x1d61ec3686b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xc357f2fc)) (leaf 0x1c22844e899))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x5602c)) (.fork (leaf 0x1922a444809) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x12e8ac)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x145683286))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xdf5b736c)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xee1cc33863)) (.fork (leaf 0x1762744d893) (leaf 0x185703604))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x110e1a268)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(prev h 0 6 (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 16 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(prev h 9 6 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 5 4 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 13 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 27 5 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1d6394718c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x125643274))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xbbd702de)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x110a1f)) (.fork (leaf 0x2022043e841) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xf1ddc256)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1e61d439863) (leaf 0x13f677282))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd9dac248)) (leaf 0x3603c0600b115c2a048030))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ae27c4b893) (leaf 0x152874))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x10ae0e41a)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xda1ac2682d) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xcad8e240)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x12222408809)) (.fork (leaf 0x13e23c4580f) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xffdf825e)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xfe1dc39867) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe45c1380)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1ba2f45089d) (leaf 0x2bf))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x13683c)) (leaf 0x1be3746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(prev h 3 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 18 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 11 7 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 7 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 22 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 14 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1ce1dc33847) (leaf 0x12163b272))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xb6d66234)) (leaf 0x1be2fc4f88f))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1021fc3d877) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xee5d5254)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1021c434831) (leaf 0x13be704de))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xd5da4346)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x15a29416825)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x108e0a264)) (leaf 0x1ea35469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1d61ac3184b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xc758723e)) (leaf 0x1c62cc51883))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2402803004003004)) (.fork (leaf 0x15a2444688b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xfcdf23e2)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1e638c69873)) (.fork (leaf 0x1ea1d439835) (leaf 0x147e88288))) (.fork (.fork (leaf 0xda14426845) (leaf 0xe25bd24e)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1be35c4f897)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x10915f) (leaf 0x113e2026a)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 1 7 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 17 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 10 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 25 3 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 6 5 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 21 7 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 14 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e639c718a3)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xbfd782ee)) (leaf 0x1c22844f899))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2023e470881)) (.fork (leaf 0x14624c41803) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xe615429843) (leaf 0xf5de4258)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1e61ec39853) (leaf 0x14267d284))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xdcdb224a)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xba16c2684b)) (.fork (leaf 0x1722844c889) (leaf 0x154878))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x10de14426)) (leaf 0x1b235c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xde1ac3382f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xced96242)) (leaf 0x1111a7))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x14224446889) (leaf 0x168eca592))) (.fork (.fork (leaf 0x109159) (leaf 0x102dfe260)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1021e43a859) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xe75c7250)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1d239c728e3)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x13783e)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 4 4 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 19 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 12 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 8 6 (by decide))⟩,(bitC h 18 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 15 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ce1dc33863) (leaf 0x11f637270))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xb4d62234)) (leaf 0x13e26c4b81f))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x10817b) (leaf 0x1478de))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12a8a4)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1de3b47586b)) (.fork (leaf 0x1021c43786d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xce12423843) (leaf 0xd45a1246)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1aa2744a893) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x106e06262)) (leaf 0x1ea3746a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1d61ec3786b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x11f80e)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x73066)) (.fork (leaf 0x19623c45883) (leaf 0x160eba296))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xfbdf025c)) (leaf 0x1181c5)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ea3cc69873)) (.fork (leaf 0xf21d439835) (leaf 0x146685286))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xe05b9370)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023f44087d)) (.fork (leaf 0x17627c4d893) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x111e1c268)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 1 3 (by decide))⟩,(up h 79 [77, 75, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 10 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 24 6 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 21 5 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(prev h 13 6 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf21a433829) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xbdd742e6)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x2023fc778bf)) (.fork (leaf 0x20220430841) (leaf 0x159eac292))) (.fork (.fork (leaf 0xb615429843) (leaf 0xf3de0258)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1e61dc39863) (leaf 0x14167b284))) (.fork (.fork (leaf 0xd214424809) (leaf 0xdbdb024a)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x20230440841)) (.fork (leaf 0x1422644b889) (leaf 0x153876))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x10ce12422)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1da1b42682d) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x121892)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x12223c46889) (leaf 0x14d86a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1308b0)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xfe1dc33837) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe65c5250)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1ee39c6b8c7)) (leaf 0x17a2744a81d)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x11762744c)) (leaf 0x1be36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 3 7 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 19 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 26 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 15 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 29 4 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e639c728e3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12363f272))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xb8d6a236)) (leaf 0x3785f0a013e2584701e))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1021fc3785f) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x12b8a6)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13de74282))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd7da8248)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x620bc1682b)) (.fork (leaf 0x16e27c4c897) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x109e0c416)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1de3a473867)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x120810)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x11620c05803)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xfedf625e)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x108175) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xda17426845) (leaf 0xe35bf37c)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x2b7))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x114e2226a)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 2 4 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 11 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 25 5 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 22 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 14 5 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x13c848))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x11e80c)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x85)) (.fork (leaf 0x15224444809) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xf85e925a)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1121ef)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x143856))) (.fork (.fork (leaf 0xd613425843) (leaf 0x12681c)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xba16c2a853)) (.fork (leaf 0x13e2744d88b) (leaf 0x15587a))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1348b8)) (leaf 0x1ae34c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1d239c728c9)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13866927e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xd0d9a244)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x13a2540e815)) (.fork (leaf 0x1a228448889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x103e00260)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x129822)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xb0d5a2b2)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x11b62f26e)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 20 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 9 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 0 2 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25721a1c4c9134e12fa1a0c875129d0cb64a287190b8217e2193c9470e3203b64a3869301da1a42181c94b08ea0c0217bc5bd0b150bd6332812a85e3252c23e830085c313540e884c485b3135426242d3929211f40d542d19b6e050c6dc42bf93860e8215dc6c70d8a049a159c5df0bce188a158c9450e3217042fb41b1836225220d0c1a1055f1d644a740e981d204aa156c7c913ea1f0a115cbbd04562efa137c26f12990aae4a582a913660bfa154c30312950a9e2618950854b0aec15a8124854725240a8847702f904263e081090f8d0a860a8841a853f051410c42998eaa1f02145c7c913de1f1a0d5c1ab12910a264858950850717ec4a2427987ca09d627584be84e72034408895c84d71f3c135427186760cf4092426f821e1ebc135c7d3025509a62ff894484cf024c10742658ee61ddc09342638432267410a410f929a1eac08787ae84c30ccc197812484a30b040c8424f86720cdc092424d86120c3c09442479bb237a20c1c183183d09160c18c1c8487060c60d423f8306306211dc183182d03be0778b36845303bc59a421b81de2cca106c0ef1661082e0778b2e82b7056c594420982b62c9a103c15b164908160ad8b2283f3056c590415d82ba2c2a0fac15d161107ce0ae8b0683e3057458241ef82ba2c0a0f5c17f154907a60bf8aa283cf05fc55041e382fe2a7a0f0c0cf150505e60bc8a72838305e4538417b82f629920c0c17b14c5057e52a818102be291a0dfc1811485068e4a185688343250414c4193927a0a0a0c8c3ad0735062661887591865060e6098001182905f60d3894882cf2524027894a82cb251c34b89d30d29058653d8a7d0117166c045894c82bb2bfc0998b0082b72c7458f815382a625220accb0d132e2c3a077cb2b027a2cb2068c0ef15a9002e0058ae515aa055c005816302fe2b940688a95154a2adc0058ae7159a2afa0abcaa9131e2aaa068cad515162614546400b830603440bf8aa702c62a640be8a8902f229e40ad815902ba05840b281570016379c6f28a088017002c50b415782ae28920b2c165145d05860b08a3c82bb0574526415982b229720adc16714d503460bf8163019e05e40bd8abb157a2aac5528a95152e2a345428a7314ca06240af815b148a291c5208a3501a228ca0c4ca550c1a29420c1cad1157d06060c08a31025a28ca0c0c15b146905fe54d81351539058e067817d150d033e0bf818102c6057c0ad8a5714b229445228a47148228d40678a32830305ec533417f82f229d20bec17d02f6059c534417d82f229da0bdca5f000629820bcca6d025e29ba0b3c15902c6296a0acc15d02b2292a0aec16102ba28ea0b0c16502c228b20b2c16502ce37946f18a0682cf002c50a416582ae288a0b1c15902be29220acc15d02b228e20aec16102ba28aa0b0c16102c6378c6f08a0482c7002c509416182ae28820afc15902b628da0acc15d02b228a20aec15d02be37846ef8a0282bf002c508415d82ae287a0adc159144e056c0ae8ddd1bb627fa0aec00b1419056e0ab8a1a82b305640ad8ddf1bba28020adc00b141d056650e815792822862005c93d1415002600489d10015055600489cf0015050e00489cd0015050600489cb001504fe00489c50015001e00489af00150016002896d000d04f6002896b000d04d60028969000d000e0028967000d00060008965000504ce0008963000504be0008961000504b6000895f000504ae4a1893f12b104a64a0893d12ad049e49f894312a9049649e894112a5048e005893b0011048600589390011047e00589370011047600589350011046e48f800a8233231400541179186002a08ac769000d044e3b3800682231d94003410f8ec6001a086c761000d04263af8006820f1d7400341058eb6001a081c7410005040639e800281ff1cec00140fd8e72000a07dc735001503ce341800681e31a0400340ed8cfa001a075c653000503a62dc800681cf16bc00340e58b0a000a071c57d000d03862bd800681bf15e400340dd8aee001a06dc573000d03662b8800681af15bc00340d58a9e000a069c54d000503462a58002819f152400140cd800e151c00240cb800e151400240c9800e150c00240c7800e150400240c5800e14fc00240bb800e14f400240b9800614ec00040b7800614e400040b5800614dc00040b3800614d400040b1800614cc00040ad89ee0022055c493001102a62488008814f0ac400240a5855e0012051c2ad000902861558004813f0aa4002409d854e001204dc2a5000902661518004812f0a840024095853e0012044c2730001021e1388000810709bc000408184ce002203ec263001101ee0b3800480ef058c002407382c20012038c15d000901be0ad800480db0564002406b82ae0012034c15500090196093800080c7048c0004061815a001202fc0a900090176053800480b7029400240598146001202bc0a10009015604f800480a7027400240418136001201ec071000100ee0368000806f01a4000403580ca0012018c05d000900be02b80048053014c002402780520002012c0270001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x90e12184b11a2d090e1b18d24847f08fc2588d12847f0d8c690421b843608fc0c48c3c847f1314625421b897a3162106c20d0436062461d421b898a3122106c4bd18ad081e103820d031230e2106c4c5188d081e25e8c54840b08141038189186d081e2628c44840b12f462941838306081426f8c02840b135c60841f1848a07c426f8c0083e3135c60741e38486078c26f8bfe83c7135c60641c1847e070426f8bfc8383135c60541bf837e086c0ab8b15040d06fe59c8b3e83030604106820503e22c4a0c0cb39167905860f1849702c207040c081bf09b90fd62ae8944825f33fc1db8cfc812704bc04983f4826304cc0ba814b0261124e097858d0b1510564a388ad0cd61a5a1fdc21f027210541fd443d825a124a1bcc13306f10f5e21e8950879f05141eb43c790f621f41e783c685ef04bc17b44799216253c48882a084f309e44a8400988f200241e585050a41066e4a285f913aa09a20aac3b302aa118c27f85148333251c0cc89950335130e4a884c71386130a057c135015d15462638950897f12fc4a844c98992254220dc41b129d153e34c894686b30d644a6454d80021d0a2a5c141118d1526438894e8a8f21e44a7454590e6253a0a1c1431245150e002876a8a8321bc4a7453f90ee253a29ec1550a2914ee2fb89448a7317e44a24537826a16ea29ac7ad129909de00082768a671ebc4a64531826604c21abc35712990d6e1ad894c86bb0d744a6436186c225321f1c13f07c50d7e1af894c80eb04bc03a452f825a00aa0d6c1ad129114b620e894e884b10944a744238846253a210c421129d05a609e81688933050424c41a9835225220cfc19f128d019e0018066832b06544a3419d833a251a136c1330cb1001e003826c85fb0bf44a5452b8d1e251a294c697128d149e34889468a4b05544954305860a252a17dc2fb1295148e47289508a3f0024498451d91ba2542284c8e712a113064718950885b237c4a84429898225420f9c12f0b15079e004852082f710a4216895a82af07cc4a2815715e62ba43198aea82af14240f38ad5157e2b140ab817a8a37334c1da8cd48a331c641de4197832e251a28bc0bf017a0492289c9450e2616641414511929205d40a5817c89bb137452941e783ce2b72252c4a51b59143e2528daa8a13079c56f416182c229fa24bc497151d13de45a88a08907361c6c484f70906253a27cc94b052e12041ef44f79b0e22e46c444f599060c4464244f3977a1bc45df44e599a61f5466a44df97f21cc45fb446197962f345de8bbf176226b45d4441f8ba61bfa1d3c151084506be0d7894886870e7c4db83988643252c15b83cd08c10c063e887cd12b909d63ba877903d309d44a841e1843a085a0bfc3a707920e8a0b1c47d02de117a0aec34312a1056e1b687d512990566180894a8277107c4a740ef825a154a068c13b0cd6251a067cc8306423212005c15909be03bc0ad8179163605740f481e10016033c0b1817f15f62ba457e8aa9157e03445558aeb14fa17644a240d195062a5c0688aab15d6180c54640d1954a2a4c5518ab9159a034457041e183c22acc55f8ac883d32afc0f48acd15c6002c57e44df96722d0a0accb5716aa137c5a28159168d137e0bc8b17041208a40facb39168105e60fa84df03ce2b8c0bc81e9159d137e57c81e715ba2b5457b8aeb13262ba20f3c17915922afa0bdc15f155d05e60af81e11569057e0f384df09ca05e40bd84dd02bd13960b08a8089bf125c54844dd929625245288051149d135e6028007180d131661f8005188112f64a58c4d059e313a258cd0d102e343a254c4a91afa22cc6bf44a9928e35f42378d7e894b36a42288da6894337240aa8dca83d737440048dd283d3078455c81eb092e058c54a41e183d212840b081e08943125c549416182c225120c4c94b186630c40c48297129d127e0a381b5035d125e54585ad151912562ac85f6872b25141db83ad072a0a0a249c5bf0ab2154a248c6070505123e2de85bf024d10ae6ae842b1abd123642889ed10a5122e3d4894c891305241eb4469898a2542230c94b049a04a402282aa88bb2544485882f11b9115e4138829024d114e349894688a323cc26b895081cf188407384498c5a04aa220c1cd039e049221ec8ef103e239a21cc71d0496251a213c46108c6256a20cc5fd128910564c081fe880f251c0b783fd928e04e40da819c87f7087c09c820087f3136411181fc87ef053c10743f5839e01d21f0c3f307e204921efc94b102e0c121eec94d0f5e27b43d840e78c42039c30e43db849a0b9a1ecc7ab12990f5e10f821680db083c10a806d07ab088409443cf8c9619344ae43c7910221f443d887f02561914323895c878b35744418d5e84672ef41198bbe87831a84352895c834f25244a5834f08fa0b4c17d81a7012e01ae0358128877b1b1438043bb92160a8c4a743b98e321c021dac7e10fba04aa1d8c99903590eae4198831024d0e562ca894c85ff0bfc4a5439396e62e221c6cbbd044a2efa1c5c90b0f0e0e0e3aa837d8f96275c3e240eb8f662532072c0e501d6049a1bcc65f0cb10dde6c881411b250dd6409828a86e30e744df839886d3329c65d43639a3604fc68e434d9b660d321a8c9c1098d0d3e4a5847d05fd0b461688dbc869b0b446dd434990fa21ec4ae43478b8617e21a2c9071202)) (q (ReplayFast.packedGroup 6 0x33ec122470b8d5a34ca37dc6ad1a691be62e385c9024d14c60a78530832f065c018819c8def253c378c151042d1bbe1c68bca8dd7229c455895c87c70c341f1895a829b11dc0a6817c8a9f251c2a789e108a51ba60d489a103610af615e82c302491b9e4a886bf121e1472372caeb0c662ba2371c6bf0e5a1bfa370c81f0c06214a36ec5e7024e1d1c42b46d98e9204aa36acd5d0226357a369c16109062d6c152430d86160c344ad46d1849a0a4418246c982a206ba361c7030e0e174415d46c1929613d464846b189ea3232350c2d10ae60d343524579910610d44a744f987be13e4157400b890615e43588b590d5e1a8400546b1837e002a357c68116891ab669483ef1a55120e58680d1161d091e241894a82c31ab40b083f5048d1ab64a38247007e0582354c3c312891a966e381ea8d4305e40ab404388ea117a016c043005a14ba089c88b111204aa083c113020e1f0a32ec947024e197432a469d8c46036430e464d821a193234dc62f0c622572075c9d501d5167e315859f0c45169623b845e85ef169417b4699852609da1e1c3c3100e253234bc0330a5d1a56485867e862f0c5c094469389d6132a348cb6d03922dba347cb5b0a15057e55f815e8d1b3234344cc6318ed1a165b6869f16dd1a0e6ae888b1abd1a065b681bd16dd19fe135837d05161d4c2d0812a8277253c09d89b30845198e4a386630d3e14a233ec7d30b421f1a33dcd3f1aa119e60fa82288cef2e545ce42cd859a0b1c0924675998e19b66558cb28cd7242c278894e8cc309b409346599996338232bcc210502308a14ac29504ed195629380df0a51194e0ad81288ca31bbc095439f873e26ec1cd464f973a2ec2295c6a30a55193608a87c881d316ac3e3810901d2188a325c62b0b42188a324c4d50851191e4a2862b0b260a0a1cac9450c560e52140c74b05022532322c7fb10020d22321c21313320852320c8ef12a211440e884688c7f10e4382463d824a110431a43ef907a25441f78835129d18ee39885ad0c3918e609b8637829a14c231ac13702d614c2310c9450b2a18ac14146118ba625143ff85950c561c64141460f8cce04aa088c85302222132306c8211046049a302c125088204c2301c87f110204aa2ffc16f0772251a045c08b128917f64a381b9007206621d8c949076206aa2fdc8ad114917e612b825d12b517de395870d0e0511c613e8276880725240dd84710932100c0d645f5929a135403f835885c30b844a845f383b6076409245f18e621bfa2f7c3ed07d604920cac195133e065a2f6c1b5037204a22f5c95111de209421645e98b9e07ca2f3c82b105a049a081c1010206150224bcd61092d179669d8d528bbf34ec6a7423f9a5e340c11f45dd99b233b22ecc205199115b66578cc88ad332bc66145679912327a2b1c18918e5158662f8c7289af317c63c44bd89ae12f22afcbc317ad15765e18bdc8aaf12845d6455397322eb2290cb9917650a961528b8883df07bc5b2451596962d92286c1ef16bd142e5a58b5e89bf13142b68cee898b08ec2b48cda847708142b38cc4840b08142b18cb0840b07042b08ca08383070426f8c8a838306242628c74831306240e08205047630a20c4c18918c1070626e81c10abe2fba26ec4a90aba2f62254c4a50aae2f12252c4a10aa62eba250c4a10a422e6a250c2a50a2a2e2a152c20b09ba2dd2105c1ef04162d820f7c1f903de2d32015c00f001a04b402582a5005510ee49286a8853b143421d42858a1a0a7212ac50b05090606285825482bf057c56c818109522bc20fcc15f03f2128456d437786ee12922b8c571094915d61bb85748baf15c42ba45d59ab635b22e2cd591ad916fe6ad8d6a8b7b35646b545bb9a6e35222dccd371a8d16de67c82448b6b334467345b3999e339a2d8ccd119c916be6678ce48b37329c65e458d98fe32522c5cc81192916266408c968b0f086c635418397c6060a2c2cbe50305160e5dd8bce8b032ee45e7457f97762f422becb91174915ee5c98ba68017002c5c0457980162dfa0afc57902be2ac22bccaad158d07ae6e081ea845336fc0f542099b8237120facdbf1b89055e0ab8b68837f055c5b3400b82ae002c5b54179837e2d3a0abc57903ea08a4104815702f22c622bcc1bf16a515de0df8b5083d7370c0f542d19b6a0b42252cda5094915d66d184a48a1f368428745739b3e143a1bbcd7b06ed15c66bc8376898f35dc263456f9aea131a24bcd73092d12c66b88496848b342c12242439a12090a1b1cd0706c612c468a436386c6348a2b6ccd70ad333042b3ccad0ac732742b0cc8709bf31c4262c18918b9086e617821a841b30b410642079856081a25ecc270409062611d84bd098a30940c48c34898b131462144bd897a31420c1cbf5030507c65f981f083c72fc40f144d797da070211dc55f0476135c5f584df17f5135e26b8c088abf2f542aecbc10aaf2eac2a9cb970a432e1c28acb7109bb2d74105c1ef169107e6577818083df12a426e820b03f22c4457681ee89bb2ce459d44a995ae12865568ac282c329040b04247947e05820f5c24703d612846e741eb83d6375a123c247095212846e644a983d637521bbc3771b1e12a46c2437786ee3662263c4c71b1a12a46c144c786ee365a24bc4971b1612a46c0449786ee3652122c24509623462122c3631a4d) (q (ReplayFast.packedGroup 6 0x161642785848307213c0c14563909e158a0e0c84f038114be475869a809302fc024852e9113133426887aa910b134429e403d807600f4107487d80a205f243ccc7d0d8121de4a887830a3919de5e5846109e619da219c4330af204a243acb6d0d462dba439c38d178d1cfe2bc873e81e31954078852890e3134c29e4541929e15044fb8548862f0f146b140cf99063214067831690df23bc399474d8e9a2532436c00502551cfe219873e80df01bc212481b85761cca137c94d04de165440c474d8e9a09ba3e7c94d0f9e206a178c94b049a0bc22cec223043a256a249c59d092521ae10f81490e6d219e4a5830512f20562431c94b0902013c17d486190c2253a21fc487087e2282430c481054121764a8878b0a3911be23788ad128d10664a2841913a618823d9c951104a1eca427cbe904962f9a0abc15716b62d8a243c487129519862f38660908f22044a686030b2a09ba422c45111de0d72298c1cd07d214c2420c5ab0d3920fe04a809906bd20f605380a106bd0a3e14782769077251c38886ac8543253c27582a08b9f173c2e881269073252c02783cd05f51eae0dd81b712b507ce2c781f2815f1f044f887c280b304a41ea808500b2017c3d580ae8dc30adc37048358e5a170431148318e5a20b62e087089057139466e4811928e156c40848299026205c1ce482182ce05f240dc74901d52066135812b0ea61f2a408c0db0a9d20361d9895a8dc30eb41d14419928a165431584188db323bc30186e10e82199436c480b9ac6131a404c1ff130208023d9c77b0f651f964a6835f13020d823e4c4db0a791ece47785b88b0722b444e414391f2050a2bfc5830afe2ef45df8bb5135a2ea237dc76f1139046e426811b10a116ee22888ef0ec516e64a8842d13d61422097c12f0b75091612285ba840f09142dc41e383c6081a0dfc1bf16f5055e0ab8b7c8b771bec2dd47278df6351226fc36319b233ca10dc23f0cae058424184de841b083432b821b18d91c2e1068c688def0834633436386c61c2a121ccf70485121e24389488497092c4a3872712891b7647786dc8d731ae43888700834f1d0c0d346e9818a1eca31cc0150f9117a6487890b0cd61bda0a6c1750299164635a85910bd110ae0b58638874f253c27583a685930b243f242b587d60ad2157cd5d1abe10ac157463787d218da20ec6e9129102964a78097014a10720c9c281032514562bb8514900f1dbc3b681268ffb242c28447f9921e13023fac3e707d204923f8c3e104ed1fb647789508fcb0f9c34c47e399ea090a3eac04d0a5d1f36236853c8f9317bc34c47c7904a23bc28447bb87ea0b923d9c6030cce213a3d8c9470ab21ab23d7c82f12a11eb64a7887f0ea615121d2c3cd074917362e68944863f04bc2dc431b86360c7c4ad437386e613944a6405180a225223d5c04100aa07f2352cd390bca35a42ba82d10d4a0d342b984c71ac635941e28d4d0bbd1ea666e87a78e1633c41b147a58e321e123d1c02100320f5404886428f4322146af43c196da0f045b741cb96da072c5b7405f80ba01840fe405980b2017c0fe479f8d7a1aec093479b8f4a1e9c42640f181e204aa1b9ccd306e633523ccc6e512891e5647d8524887310e43c2c70313d21c0218fcc83063e321218dcc8519060c6c4a5431f863e252a2eec5dd047d1e0638187010e6227a410a419f8ffe1fda0cec947033e25d40ce477f875a25323bec6ff13ba1c1a3b5c669115a2132167c2cf12951da65d88bc6893f127c4a443d5843e0f523b3c33109aa132a211c41b0136108a3b2c66510991d8e4a884eb03a2130a19bc7810f0a049a15ac33704fa0ad434c476192160f5a218c55901dd0abe218895a852f0a5c157475f85d226c4173475d99c2359c67a8d5504861d6e37d8d428eb311f40be4757811607ea3a7c9b106b91d362ca812a886710cc441894e8c6f05d431b474b8d7e243c4744197833a065c035413f827e25723a2c04f069d1d0e4a58949008e11f417f803505a51d06477881f0e751cfe089800302511cf635b88f511d11cee42789e110a91ce635f890d11d10f6e15c83da8e6f085c4c18212835b25240d68977035d1cd612d817c8e67207c48588e88e53253438ec35d06c201fc13e81248e3702141ae44498c56112238bc27f05d91ab64a38669115a149a028c05112950a5e14b894a85c70b8c4dc82ea80fb020403e81aa8b6f25240a381b5035903ae4a680eb0a6915c62e5870082f3120c5ad8949128e2d1c340817916c62dda123c2470ae104be09785b6847f1ab4097823e892f091c24b44b1848e12c21b1c12f06c515de2418576897b195c25e41898906195c0b0818918f1081e32b82068953120c0b084a917b9083632b820c8b0f195c2c341bf890606fa38ac48302f107be0b0848303dd055e2418156840b058432b8483040a330a2b1c1610906195c2b14557890605842ab44a589060584252423b82c2195c241823a8383058424186570382327a286c1610906143226ec48302c21372386c161090612a45eb42a589060584152420b8906058410541f9890605840fc415f890605840af44a1890605842508bb28afb002c2be457b801615ea2ecc4830cae05842ec45d7848e175a1bbc24706ed15d61238574898f091c263456f848e15ba2ddc6ad0b7516e635685b8848704bc1214245825e) (ReplayFast.packedGroup 6 0x2ea42a9855d03c616a44908cb90b62253c1e28d4b1ade1fac3b6876f015232a46598ccd19c234e410385bd10e235543ad824319ba32fc66340d3890e2284455894f122e1cb428f85ab128a1df436f8341078e040c4a280d301aa066c314880f1229040e081879e922b1c7c38783488e431c842e089448e43252c4a78945056e121c4c988a1122a1c8445388ab128a1c4c381860b0e5e181c180828a90e30f144d78d671b3a21c24d8cdc703d526a61078055042d24a616d8928857f0edc15f8924932b1b1c403498b978e23d249bc33112c51d5e4c5887286470c8c1ea453b997e331a054c9930cde074415b8937075a13544d485a7007e02a418583090b3a268412589950eae14ea4c8c26b0c06264409549af857621ba4d6c00507a926ae1988190895312a40f149a9890e226c4c982cf05c919c62d5894f122e167c311869d0c060d042a386710ea611224d3ccb5197e331a4d2ccbf199526861fd84d500b11de62d0853681cf11243bc80e693370e4c29044838192120a4ccc557071a157a4cbc3310dc11a963ff85c30d49264e237881d087d26463a987490a85263e6478920931b17043968976931708cc5e3498592922d6c34081c092c70eb41d0460f849a169a033c1b900cd08ce2798ba88463261425e419d833a2522117c60f091908ae15b822b0466258c5de8bbf046208bc12649898e5a107a4c3c7271aa926164af855e9307316c4a58c6f09ea24ca06ec0dd0a751c864a285990c5e1c84262496b968e251c4a48b5b0d0225aa4bfcc7712d925f61c68bc683c3095c0f0497997be07c2219cd5d0866357a4bbc6ab0e261c12337c4fd076619ba4bac5ef0ec51226435848892e72ddc48e497188de2094450496f86121c5a1c7c38f19d125b6646892086470c8c2ce496b8a160e4a35ec1d503ae049217bc6bd05ed08464d2821092d31afc3be419d8bda06720fec1fb132a07f24b3c393173d25962d6864292c720342d349618b2a14da4afc3930aa5256625889578a1e0d324aacc6518ed254e2a988c692871e9c6318cdd18ee331c4a0cc8d124232ca358c6b1124124fe66387a8927b2f6c0f1493b87262e7c5d8493980f201d249bc039061e0ba2438c56f0d4119be12488708cb716a449045a785da25d417544dd89ba12f22c8c0ad061909b632d866f04d9159e2d385908ac7158c27a85668e7b20bc485873c926b138c2678550926715842b34483817609ac2d08374862f352c6a083171aa2120a498c94b08fa2522497c091025124b62ad862d0335120e6b4848286fb1d4c1be492b8892066a0f9c6bd03e517ee40e85fa8d1b074c38040dd81ba0a0a2d4cc6f1296316c27a868c87370f0c3ff839a83e716a40f9492985ba0662493c26b0b2a0f72492c3c30ffe0e72491c4c70d4121be3ba886e8d6331bc4a58c6518ee1ac228fc8150a3d202e10e82188b1f359c6a8880b0d410bde2c782f691971d2446549118f9e1d321ecc74707b1237e09b8530917b19ac2758508909f093431dc24b0e3218ea3bcc9d70c4d1a96403868b90261fda33cc449050519264a883310c91195e345848c8ae704d409544c5833600fc48882828907131c2ba857305a20d3433c4317929e352c6a8831686c715cc1a643358ef21a9211fc33511be22f41b1421b866a22f446f821a82c30cd445e88df109e08fc32b81610906131467646d391be22f43694567866a159a0c4c8df117a213c0c444a9917a237c254459b866a166a1b4c33506d107be45e81ee840b0cd445e88df109e08122b1c8bd11be158a2abc8bd11be155a252c8bd11be129211dc33511be22f4427823a8a1b22f428644dd917a237c26e470d917a237c38642a5917a237c152415f917a057a1c9c8df0725128646f88bd094115f646f857c8017237c0058b91174d176619a88df117a213c2ec42d18ef20b421a6c7790699248619a8ca2923f237c5c7491d91be2e3248dc335194924563898513122a066a264c951099226a421446ed873626341d146518dda194248ac03f12230f0c172490f806602fc015404980660122483c51707311c262e587088383237c19a88bd18de0702350c7790aea1a8231dc9470272067403b81fe8913052410f84890c76084a480c8ad113923de46f88bd0a1a0e4c35782a491eb15740f148f381a218da472c5ef0995238e03d81288ef31de44a78daf123236c23bccdaf09e236c219acc99066a32643bc8c9a866b253419a8c9a8af7237c5c7857a88c32edc23047458e8a252a470c951105e148a299c94d0ee21ffc29948df9706074c5c246ef97522ed437748dd80720c3c3af48d780720f6a467c75b1aa91b2e3658768919721fc42a48c78abe12f201fc3f5007e251a462c3d5025202141004769972a0e345ce8768822b04541be453f8b9614fa2a6c127066e15323bfc78b0f061dd43bf83a0918712644ad48c1929611f416582fa841722f456a86e5041522fe1ea821883f322f40fc8944917b2aa42e68aaa90e72e7c5d8887291771bdc63d48b98d661ad40934237849a08dc18641f98dca07e229fc7190e050d061a089ef0a7d22ce0ba817704e122560b9817104e1224e332848c901b0ea4406488d8e261c02445c1e3178e2f6a1b0c077025101761ac805d06c10d8e42783630906195c0b084c519e5078e42781e28437213c10d44bd909e12f20f8c84f03e1)))) (q (q (ReplayFast.packedGroup 6 0xb2c19e88b3115a02ac283847d011222cc456833d05960d2c19f8087013a02242d5833f128a0bdc3968507116622b416585c10e3211cc25d828107ca169433e899305ae0d4c22b80e9102e2054155874500a2013431382710c6e034420a811b10a2213408c88fb0d3503a62d5861d050a09ba04ec94f013a0fbc1f080e9009a205c12a409d929e11f445682cb08be207407482d707be02740d040ab83a202ac1f783e5095a0f844a7804d005a205c12a40ab83a2141c23e88ad05960a0422f846d0156207449c8451098613b414d867f04d6275c3e282d709f102ae140894f074e16ec05080ab01d6064c3e9826b050e044c09e829d086d00b614d826b009a0b2c14585ad0b42190c0958991043e08840028311025200b41c0834e85371994440885084ab027446081a18342064c12a829a86a704b42ac827111e6149a142c59f079a0aaa137c26f0e7612342288665098604ac278810884df1934095866501e1022628380888453201c3fb4089928a02243ff85c10e3211cc25d82810ee2204c0e88279129e1a5411483ef0e761904276867f0cca22b44284229850222b40ae8429045213b4425826e8113173c1f282cb0a0e0fcc044890707de11f4456894f128a170438c847305020d4c4a78473128a0a0440b828486a70d4c395872f0786251420c87d30b422014401828b06921e3c39d43c38c061cec42886410cca13b409589910cfe041c3cb878f09210d4e4a285c10e3211cc32586030e762144320865f0cca13b433f82650f2e1e3c2ac82b0850b02741d183530786064c31082870c060a1442881a10cca0f7c18889908b9f141c16589450b821c6423984bb050222b40ae85cf129e074411484ed0d3a0e8c40b89b713ee220443f884d0cfe112432f889304c926de140881d0e75224e2ac819a8d3b11cc4a2828107861884301881d0e7519f60e987048b9f12ec28384eb02b903a648b82c30b561cb40578299052e173c41c85ab0d3a245c33e8603112603a204fc09f07a91876028804f0c3926ce14b815888530d541a58428936313ac0a8820e9097199442546f189d61bc24ccc71111721c0204ec095013a0f7a4c9c46702c525fe28a868f0a1d25f632f884c8e830a5c3e046d9812a0274433469382a2085c151804707a912ee25d869305020f944a787410d2b25142e587190c2211cc3014693928a12ec2e58719050211f4308847311de209445688550db2044c1d344bb928a1c6428382cb05021a4c1f284bb129e17043a0888108e6180c20c83c30746205c3ba8694920f0f3448347658192033433280f110951a4e28382cb08fa1a4c198833f116625f422f4693928a0b2c28385c10e320a0423988ef115a20943b2869292fb11bc4a287190502170423988ef104a24e6075876504d524d60ba81248d270744140877504d603ac1aa83530ece1a4c1d1866b129e205c33f47078e02277c38349318e26172c380492d978e07c2490c55303f225aa338c0c50cce19c2486c5c112ed23864a886bf121a238248fcc910af5247646384f30c711c3637c89768b0b252c63784f512fd0b1e130870c84130b1c2c241eb841207aa48dc3730bb912a60e88766846723d411984a8922b337412149058e1e0a0a0a1c9050285237e3858c7a90e3337c12148338a2e0e9234cc8ef0d3105c60b888de815324c405446718d56194436b422988a223bc21441f583ea08a22b8c6b70e2615c2324c03307c1168e40986708a6f165c2d1853685b319244e382d89047271c214481b856e0e923cac15f0a151d8e648855c8e7f32fc2b4472186621c361d686ec8dd309c40f442d986620b62054c94b015212044a446df9a72177a34cc81f0e7119ce5ca8b9d0a4225f2337cccd19c118e65ca84a5071a231a314c4d50ec50ca627084cf09850c8e2ce83290645171e28b814f0e6d08de11b8235061916a6048806c83e7171c0f9459b9aba1cfc6af434384e20d0a2c2c33b0d310afe3ff82be84db20cc359826c841b16141064183830608322c3c5850b0d0b460c1858684130b4410441f585a207d22bdc91b0b35157e48d8cb88abb246c65b41bf837e247a0abc157123d07c65f081f08a1f2de448e44c5898a251225ec783103512c60e9870088e724b44a2446d926a254221fc0c90dd10f5e008863884a7092c12943c788da19ba1a0c341129d0d36237843e829b05344a442c38d76208c3398378834701440d1422b933212f20f1c28d04ed02a64a7881d129e02a44a8890b07ad01261618048812701fc0494179817a0236046893882db20143ca410382da05ac09240d38e1a12f2054c4870152226a024c16d009102a605485c1128902a64a783c51a961394637894b09ea316c5a3871502ae15ec48f8179123a2e8c2bf8abf03f225ac5cf84610b0a161c2c68721172a14844be8be103e21bdc63d8c911236166c4a3894908e61214069822b1752154c2ae81e30b52248465c85b1015226946708ce90fc609142de894b19d211cc242822b129e0f146a58d6f197e040c65a8983097a2f4c2af4103998e33743d387271aaa359c2b7837705a226c41a6850f0962358c6a88d391a7d02a62728c6f129613d462d8b470e2a055c2bd891f02f224745d1857f157e07e44b58b9f08c216142c3858d0e422e54290897d17c207c437b8c7b1922246c2cd8947129211cc24280d30456) (q (ReplayFast.packedGroup 6 0x2dbc4a48691038d053e0928441029e085a18bc9510f061172171c951121621da0dcc1b9008e0ec2158cb9517520e344a942a183f215dc5b189730a160e4c3398b95094a0e3447a42758032006c00e832084df205c1e6864a8413131c36f8d6480570b2c01541c189d60a9a0d9c95111de179c2164193930615a20b6c7710d15050617f809705f5044e14b82fa820f1cc40c940e584e2241a055c1450155021e4a8842d0a12074c2f4402b928a0d2c015895111de03941f781070b7210b40e985090cd60a144a7815103c2094c4848903128a170438c802d010e11f42f483cf0442088c126816d0336050438c85c108e6066c315869b022622bc39d848d0e92199421b41418d3614b40a08291101a0f5417682e3008e110c01881b282db0fd417482e30752109a083c02b0eea2542076c72d0d7e0f0a072c02b12a211f44a2810702da09bc4848903050a253c14888ef0b8203940a88719005a17ac1a9834b0d8a1b1c3a387490bd2049c11083d50ab2011c0cd84370c421a6c45780ec82db00ac083895108fa11e4137410780561dd44a840f183a60ee2072c47d01ca004402683ba81cb25440e9844109820a4c23c409d915a2074288409b8ef61a62036c3690b5d00ae283802a805b22c40b6402b80561dc44a285c10d3a1c642398813013601b41f783f3115a00b204dc94500561ffc3b885c110261fdc308871908e6074423e894f07ca13ac2dd88ad074e1d9c48881130cca2264429406d83a222b440e833e805722b434e809b07de0fcc1f2894f07e200ac4a287190b8211cc65f838d157e07e42bb815700162ea42c08ce91a962b5404e802d102e265c654880f0a2209ac0b686e503de03ac5d186ef078a31bc27284f51a72021c5e987070e0625e4395872f041a2d6c2c688f710e624f43858c7b192215ec2d7831f0b7a0394398851108e611f40b783c700da09ac0e88817073a19fc14581bb09da16b42d083b10c8604ac02389ac80db1d0c036880f0c160d2432b819a80db09ac0e8867f051613b42d685a110da01b2072cb450c160d240cd848d0ab21574334868718b6332c5ca8b6f18c633840e0821b0b0a1f8c4d3875b19ba35543d38445062e13146ce838b01c900b6288826b03a219fc14584ed0b4204ac25d8749116600b4138409d915a0ac204dc69d157e07e42bb815713262d144bf8ba30dde251438c88ad0b8202745d486d50136041c637838d157e07e42bb8157001616040e889450e3213d45e9870712f208342c6881d078a2d6c397872b128a1b9455f81f912fe1c640b68ce918de139465f84f51a721444135833f102e203c30d860b132e0d2456a819b195212342ac83690cd21b2c3438c5b0b5e2e5449e8b6f0dee058418f81c118c621e42c2855d134a269c6708cdd0fc61e9c3ad8d3f0b7e355c2a1833481371b5439889450e32264c2e0847d013a22b434e81d1010e253c1d382a11362082413a84eb0b76026c3838693116606840ae803b11b203c22a1cd9d071626ba19fc51104d619fc14584ed121616842a84107928a1c6419f82b113e21dd43bb89f70c1a05742ac84ed033613bc303860b0e921d4c08385428dab251438c85c10e050e7613581d1102e0f241e5867f0516167427689648057013c48383cd0a2e0d3c4598271073a0b74015469d928a170438c869d13d21c0234ec9450e32170438145518aa2114417a46959a96105c6a6468f83a61c0211bc309061e08da33ec25f03cd197e5d488730d1e0e4a326c29106120c1a320c1450251189e0478642877725440e9844109821bfc0bb873107750c661ea83190b3918860b785ed0365187e3428875025517ee38886690a5114463328881091908de08d82368737096c28843958d06249c36a40f185960e7c1cd8251072a1f3c3a6866501e212322e7c72b0601167e14b88388977180c17a848d0c821994276837c85630ac432f89450e32170423984bb091a1e3c20c860286fb09ac1be812a8563251438c85c108e609942ac819b0c56180c2cf873b0f261e34158459f8f2e1e3c15844f98e8e1daa277c9450b821c64076843685eb180c42988cb05e912ee46584bb0cca220442944bb928a170421b812b0ab21064132878d12f91246186842705d911b60788852886f251438c892a8853201c2fd43db8c4a277c30f43818e320e021e1c719105902864a886bf0ff102560d08125009a0a8a043c087050a253c0a8895111de25143ba828108fa0d2c1a983ef0dce10b445e81d3012a02821c0c6f90e01071e0e181288143054410b83d5008e088c11083cf03c2094c3498443083a071c018880d07b50256050809486a725444a2834b0b821c642398285129e054447787750bd6074c35f83530cd6234c2f4813b041e1cec11285ad02261f4c315896086a725443ba826e84cf096c133434b8e620952188c68510ea206217bc04702b10b5e02382fe853b095c40540e38eca04ac229856501c6189204ac0950a590a1e28b83a0850b25443ba876084df1f1c4a8425389de097400441818302094a12ac7190b821c0a11ec8a91149089e113830c847304a41268047060d075612d82a2834305dc49a419382a605f208dc23d047204a208cc1d5085503ae4bf80e98d5e25ca055c1c3083902762ad819b01c6153a044c7a11ab9021e044834b067e021c4a285c10e3211cc25d828108fa) (ReplayFast.packedGroup 6 0x11f465f8cab17522b540af80eb0ed222b41938bd3127a31bc2bb815717461bbc0f8870b18f61b042ae83b911b6366c12a84f5001615fc106858d06d234e400a80170d26253c05689491ade1e2402280590f0e049c4a3894b08fa22b43ba878b13ea20940518327129a0eb43f285d10582054c0a287ad0892038c4a580510c2e159430983b5025604d412689b30559038e077889701c502b60aa86170aca184c43e83b508b20a543e140ab815a252402886170aca184c05583b50f860a5c17881350442015c095821904c6054c3d640ad82aa05441298637024a01fc1ac80ad09b606742d6803b020a205c3bf41058c4a18b422483b50f86043408241ab838e18e20cecd6f05820eb410c829d046e1244176844702fd0416082885482ab253c1e28d4b0ba21e0c67487751956316c6318585196633342da831f0b7a331c67187e30eb635542c78d3f0f4e337466a851b0f6e1ed4316862481c715043de87bf0c49028e3ba894d0f0e1e244a38059024e25142ac87190d32034402289490d360d2c655812d129613d46378ad502be15dc0ab80eb17461bbc005857f17521a843b481f1041a16341b4827d0882123c13f8281115a2d6c41287831ade2f4c1dc893d11b623343858d9b0e7631ec360855d0146251c6698cd50f6e1ed43ee87e101c5028e65f80a30d2221d40e383d5026a180c4a7863704c6023c09240a3928e1564350815f168a142c69c8ce907260ac43588cb3199a16d418f8ce10fc61d6c6638cdd0f4e34fc6ab85d5066a17744c1856880b325143c387750f161e0c4fa87890d3601140ce813301622b540af857702ae002c0758ba30afe1bbc5ad89491a7220944a683ad175233a46558d6f0dca2f4c28c86c512f2251c5a3896b0cfe1c1c2f885ff041a119c340865f172a0ac4125893d071a181c2fe83fd18ca1c2c0aa887918fa15742c48369014609fc13e805902520f540e88441010a0dbc0fb852300662114068819906ce19843d5815308f614140be802504a1028e23382c1129a0eb465587e500ba0d64219812900fe32fc04c80a306da2afc6658c8305de33540c485b519c200cc4b6831f0fc6049430d8cb30eb611c46cd8cc70b7e0f9c66e8d4b0f4e35540d3cd3f0b1d06762e0894480fb112409585a10c4901960b7894680c71c6431d8542808b1e0c6b782c10f161dd44a683ad0dda141c4fa8825008a1adc47885228097251c38c87bb0a4d01164128775129a27d402287831ade0b043c58775129a0eb4376845b00fa02144a4825b0b22059c0d34045808a074c30381cd039e074c4a287831ade0b043c58775129a0eb4376845b089e11544a583cd050e1dfc335804b04fa078c078806506b2251c0ef819c808b25143c18d6f05821e2c3ba894d075a1bb434d89f5051a35bc227844709fe1414160894d075a0e14031832312960bfc022871707a9018e1c28d6f08b6113c27f850503560e146b7845b089e02144c0806303fd06ae1fc820101a2252c6b782c11292075412d87450d3a013c186829702fa06ac0a981c5111e1502146c77f079a252a07cc27d0a2d018e05e8d6f0582018c146894b0b9a1cc407c8703109e0bfa146c21901ea05f2031c94b00c601a4126828c83ab252412d81d501ea098a2c8c3cd12950e6e4a6827f0e2e028c3f2407d8f0635bc160878b0eea25341d686ed08b6113c27f8505129201f41e6894a80fb1dfc03e804f129501f64a48d6f058225341d6839b00fa145c13e894b0e8a1f942c883588b1f253c6a583c50b1d1aa613e83588d3b252c165869c8d43251c39186ac8d3b11f441c469b928a1afc396877c8d33251c45685268a7b13fc29e41c5836e07140b241c9825217b40e4816486df253426c836f0e351a4e13e82c88d17119c3af410b929a13541988358800f0964085800683c307440f0468783a216740ff467f8e2622e438346118c22253a143c3cd050d19061d881af008e1902017c1af005e05f233bc70313ca1bfa1fac3f5113d19ce4cf81a88cd717342e583a080cb021402e835d0106018402f851700ca07da310c62112a10bf64a58481009e0bf44314657904a2402313c9510f06188605089fb0dcd186e3f881248c230a44430460d849a08dc305c08503f9181e22884d50a450f7e4a5881707be25ec154453988a223c4264441b833609a429c808b0d520d62037c06f083509ee3ed87df12b9078e4a581e30db209ec23a894d10de253a2f3c2050bba05842ddc4e51955125e2ef84968b73337c3d3404b92960bec025847102490cae13f82ee851b219c17f8045009604a41468124852b1d5415d812d024a09f414a432580d201c420e406b8772251201ac03500d50c8e10f822106460c941958128877702141dd81fc8aa3119c00c801b11ad0c4e189859c835b25242f68129028e06b22a1c5fd025113b602d83ba898b32fc10d44c1836a05140d744bb91e212363c1873288f325240b7847d0371110e12081fe838307044a84437929211f4027839a884f252c243816705f60bf64da82fc87eb27f444e435b929a1d3c1ad43bb929a01843a783ba81d715dc4a48b5b16c603aa1e1cb9d0dde2edc33b43bb80c2016c1ad439d83f215dc5b18973173e12843ab82a086a7359c1a4c56f0d410cfe456889c849f11041ea86268467129411940d39752034a03ac00d049e01fc03a41c796da))) (q (ReplayFast.packedGroup 6 0xf0c4bc42a788d2272415346c382de1d620f4c5f303d11b0622884d511c106d60da89488d530fbc23d84af06c11a96387871f12b915363aa854c83ff07fc05645f5928e15642a742a18542334a19cc94d067217d208cc3ed023116262c48c6f18f5142e0fc850a8d47054432940cd8e26166447f80cc8d3f13f4281895a868701241a1469b9292054439a419f8ee2067a34ccb6312e510f63b7843c8ccf1dd445e42e3903e0b8a1a3c94508920d1a2a4c94f0a8a27f42a440f38cce03cc37a86f30dd6214a34bcbb51795159e43a856689bb2e541c684dc8c03166430040258fea009415141d596b625244a38b4703a90d161a2895d11d623a2349c3bf0f911a4645688a08ce322b44504573890e11f445041b5828a06d42b941c582a200bc37889b100aa0712278c4f112a104563a8811510a119b62378467114119861fd84670aa225bc094465f92960a4c43146538ca625222f1c7190e1104de06881370a4d17862f185e107b9194e240817c8c831394336463b84c208022e8c4db0f9906f64a388ad129215cc0de85288b2b1ba44a8452f829618d20dec1bd0d3e251a16bc94b049a120416b852e82b309341488158890b16542e841e7890a079a307c1390c1d18be4a388ad0ab2149a175c30905d518a637584f68c4b22ac38f880111da1492311c9510d8a0b8a18bc9510d8e0c5a30dc631101e188a2abc85513c62142276c557071a23d210cc219093a13b22ffc27f0b4d147e489872f116e147a2a1c54312a117562438820853f087c14f42a184f633520eac681054101c64a582b703a901a603880690ae5174631587d30ef116a64a8882f064d169640b85ab1069107e398841e8b430a0442a40ef8ede03ba2b2c3e50ac9164639881a88333251c23381b503310d4e6aa85bf06a50bae13f82ea81d7355407542c58e2622e4380417382e60b1434b458f903a1daa2c5c7530fae1f2a29bc65104d614dc0954573929206bc4bd81b08acf1a142b981c68a8720942a140038a36000c05641c5838a051c094456588ce0ae402141b392a21dd40d9454391e20d9a088c669115a0442109c5ad0b56084a297c6d10251148e0158425128d14762f487c08423084410744f192160c9c4f3851c89df1e9c260c73f19bd12fe398867686b72544411846886030c0413d835a8923252423b86c8891f05bc2d2447b89e224644a741bf837e2db40ab8715168e2d144d18b6e8183173406040638e26018a238c6411291093e00a824e846708cc150445389de251a04ac09512910e763b886a4854b1afc4184149854a0e7203dc94f02921cdc03d813a889f1c4c31d4395872a2532066c0cd0ce10aa61548944837306e44a4407583ae01d2216c4c11291109615c899285b30b644a84329865225421fec62912a10f9e233897087271dd439e435192a20d4425f436792a2148c4fa842c86c3239c4a84113902e044a016c725005907ce3bb81f2866b1ddc2b340ad815a334a02fc05f010a0d6a193c7fd12a10c1628382c10e41007600e8019038d0bb6011801f038d0ac635b87130e0d0ab6398872d041d0aa63178904852b21ac13a85a9064106560ca8946851b090c66e8cdf09ca32ac2b442018d5225320ffc13d0a3507de476852e83e3121c45041e390b61f020eac24d034d07160d7802f06c1069e4a582a912f60c120cec8ad05e9055635b888c821b358c6cd8922820b253c212899d084103ae69c81a681c7032c03e40a38d46114a02cc21f036a05a2022c69b0f0633a43ba87890f0e011402c81270146043439885d10dfe236c6cd894b15aa057c2bb815701d62e8c377894917a625e45d48731024e174433b8769127a1c2c37f81d30d86092c005857f041a2d6c6558d6f09ea11e42c58369128a2afc37288f70562319443c855d18de13d41c6894d07f62e545e986811a722ea46558945157e1b941a588f7168e0ac42b186b1196633342b685b519c60c7c3f1875b01c6334c66e87a71a7e355c2ea8c5b020a0cd2086c0a30f0e1e2402c804515aa1a6c3c187750f16251455f815f0aee055c0758ba30dde002c2bf8ba90dca2d6c4a488f710e607c4106812719d232ac08686b70e261c1a086cb95071a154c47a870b129631bc27a858d18f60da4648855d021a2f4c158410d929235bc0b7894b08fa130423c84671a720b044a683ad19561ac46598ccd0b6a0c7c086827d0d26253c6a583c50b7a32fc6638ce30fc61d6c6aa8155129a0dcc0428cdd02161e9c6cd81a682ab0e6c094410d929235bc0b7894b08fa130423c8467025a34e4655894d088204344a68085073604a2086c39b07aa04a40fe837309aa33846cd87e30eb6260c2b68cdd0f4e34fc6ab85d50b1e05c4131808f0129041611d85dc81c734e465f856919be1e9c69f8d570baa0cd42ee80ad99aa0dcc32940ab8a0a0f2c1d140a38f0e1e2402c8127128e028c2ac89448147251c051834b1289028e4a2869b008a2b540af857702ae03ac5d186ef001615fc5d487870eea1e2c3c189f50f12209402c80a3128e20ec3b481f1041a25341d687e5024e1744456812d129234e46b782c119561c6419380f1129631bc293845309ea1634068836917a609541dc893d11b623343858d9b18f61b042ae8cbf01561dd44a6869b1ade0b044a487870f1627d43c4804500b2028c4a3883b075a1f9409385d11296) (q (ReplayFast.packedGroup 6 0x1cc402880d50d6e36745d481d31a7203fc340816f05a611e40da80ad0f3233841038009168e1e544b38bb10e72196c6598cc719ba090c3ad80eb09be15a44c1822b157d03fe1d6874d0d6e254406a8507103a252c15c81d30e26251c40887b10d5a19a445688b9034600fc0b2856b05d603ec21d86170c26085414080ff05ca0a642228350801306dc23383ad12a20cc428382b9031a063c442868b0e120c2c153800911110856163887b0aad07265d8873881ab0144398874d03a61adc35986ab01aa254437884eb02a226a40e4894d0b321c4c4a584810eaa06a44a388110f6222b445c82650cc61d1c135853483931c4c4a583ad02a212043aa82b70352251c3568077115a19a401f82eb039103564a7881d0e9a2f4c30c86d116b62d8c37986ab06321a045d486b50d6603545a3879512ce2ec43a8865b042a13941ce8ce9129613d43688b5b16c61bcc35586e712f2060c1a98c6f18b622ec48f86e30b62253c1e28d4b1ade1adc6ce8d39063e16f41a48d671aaa1d6c3f18ce1197e332a10ac94f078a31bc3a68bd30c321b445ad8b630de61aac373897918b622ec4a584f50dc6060c1a9891f0d02352c6b786b71b3a2ea46558cb3199a16d43728d39042a260c1158abe81ab1d344a7833f01aa22e407e86cf0b1d0c664a7881d128e253c3a686b30e260c644a688110f620cfc456866911fe22e413280fd0b2e215a18cc947129e1d3427b894b056e1c4c1d688110f621ab419f88ad034622e401f80fd063215ac17580fb08760b1e16386690536155c3538603026a0722163c13d03861a9a15ec7631b3a1cf200bccab0ec5005600b8015057a0b1a3b4c96d0abd0f4e1e683d28ecb0ad414347618ec21e9a3a6c7130e0d19f63a685130f3a0a2a273c0af19550f4627383d10cf91d860568cdc8ebb0eb415b88328eb3237c39f465f98c6197a39dc9670e751d5e4b3899a8e9b1e4428940d981b21d3230cc61915a91d560a884810815197e36f865e8ea32f4c39c460181b2035c300474f8e5a26a23a6c0d704d10b4e0b782d28e870adc4a545e992ea254224ac3d50bd102ce05880b3092917ee40f85fa84632ea41c682308007000c69f473f89ea1d8a39ecccb0eba0d2239dcbb10e730e344454737972a1bda260c4c10f4d08562b684c119c6090c10382148dab318c36a46018e26180239ac5ad00e9135e63284d68d93235438344c18d921302210c94f0a5a271c210464d8902013c1e6864c8e670084011872592960adc1e682d6851f0494130828e8e4324bc45f45fd928e05bc23385fc8e3f35744438d5e88bf119c22f471b89ea252a067c0cf12951c5e28e857a8c170884305465f8aba14766378c768a1f0f5445f85ad0a390ba618682e8883325142e08418870302d405b86c707010b364a58017002a0b3432f41f983f2143c5ad850a8af315e4001440b8816252238ac83d107e14b2388c7310de11c3e23d84eb0a8d1c2e28386908b2f2204301826b0b2e14d2384c4e309d20c32098c13702611bde4cd838d1115000e3d3800319b91bd656a86e50a191bce4b986af02bd1ba64af86af0aa504164a78475020917ee47787750e7114d64a688ff0a690fde0ec83f6892b1be438c8494863b204c30e43198bf6251a189c313063a0f52189c31306311b9e36986ee899713ac0e884ca800f090400342f397520e345d8892c85cf0bcc173415f82be143c5ad87948ac314544b38561168911a62be8468830715dc369857f0dde060a1a2c81f0689017e4a686ff0e0619dc0e9824b00bd07be36881ee8abb324c2ae455f9926157a2bdcc930af51b8e648855e8b131c2c2c446df8e1631f236cc6f70b111b5637b8c7c837f06fc5d1400b837e002a0abc15717411b4e0ab8ba28aef055c00545218da614822a9c6d30aa514563698b9e83f307e428a44ed83f215da0afc15f0a2907160e289488293052427641e983d22542127c019049d08ce0a482328d871b0c4a4469d8d3a2522171c2e312a116961e685a48ce3209433844938eee124a049c0bd012506b60d68948854f0a9c4a8452f839a14ba19bc813066e1fda234c57f08d1060e4bc818288d311a40c146d182be15da247c3e5091d1a5e5d4838d0d2d129613f835883631cb44864065805601920b5c16b029606c2035c5cd00d5034e25280d281270ccc0494075802601d22eac5c11289059e0b38487129206a44cf85d487a70adc49b425f8f460b5a0f3c25f07a6079a069c91d01a51b2e136812689ef22a427b46c98ada20aa24bc49712ad19ce39886fe883b25242408151083a096c027867287071dcc1c144c1995615b4260469b92a2170437145618d0225222a5c78b12a10646009800d04c20642265c4d50a0e0f94265453d931e31bc2b0441d9292013c240869a86d7253c1498860867b21ec2a5403186660cf43f6894c805300c4014841c86cb0dac1b287aa875f136c12483af0a791a963cf898888bf0b04283845e8d3b013c16941ad82de008c00f801b08ee06b2314c5cb0f490d4623d890b06a1126e38786290d4905964a388ad02c9102e339817c86bf01fc09242fb88160bea1a9cc6f129613d42c642fb88220bea10ac75b06a503ae6a585bd01d5018602e805b0936085202dc06100b60d7a1fbc4eb07ed0c5618a83128cbf252c1e6865e812f252c34e82cb079a013c04b834e88d3) (ReplayFast.packedGroup 6 0x57e0af89488f9302fc22085c6835b251c4a481ad0bfa04a23e3c0330fa90d1e2ad83468f8b32cc49f861882e71cc42e081728f7f34e41e28496819f32fc06747bd9292253c2368532834f0a5c0d347b9957e251456a86e50aa515be2da856f03dd1e4e5ad8949128a1b9419e47378e6e1a043c9467d89de18663f182451a72185e69f86170cfa1d341e285d71a9a18623dbc14500b11d3e3cc89508b3b2544485881f11de1dd41b043139292096c049843701290b2e4a584791292094c1d7816f059611dc248849f031a06ec0c588c510120a44189859d0792069a351ccbf0bfd0b2619782c88bff331c3da853b063e1f8c46785c50e9e1a8a08dc53b198e17fa010c021023519362728ca9196619bc65f87e3198e091400145158a2a2ec22ffc7e30c9916ee3d485bb09df15b4277453b8a7617fa3daccbf0b65016609c8058813f07f41ae809f06b1033e06788708c97204c32547ad98de1c6c2c647a780a2039a3d2c1fd006e190a3d0c17902491e7e2e0877a84870464121433d957e2b5437a86e8863725142e0871908e5001e3d5800682370cf408d831a8d5f2e545d4838d0d5d1e761d6826107411abe35788c68033006400d82d68a3b147409447998e5a25a20acc94b02b204a237fc6bf0e5a1bfa3cacabf09da2d6c34c443d8576184c21e423d916a08f23c3c98306e61e1a3c9cb95168a11942214791846e07f23c5c2b700920392221c38d1115087610e84428f131afc39686fe8f0f071c118477b8e321e1239dcb9513361d6222ec1d303a21172331c1d307710d364a58141069a25ba286c3cd0a190ef638c85cb077a201a320c1570afd0bbe019830d05dd161663286df0e2e16141a8864086e30f3428b83708c8316cc331873b0c8219623bcc6c707391dde36382288deb2afc37a89448eb713d448f4759871a24b2001c2851a9a13943d489871a72171400186a28aeb1354275833111c908266a0820886470c8c131410d9ace0432104cd4d0b8a35446b4857503d608241b147559a82185a326cd3f0c2e1d34326874f9ace0f14001467d8b7e19f23a6c6090b8a0f146a6473d858226aa39dccbf0b66331c2ff8662814b029427947279ace34fc6a8810c8c3335440f58d690c310436304810c8e3f16e469f8d511ad215d40f58363098e358c2ef891b0865126626f823f003a02b20d2c1a5093113c64a88783105e13c2351c5d70d451bf61b181ea8d0b233c6b786848de71cc430e46e3902621020e1c147038606ba34cc69903f11b466b7856e845b08b411341e390b2078a357c7990dd1160e69c867a874f253c0a884eb074e108c4714435900e160a067c0cf0ad1000e6a6894f1ace35a46ae8d5f0d06354421a80028d5b08ec26f46a7890216da33ec5d70cf91a8e30c81ea8d331abc34c41ef8a9a07aa0afc15f0d5e07ba342c5b51ace1a140fa464d8bae1932342c56f0a99180669f86008cfb07ac6b386188cc70c7c3f185bd119e175c6b3864d83ea18662b78362847f08ec66f823e89bf337426f45df8bbe35922dfc7270b7d185e3938d568c131d6c2df46018eb6355a2ffcccd19c516ce66585b28b03332c67145778aee16022bfc5770afd002e005857e8afb15f42bf45d79b36175a2bacd9b0ae90d8e6cd83628b6b36742eb45979b3a15d22a6cd9d06c5152643285488937207424d41c589020712098c1cd026112ee25d89488a431534093416b82d625221e8c50307a10c563aa894886270c54189424f856e1932006c00d049d128628a84a08863172421840b381662512232c5150a410ebe23283ae8b2b1d644a5451583f214520f7c1ef12e515ae40e88a7116a228a2a7c7310e9d0fae1b485b086d7253c1f5836a8a93217c2ab45438e6219da09fc30906550226044871f027e0aba299c94f0bde0dac09241c58d46071402685f28a3b023c45f450d856e258a279c3ad0bfd12ee02387550e6219da236c04d0ea911ae19a834907390c1e16a830683cf140c27481e683931cc4238419d807a0092074c4ed16c603a4286819d039108be47f88cb0c0608ba22fc749091510ee02683e087671db44cc4227844e0932169c68510ea0b4a1d1c3b309fa0e8a1a8c51d0abd0d263598930832b04e40ca40cf8e3624ca010c0230042033a19ec0190036033a18cc9510d6e150a074c0e903f10b4e43681c681b722d4453833c81af036c06b854e858f11dc1f282a2854f06745d842a382de117a14cc46b093104464a388ad0cd204442364243809209c210ac53d1965068e5d4873a833b14543578966831f1b4437380d50d022d1428a82f2829b17040a6417383a61c120a6c0090ced044e40e819c820f05cc09240ff8d6e12ea075c0d509e624b206ac96705e5002602887310e9a074c35b80d500120534151817712a20f9428385948013316c3a68bd30c321b445ad8b630de61aac373897918de22ec4a584f501aa002401589470d022d1c3ca8ba912ce2ec439c865b0dc61adc028847d00ca041c47f8599129e0f140c186d9123e0ae46ce86fd0d6a1acc65f84e5199616bc67080eb0c12185c309867c81d732a469c8cb3040e331c66e82430eb603ac3d38ce90ffe201c3b885330c02211c0cf87b902261522004c94b09ea316c3a68bd30c321b445ad8b630de61aac373897918de22ec655876303061b6448f8cbf199616d44a6894f078a))))) (q (q (q (ReplayFast.packedGroup 6 0x2afc2b1856d0f52261c10485dd197e15a2022c4f3025101064a583cd02a2012416682fd0082103431e404184ea252c024824f059a0f540a7400d92a20c6400688251ade2afc2768b950c82055c4a7894512922d6c34c83c3173a01044a58c6f04ea1ccc15b8481079a013c65f841d128e1c6432b88ad04b601144a886bf00d61882022cba905e605441ea8bb1041a06a45e983810f5a00c422183bd03fe237c3ad8c5b0cb633a42d78c6306a219640228619010e1ea447786748083252c4a286e516b61bd456a8319172a252455f84ed0d322e740ab83c3001a35bc32084f500b2251c5a381d50d021cec106858917a61d3c0698ba918ca0e3436f8717031225b41a887b518de158c65a853b008201bc67487e30c3209142778cab00ae000a037c9490d0225143728ad516b60c645ca8951157e01cc62d80b1016a1b142ec81b3195601ba039c9490d0225143728ad516b60c645ca8951157e316c2ec806f19561de42f5406f81a6033c122861700d332fc11f4059929213d44a285c106322e5455f84ed16b61a645ce8157078625440068d6f0c8203b432b8ba905e631bc1c68bb10f2608342c6898b11be1d6c5e985190702231c403865b18ca260c6748351196a1ed429d87e30c3209142778cab0006015e65f8cc6801b00344a5404592a21dd40228cab0f89014e55f8b450a161aba020c9510eea1e0c6558ce90cf900c64a3855b014500a62448128800b001445f84950b5a0422006c319172a252455f84ed16b61a645ce81570786254469c83670d7e0bcc320820d17522ec41c6894f05920c4c3c9898b0b1200344a3802b19560da44a2871903a60b041d68825115a0d2c0188029079e087c45e845100820344034832500e6149c22c844b007e0b9c0824041929218dc0fd807f012900a64a28319129234e41b381d312a21afc5ca8abf09da2d6c34c8b9d02ae0f0c179838d129e0b241898ba90f262ec44c5800d128e19041068589005632ac1b482c108ea05441a5802900622094020817502ee016422880528083251418c89491a720d9c0e989510d7e2e5455f84ed16b61a645ce815707860bcc1c6894f05920c4c5d487931762262c00689470c8208342c4802b19560da4160847502a21c641a58029006222b441283ad0ca601340298451119201641f486370262034420a803f01be15640de82eb057622fc0948057008204d41ab812b0502045202cc94902a20b241d6809504c201fc252851c80a7253c0a88475075a254428488bd092a0a4413f84230a5a0fa4053811a806325440158cab1a9a1e0c0228ce918de165465f85ff19661ac45e988c6805300bc187802908961d7a006c2c1063225240b78951104a0d9c35f8479129e05c41d782c904a61b1436381d308ea2514165805904ae014c22a80310eea23bc333839d001a01bc0cc86a7043e0be40198643024a00ec3ce40319292254469c83670d7e253c18c81d300b2014c22a82570e6213d4340838d17a62ea44a282c906261b9455f8b9509da2d6c34c8b9d17621e4c4c586f50462319456a82cb168e06244b6815707860bcc36f8641041a162438b84790b8235346558cb3020e00c41fd824b0e0500c64a78171075e119c12981d305920b041d6800d08a200c4305860d024a04a4019832a823709843f2400d92a220944a786bf02e205440e98475117a108c094860b001a1364092830d00661a2a083c35112a21e0c0228ce90d450166160894902de119c23c817102a20b241d681b5012a25bc28e40539a7225441b386bf063225244a782c908f21094160816f08ce20940b883af128a17040a8825303a60eb412b805311de199c4b782ee80a71cc44a4842506322e5455f84ed16b61a645ce8157078625441b386bf05e62ea45d8838d129e0b24189879313161bd45e986810462319436f8641041a162438b84f5128a1b9456a82cb168e06244b683510f6a11e40b785c102a2074c6558cb30a76081c02980590d4e087c1ff8213063a187a029c319172a252455f84ed16b61a645ce8157078625441b386bf05e62ea45d8838d129e0b24189879313161bd45e986810462319436f8641041a162438b84f5128a1b9456a82cb168e06244b683510f6a32ac659853b040e11e408d842508ce074c16083ad0c3e25bc094860b00a61144354405392a21afc23c83ad0582119c4a2894f12de04a41ea873102e225240b783af059217040a8825303a6041c4a482570e6225142e0894f02a20eb41c4839112de0f5409482130c860dbc029831d00ae0c3420183e285df0f54177821300b210bc24f8401061a0f7a177c1290c1600341aa84d905de0492083c213001a0c74083461f928a1b9456a8319172a353455f8ce90fc632fc4678cc70b8a1c7c2b48c6f0ac50b2e0e9894506960b2a08dcd4d12a21dd43c1804519d232fc08d43678c3e0c644a8882506ce23bc4a782c9128a17040b883ad08f200c433980948c3f251c4a285c1077101ae035877e81db03b44a8403188a200c404fc07f039e027a139c2730ff61fda2dbc5c1128916165ca8949157e13b45ad8699173a2b5437a87368af30f043ec861e823732ac1b48c6f0b2a16cc18f86b10b0a32cc6ae8d5f0d06331c2bc811a893f252424085b70de6127a133c26702491f364a387230f61185e69c8616859309f416447cb808e0bc23b5c0fd0ed5) (q (ReplayFast.packedGroup 6 0x14ec66382e9130615a2174c871048a0b742dc84df19d20e1c371801903fd0b9e4a584f509ca32fc5e98abf09da251400386e515aa057c369898d172a0f0c4bc84690b821dec5a381d50b1231bc46f8155016233a44a38d4d052625543b486590fc6091416e87a9198e260c08a42bd8a760af2149c94916b60a4a16ec9870b8a075c0f580b98a9a160c12c40b183e60e7405880b90d490b6e32c82cb83ae0af63f18189831207aa149c6810c710a46467860903df090410981ee84f31f5c1e042738cb208ce0eb87e303ea0626467812384261532069c23301a631940c4411d823a048c13942758f122542124c3bf0492174212fc4ed0d32252212ccd690da1091e6b484c68483359c2cb42379ace0dda109cd670da108466a08d50841334fc2f241fd98ca1b7a0fdcd6f12b1075e6b785b4838b35bc2eb41b39ade091a0d6c91f0b6506562bd85b2831f0da42d94155923e16ba0a7c57b0b6104ce4b38460826314f42af411b8a7a32d208ac96d1969041e2b1894a813f027c4a6410583a215d2066c1c51291016602c87368167057c0c740a7867a252200ac6e912910046008801480f711fc1e8405982be1582003c0070006253c02c8331099501664a2800300b2252c003807b010e029c4a5894500060164059800700f6021c2b8894f03a213ac43584d50c16093415b84f30641029e0538946816b205c3a040b38006001c03d894b010e000c0038331128a25244a7894b0c52251c001800702320ad403d875c810f0f344cb407b929601640018007128a01ec2b881550b9a0f4a03dc94b00b2000c25c84ab096a253c4a4807b1292016435f808680f701ec3d186110641029e32b83810779021e4a5804f000e253c00182b500b212e425b84a3128a13f428183ad079a0adc33582ab077208dc4a381fd023201241af4077900222ac2924059800e000c1988007129e016400184d503a20d6a02cc059010e25244a5804f129e12040038003128a0cc41d68733079a0adc335877b077212fc0e984eb02a21bc44d481a900ee0c82043c947129e10744a5405980b2251c4a48003000e253c4a2833109fa140c1d687191296120402783cd056e19ac17f877b0d1e1c0c11b871080b3253c4a480030232001c26a84fd0a0601244a582cd0902013c1e682b70d7a049417f807f0f21001e0038059016625144a3894d019a1a84053855b0ee6021a003c949129e000c00380b512960b343c580590e5a04cc15b83cd0166251438986ab129a1664382870d0b9a1dcc49280ed929a23fc1ec40b5816601643558931128902ce02c89450166253c4a480030232001c4a582c7059a01246b7878b0d7a34e405a40b3928e17043bd408d87ca148a003c059128a06c40034079929a25143ff87710b960374488406f92960adc1e6804f08560b3402482ab024a0a1c186817905ba0b6c120819505ad001e001894d00b2028455f84ed172a055c5e984e5197e252c27a8c6f195235344a7894916b6120434c83c308d225e42c683690b5e001c4e484b31ade34e405a8ce9056e20e418f84011aba316c2de88bb0579001e4a6800300b202844a78945011a25342728cbf195231bc4a584f5172a2afc276815717a625245ad869908d216341b485af078625e45ce800300b202844a287ff0c521dc44a38b47079a1a0428586f70b2a196432d8cb3198e02cc0eb894f1296252417e8291128e013c001894d09ca353448a824500f2133c2698d39119e01bc6b782b90a020d3c00381ac80f3251c4a480031a9a253c076894b12920bf41488947009e0ae428084fb069e06b411b807903f903b66b7806f1a72233a046c4fd0a06270c04689470b821dea05ac94d09ca32fc6548c6f129613d45ca8abf09da055c5e9894916b61a64234858d06d216bc1e18979173a01640508d4d128a1ffc31487710166251c5a386810a161bdc2ca865b0cb232cc1038cc7122a233c037408d9296252402783cd056e0aac1668733090204640248517050e049435e808d05aa0b7416d832905ae17b4174814704b206a2059c059128a18a44a48947129e252c1e682fd0526000c08c8103121e0492003c2370616001c186406f9a9a1714001894f128a15bc6b3824302f201ba053c6ab129a166438c88ff0cd21b5c06688ad03e620ec3d8865d08ae049c328826b06f21d2424586db0bb625da051c3cd056e1e2c3768481009e0f5c149830681431dd441288ef0e95021e4a6826b11fe1f3c2f0853680e7316c4a1406f8b3602ec1ca406b8166099202cc94b1292253c00183cd056e13ac0e8805680ab159444a8278801b254447589030a11000e55f84ed06322e54320815712a22514006894d195223bc3ba84e501422ea434b838d12922d6c0018699128e2e745d882f3041a01543c9898b0b120da42f586c50d8e0e74674894b18de196c01585951ade16c43264055929e2544006894d11de1dd4050894902a2096c41288bd010e084402a821f0e49015e435825e8007253c001841d1295000e0068ca9063225444a687750c422afc2768b9502ae1a5c4a48b5b0d322e741798641041a2ea45d8838d0f26262c2c48369128a1a0427285eb0d8e1b141ce8ce9129631bc2ca85b117a6231c3588cb30cde1f8c1228057168e00ac6b789830ada000a02bc9450dca2b5418c8951129a1dd4310838d175213946548b951a9a) (ReplayFast.packedGroup 6 0x132057c5bd0cde0b2a026c1fd19d2252c63784f50e7e0fac65f80b8806f251c4a28719115a009c4a6800300aa07442e08949129e13ac1dc8657069623bc3ba86c904aa0b3c17489b10f9e205c2d68453015e156408082ba804f252c001805503a2135401b860b0032009c28184fd1292253c1b582b7016a041400c82b700aa000c4a4836b03a2135401b860b004e140c27e83ad128a17044a7815109d612d409d861110c20a5c06683850099033606688db09aa0cc41d088170371041603a8385129e0b5c02687b680eb13540e884eb05ee1e941018074809b253c08c84eb02a207840e882d7043e10bc3d2830d0a66013415540b583a2253c4a4815109d6085c08c81e109020adc18a87bd009a011c01e879d07aa0f2417c80a582f6108201bc94b0006006401384fd0a0625244a7805509d605440f081d1000e25142e089470e321c0c39882170042088c1dc8b45157e13b43728ad502be1b4c3778bd312f216145d48b5b172a029c1c688c703fa060c2c48ce91a9a0adc01b894f09d605440e882ad0b5a12d446d88d510c202d4174403798de0ba469c8955197e0f243b481950d3e0abc18f81cb0b7a041c0eb81150579009e4a58b95000e2b5455f8055071a2f4c5ad8ba9128a1b944a4894f00060064013834b168e251c34080d30492097469c84eb09da057c36986ef12f2161405388c703fa060c2c4815103c233a46a684f5132e32fc1e482af006e31bc08340378ed204540b940278006253c02a84eb003207443b383ed075a0cc405281d1129205442758037007a252c082804d004d02964a380a5129505ce29d87e3119e084c0ca8cc7063e16f40d981f503f6358c2dd867a814b253c4a4815109d61ef401e839e804f009c329403793560b641678656803300644a285c3000600dc0b9894a806f25140018019014a00dc4a5407791fa01da052c46b0662253201bc019128a170c01b87310ced00de4a78055128a006423585c303b212ec4a48481014a054400184eb042e26c44d48315074e01342f7803706f61c541ea41d9928e1f341928827133102964a2801908d625340018331128a0064052894f000613ac23582e1129905ce38981d903b61ae40b987bd128d0c964a387cd07662402052c019128a1adc498401992962afc0038ad5128a1b944a4805517522d6c37a82a709da057c36986ef071a24b45ca80a713162f4c46381fd0006029400c857f041a16240e8894f09d6353427a83251292029400c800309aa01541b581d1129e13ac4a282b7072e0e1c174853f128e182c16b821f0f4a0bda192c94d195213943b183eb056e0e1c62d898318de0ba469c8689042a15b429f866f122a251c5a3820705ba1a0435642f7856e17a408187c685d30544398854f079e0b5a052c0550032253c69c8abf09da251400386e515aa057c36986ef0afe25245d48b5b0dea0a9c1c6892d041a2e54053898b0b12000c6a68bd3118e07f44a58c6f09ea25543b480a503a20b62052c94d195213944a0814f130619bc2b68207122a0b7426f8cbf0ad100664a285c3014a0c844a3894b0006128c25a8783102601540e889450b86253c4a4815106d618444308297056e0e5c1c381b9129a1ffc0b680190ede1db428782bb083d02964a5805517520e340038ad5157e2e544a285c306422d1c5e986e518b6251c4c289490d022d6c37a82a7014e262c46384d709da057c36986ef125a1b54098857f041a16246a684f5022a0ba402a838d157e001c56a89450dca25245d48b5b0dea0a9c5ca80a71316316c5e988c709ae13d42e18321168e251c4c2811500060dac4a784810d0207440a884eb09aa182c25482b7014a34e406686c50d8e0e746558055071a2afc0038ad5128a1b944a48ba916b61bd41538b95014e262c46384d709da057c36986ef125a1b54098853b0afe08342c482fd040e253c24084f51a9a31bc2ec8069047619ec43888cf0b8a09640d981f503f6358c6ae843308020c3c17b42e9929a32a4272856d18de0fac337823b122a137c12289870b8a131417441b983a22524275860b019a00a446a81030e6a1f02014c9490bda12041d881b900a200a2066c949090207440a884eb019a1df40818731079e102c023851c819b252424081d1019a06e4398863f13410c8628c83b9132a195a0d5c7a909de334c1b9898302b606aa153c15f054d0b9e12c81b305ce07aa185c1b31ac607ec0f5430783f606cc0f542e9842209640d981f505cf07ec69c85de80ab01543cc894480ab2514396805503a61df202ac94500aa17043bd405592960b9c174894f000601544a342479ac6091a17eccbf03290ba64a7800305ce0ba40e882d885e70b640e9898884670c7c11942ef8b7a1a12119c5bd046502e60fe87630cb21f8c12289551282331c3d489870b8a075c05c81f485d32514174879f128d0ba60038b5b0dea2afc4a286e515aa057c27686d312921a04099894d05d21394674894b195213d42bf8d4d17a626342e089790b0a1dec1068589168e0a4c0fe876307d632fc32c87e3048a0b743d48cc7128231bc4aa42e9928a02c44a642e785ce141c0014291863e1f8c14842e785ce32ac4a582b7197e2f4c55f84ed128a001c3728ad502be1b4c4c68b95078625e423485c10ef62d1c0ea8589128e1cb427a8d4d129e252414981fd0ec6063c63789551282))) (q (ReplayFast.packedGroup 6 0x19dc39880df1a96316c01340df88da13ac0a88481056a000c0f485f3080a17bc1ad803d099a1344444825702f617e2026c76918b6260c08d804c813b0ac44a2409187a602fc05e808709fa140c1e682b706620eb415a84eb0bde0a1c2e381c107ee133404880f5044e0aaa009c013017a0d0a039c07303622512039c09d1296252402789450e2601cc2e487030e622afc276808917a6253462d82d109ea000c1c984e5195233a469c83c50f9a2d6c18a825f1a961b9c4bc86d901be2f4c55f84ed04be1b9c4bc876318de22ea06fc3eb063e16f40eb81eb0a9a084c46787e3197e196204ec9450e2601cc2e4809d0e0613f42818abf17a6252c15b8ce915aa1b944a48b5b01b22d6c4a489450e26172434680b70f9a0edc65f8ca9129a139455f84ed0112316c16889450dca057c37389790db2197c1f58d39063e23fc00183c50e6213d41c986590fc618240eb81eb0a9a084c46786011a961ea42758151198e153c0a789410b4e135c140858f01b502764a5809d079a251403985c9025a0adc4a687cd1292096c05b83b7057e1bb407b833b04e217cc0a5820f095a18d205bc94d016e27c406f409d957e13b40448bd3129a01cc62d82d115aa2514372815f0dce25e436c85c9129613d4001839309ca32a46748d39078a23fc3e689490d0202744f880df0f1a163c65f8b4700da082c18f81a30cbe19643f1860903ae07d42a682130c021ea4663894118de1a2204ec073128a1f344a48681129a23fc00183c51a722afc276808917a6316c1688ad50dca057c37389790db217244a584f5072613946548ce90e261f3c65f806d063e02745a3820b0346197c32c87e30c12075c0fa854d042618043d48cc7128231bc34440df929a23fc001881d0a3e25142cc87130a26037432382a903661124318822f0c0603cc0a186ea813b000c4a28559013a24aa05bc003103a147c4a2894d0b321c4c28980dd0c8e0aa41ee8631045e1f44375408997520e342bb4073928a1c4c06f894b011233a44a280b718b62f4c55f84ed16b6097c0c186e712f21b644a4894d11fe000c40e8d39129613d41c984e5195233a427c8c6f128e2d1c45d841d0d02142c3b18d4b034632fc1f58659063e1f8c03940b78df2049c4a28c5b17a62afc2768b5b04be060c37389790db225244a688ff000620741e28d39072613946548713016e1ad4249899902222d1c20e86810a16352c0d1865f07d60c7c2de81d703d6153410988cf0fc632fc32c40db9752036a06fc6b30e0d036e4a38b470d0208aa06ccba901d102264a2871301121acc38340079a720fac0034089929a23fc0018335075625142e0851f0b321c4c13281270f9e02243a38805087e14d4224826b04d2036406f80e101ce036c2e74089928a17044a685990e26000c47f80ed0d9602220d9c94d11fe117a01fc03f083505ee1868298829f09340a2822d042d04161d6814e805b000c0168104800f0c7c00341739a720f1430488cf03ae084c0b2c54d03d5008669c83c50041048e3aa8d39078a1d34091414f856e1eea09dc769035a006418f8cab0b7a139416d404d8a761f8c0d68cc7063e16ec02640a59a720f1430486010149048e10982090615044e4c385c5038a07ac1b183c50425043e26b8214820b23fc0894101903a08ba039c94d09ca32a403982dc819b180409140b989ca053a003c6590fc6001a05acd39078a233c30480a4815f19a40b240a5838a084c37e4089928a043c33c405599aa1ea2026c6090c0207ba003cd39078a0bba001c0070006141c0038003129e0f9427584a90006001c283894f0006001c1f2894d1296148c4a4402791761a243b481ad004e0c7c65585bd09ca09ca016c9450e4611ca010c67b1ac60082013c94105fa14ec11940218b8a09641834007800607440038731128a008438985c10e0500663b4894105fa14ec1484007800601544a48abf128a001c3728ad502be13b45e981830da61bbc4bc8ba916b61bd4153802d0e7216240138019129631bc46f894f1292054418a84eb1352011c65f8d39086613d46748d4d18b61a243b48195063e16f40eb81eb0a9a084c46787e30cb216042728cc7006f32ac4a0402d928a008438985c1005a1cc4381402d8042252402a8945128e253c001815109d6085c45687130f9a009c2e081ed09860fbc380867f113a1b3c3b5402780420ac44a24021929200843408027129a13946548abf09da251400386e515aa057c36980550dde2f4c4bc858517522d6c5ca80a7071a231c0fe81830b1200b41a58b4701a615740a7800715aa2afc5ad80551752251437280d3003233a46a6894b18de13d40838cbf128215b432c8569122a1ea42ee8245130e08442e282e6805b000c010894900aa253c275815103c2074410b89a9079e0f1c4a7894902a2252c24082b7062a0b5c02382f907920f2c05283d48043009c4a684e519522afc2768945000e1b9456a815f0da601543778bd312f216145d48b5b172a029c1c688c703fa060c2c489490006253c275815103c207442e0801919d235344a38b450e3200dc02684fd0a061c0c69c802d0e621cbc395854f042e02241128021090a1d8c16983eb01a60c7c4a080ae809b00dc013894d000e13946548abf09da25143728ad502be1b4c02a86ef17a625e42c28ba916b62e54053838d118e060c2c480191a9a) (q (ReplayFast.packedGroup 6 0x33a400183c5014a17a46a58cbf129631bc27a86891a7204ea052c01900c213544a381d10c16252403b825b1296021c05284ab079d029619883ad0a1a0adc043824d096a169c29780f8810707440414091814a000a03bc019172a2ea455f8b4703f2193c1c687b91316316c27681570d2e24b40488cab0cbe1b54320820d0db233a44a58c6f09ea2f4c34488c705fa25044c1853b09de1f8c1228cbf00ed02462728c5b00320e3455f84ed172a055c34b8ba9168e07e4327892d0f72262c36a8641041a1b64674894b09ea2f4c63788c70d1224cc09880b9023614ec3f18245197e331c3d4807799d2316c00c838d157e13b45ca81570d2e2ea45a381f90c9e24b43dc898b0daa1a244a3894917a6231c09884f51266046c29d87e3128a1b9456a868100062d6c2f3812280c325340018285129a01844a584f5195200641c68abf09da2e540ab869717520224327892d18b631bc45d8763197e139432c86410b0e1b640c780771292000c5e9888b0d1225046638915048a024404e8d4b02e502a6187825b049a1c843d1815308f6151204ec25b12960744275824f052902464a2800311de123436286c7073901de4a68061129613d46548019071a2afc2768b9502ae1a5c5d480890c9e24b462d8c6f11761d8c32085870db225142e587ff00060f1456a80670dca00544c586890172250465f84e502da331c33789150ede1db412289af0072137c2b4898317a6231a030c94d00c21674001406796b61bd2030cabf09da00645ca81570d2e190462d8587195225341c68ba900060f14272806700ee1b645e9894b09ea31bc45d876307d60224327888b197e0182044cabf16b6097a041c3cf0f6e220c387407797a625e2039cb95157e25143728ad502be193c1c68bd31115019e0e88c5b129a25240018775121601cc12d894b056e013c1e681e700ce12d425584fd0f460f3c02b8071029e0a5c17f84870ce215044a380a902a60124297808304cd019e654894d09ca00643ba8abf172a316c0398cbf128a23bc3e78ba916b6097c3278067129613d46378c5b00320e3455f84ed172a055c34b892d11761d8c32c86410b0e16340368ce90fc609144a483cd04b6000c5e980130082222c6a586891282331c3d48987004101ce4a28019129a13945ca8ca917522b54372894b18de32fc3c98ce909ea00641c68abf09da2e540ab86971752057c327892d11761d8c32c87e3000619042c386d902aa09144c586891282331c3d48bd3118e24cc2b485dd0245019e001886f0d8e1b144a28947115a0c6c2298559135e0e2c3e9826b0c06199436e406199d222ec3b186590fc609144a180398b7e075c0f58d39019900b605d80e28033006401689450d5624c2016c9450032172c0ec8003003203fc4a5802d083a352c6378abf16b6097c27686e712921a0440e80390d661ad44038901168e142c06a8ba912761d4446f84f50da615fc106858d128a0e74655876318b61a2417e8d39128214ec10381730a3e15ac38980770b9619dc39582a1122a32fc6634039928a24c400c402d929613d46378abf16b6097c27686e70da615fc4a486f515aa251437280b3041a163400c8003103a316c45d8ba9005a34e407f84f10b960adc1d6803903a61acc35a8807073a24046558947168e1d8c34081490d120bf44a0853b040e019c37d854308de23744b7806117a6036c06781731a960f543784067928a0064001881d18b631bc4a48b5b0dea2b5455f86e5016622ec016894b09ea097c27686e70da615fc106858d00721ad4359839d19561d8c4038901128e1a045d48b4702921a2417e8d39128214ec10381d309e20eb415b881301fe172c45c852100020a042d3830900ce251c19c810280cf2f4c06d89830ada033c0b98d4b09d600a4042810a80c332fc6634039928a24c400c402d803225142e5894d0ffe02da00cc319128a06c44a285c10006251440e8019128e1f3419f83b9058a03f4367858e804f0c3c01c80668033252c27a8003128a1c4c6378abf09da02245e98c5b05a21634039868d013a252400c825b0122352c34083c51a7233a45ad825f0dce25e445d80df003201cc4a583d301ee000c4a28713004e207434683cd1292013c12d82b706620eb4456870b03e2059c17f814b028a0934143813504fa00b403040df968e142c0d18689197e04ea00ccbd3157e13b456a89450dca057c373897903062d6c4a480d90b12252c27a80030e26027440e83c51a7201cc67484b10cee1cc463788df18b61a243b4801916b60adc27a8003128a1c4c013809d103a0f1469c84fd0a06252403983ad17a633a455f815109d626a40a780df197e2afc276815f0dce25e463788df0306162400183c518b6169c3448281009a152445680da81bf13b40af86e712f231bc46f81830b122d6c674869101b6316c26b8cbf009900666a58019195602e418f85bd03ae07ac2a68213119e1f8c29d81151306036c33488ad005a1e6c20c409d8d6e1754380402797a62afc27680731296021c56a89450dca057c3738979030632fc19884f5175233a400183c5013a31bc1a9802700e6252c0438ce9075a0cc44a482b70dc216dc1cf817f079632fc06f4027968a145462d87391a72009c6a584eb05c1037e69c8abf17a62b545ad89450dca0364276815f0dce25e40c1835318de027400183c509ea) (ReplayFast.packedGroup 6 0x226a014c94b049a0adc03882ff052e121c2a38843114500864a38019000600fc3c1845d00c21354305894b002a25241d682b7078e079c198802909c612bc255852f106609f4010402992960adc00a83cd1292013c001803f0f06117412d8061079e053c17f8487016e0112010c5a70c1e08741864015807e008400180411292251c3408b4700322e545d48abf15aa2514372815f0c9e0e340108067002a262c62d84ed02ae1a5c4968003050a32ac32f802916b613744a58c6f12aa260c27a80468053008401f8951005225142e183208083207418b8623086900a600c838d157e13b45ca81570d2e2ea456a89450dca057c327892d0c8208340108067002a262c2c489490006251c5a3868100520a1462d8cab16b61b5432f84dd09ae043c17e853b048900a64a489470d022d1c00c8b9517522afc56a89450dca057c327838d0042019c00a898b00060a1462d8cab16b613744c1810f129631bc2b684f501222f4c034402180320e3455f84ed172a055c34b8ba915aa2514372815f0c9e24b462d8067002a262c36a894b09ea31bc3448769197e0084044898317a6231a010c94b09ea00645ca8ba9157e2b544a286e502be193c1c68067002a262c62d8c6f0d1213b40ab8697125a1b543b48cbf006e190410686d905fa09144a58945007e000c00c881d172a2afc5d48ad50dca019c00a802100ea057c327838d1316316c637868909da055c34b892d0daa13d43b48641041a1b6417e88ad197e00a45a283f50fe62d6c34883c5007205cc6a5886917a632fc55f8ad5128a1b940af864f1316316c6378689118e260c08a8cc700ad00a627a803f00c2252400c838d00062f4c01488c71a96260c08a80890a76010203acb47128e00844a2803f0006006462d838d157e13b45ca81570d2e2ea456a86e502be193c4968067002a262c36a8641041a1b644a584f500c225245e988c709ae1da469c80291a96261408a853b00ea251400c8c5b071a2afc2768b9502ae1a5c5d48ad50dca057c327892d00ce00544c586d5129613d44a38bd3118e135c3b48b47130a32fc044407582e60bf41034047997e0222014c3c7056e13540e8860b00060b6427583fd056a12042818397070e101420880750f6e053c27982388043000c28f803f1026018426a89450b862074312878312160eb40528021115a0fd438c86fb0eda13dc25e82bb03ee178c39583450ff60a0c19683310116156c2c5810b06020a04145829b0c2601f2010c01900c213540e889470c1625243408b47128a00fc0018c5b071a2afc2768b9502ae1a5c5d48ad50dca057c327892d00ce00544c586d5129613d42e18813014a32ac3b183ad0c82083436c851f06622f4c463898518de2d6c26b810f0ada08ec03482fd0a7621c41228d39024618040108d4b02a213ac15a8481197e086c6698cd502b61f6c3ef85ed0052040c24d809f0e06011c2c840a58f06000c4a2886f0ffe1b143bb40378cb214ec27280368113045429d8cc70519015e65f89450dca2b5455f8057197e204c4a286e515aa000c55f84e50906137c188820480af32ac2b4806905da1262020c24502e500fe4a48019071a2afc2768b9502ae1a5c5d48003103a19046748041115a00fc0528cbf129613d415b804f079a31bc2b9859d028202246558b5b0c9e24b4106835318b622ec3b181ad17a6222c34489410a76331c3f1824500ae006401f80030b3a32ac4a584f5071a2afc2768b9502ae1a5c5d480890c9e24b402080a5056e31bc62d88bb0ec6252412d881d115a228402783cd0ae60bfc1878bd311161a244a0853b197e19041068353035a33a43f18245198e059c04881450ec1015e5a2850b016a02944a4894b009e0f340018041007e254415b88ad103a15cc0a082ff061e0f5445084271a961a5416687c900ae1dfc22e40b5822613bc3c387a8814b252c65f84f5157e13b400c8b9502ae1a5c320838d17522b544a286e502be193c496820d06a631bc01f8ce90006316c45d859d19561e4c3b1818f13161a244a0853b198e1f8c1228091071a16ec4c18bd3118d021e2f38569003a21d40ff85dc807f018400c804119d225241c68abf09da2e540ab86971752000c40e83c50c820224327892d041a00fc043894b18de0d4c04e84f517a6352c44588df197e34e409d8c5b0d11021e12d833103a222b44a582b7009e0f340f38087074612ac2b987a3029e0bfa01fcbd300322e545d480890c9e0e3400180410f26262c55f84ed02ae1a5c4968c5b0daa252c27a8c6f0d121da4320820d0b1225141a58cbf032a170438c80a5168a1b9456a8b5b00c20cc426a8ce9118e260c08a853b198e1f8c2dd8245007e07444a4800304421bc46a58987004100fe01f85e7024500fe15b83ad128a0b4c0e3862b04fe00fc17540a580060104456881d0e8607c44a5801900c213540e8860b129201044a2834b00ee0fec0c281b480ef093427985ed025211c40c388dc8083252c27a8019071a2afc2768b9502ae1a5c5d48b4703f2193c4968c5b18de22ec4a48947014a000c2ce8cab0ec6190410686d9197e06b403080770126096c0208d4b19d22f4c4458689128214ec3f18245016902de15b806107ce2372052cc5b00320e3455f84ed172a055c34b8ba9168e07e4327892d128e01dc4a48bd311161b5403084d50092024c320820d0db2)))) (q (q (ReplayFast.packedGroup 6 0x1cac40087fb022202bc21488f9022e2572045c0090059020e00382b9120e039444a890e80f7001c03783310cd2000c30188530aae0a0408284450a7101d6063834680e30cc43ae406f92a20ac44a2402d928a0324016406b848e358c11b849703d501864aa806080cf31bc2ca406189ea1da202ac2410cf6015202bc24100ab091c02a40419a720f1402040558a9a07aa026c955008b13d44a040418cf609041238164807f32fc056893e80731394337402984f215e2013c00700060544207819c8047251c2ad852a804325142e18813000e22440cf401f9a96006e4c38d39078a1c9a00cc007128e05bc2128649033100564a2855b0045002e005801384be06fa003c007056e252a003c00700262542003c0070032008400f8015128a172c314801b128d008e3168268803f253400380150162251200dc1d10046006c21c89a0800f251400a80070f3e251c01085c1003200540e8843907f5004e4a285c10dfe0052003c015128a1e7c654894d09ca32fc00c894917a62afc2768b9502ae2d1c0fc8469000e0d4c0368c6f0a06270c4a383c7002a000c00f894b009e17ec1e684f519d2074462d8013128e000c17d832900dd004e6a58038800f32fc00c894900422f4c55f84ed172a055c5a381f9078625e4234801f128e25342728003002a17ec4a583cd195233a417680131a9631bc1a98b5b0a1601042ca8006803f2534010813d002a000c40e89450b82245c0f9801f115a1c64161831b04d60e0c0938559033618ac022401f802a00844a5894d197e13944a48003003217ec6378abf09da2e540ab89450dca2b540af83c3195213d417683c5168e082c2328bd300b21d64234858916b601b4013401384861bb41d48119028e01ec1e380490272007c01185ed00060e6400985170bde057427084090826105c0b48277046a0b7c16a88c2804300544a280290c5200a400a86270042252c1e68949009e006401f894700060054360804d00920eb41988055049a0bfc243881d09e604a433688dc80ab02141dd82010d79013601489450162005201fc029007e0054314894480831d5c39c403f804200a44a584f5129a31bc55f84ed00322e540ab8b4703f20f0c3208003002a316c2c3858d079a13944a389490d02026c3d98ca917a625e45ad88bb0a161d8c3ab873907d61a244a0866f007e352c65f8cc7122a09140b9403f80920b3412186bd009900a601480150f3e2512014cc5b197e00840148951007e2afc2768019172a055c5a381f907862f4c4bc8c6f128e2524340894b00aa2d6c28587570ea2237c23483531a9613d40018ce9078a1a24020405586620eb408c8764807f32fc654894d09ca2afc2768019172a055c5a381f9078600844a3802912a225245e9897908d20d4c0368c6f12960f3427a800319d20f140e88c5b11761d8c32c87e3048a00fc4e1804d1a9616f40eb8d39031100fe001895119d200fc6a58006809b012408c82cd0f420b5a01fc2430232028a01cc019172a2afc5a381f909da055c1e1897900060f1445d87630cb21f8c12285bd03ae07ac2a682131a72233a014c0150f322512010c021128a170400a872d0e321c0a013c4ed172a055c0af83c312f233a401c863912a9008601480211a9601344a684d5128a009c2e18015066200fc17983870e5a252402f82d6809b009c4a280b10029009e4a58947002a16ac0108d4b003225140138947129600645ca8abf128a1b9456a8b4708ca13b40ab815f07861d64320820d06a6015465f8c6f19d213d400183c517a6075446f829312aa34e40264027929a1cb42e089490902018440b85a50c3a18cc013805702b101860108d4b129a006416b805789aa074430540398b2a19643f182451282331c3d4803880ab028400a404783560152010c021128a005439687190b821c0a022c31b0006144417a837d0f1e1e5c035402992a200542d58003128a1cb42e0851f11c2186c475849b0549008655f89450dca2b5400c8b95168e11944a384ed02ae057c1e180030c82252c63784f5007e1d64106835317a6075401088df0ed20bf465f80370526260c69c80890051010669c813a807f25143cc80148043251455f801915aa1b940ea80208053081c0b9402198b61a2200ac03f000600840208019000600fc0108b5b157e00a45a2850b09da2e540ab86970c820e345d4825f0c9e24b410688ad1292005412d881d128a07444a584f5009e172c1fa871918b631bc1a982cf03e222ec65f804500360bb40a2821f053e0f3c4af81a90de216b423d898b0062352c34481ff0ed20bf401b8bd3064208c44c181150112331c12282dd09be15a43f7859f09cd01164a28021007e14fc4a480151296000c45683f5059e20740f88691009e074403083ad013a0f343f787f30b3e0d3417f861503c602a2014c003007e00840208019000600844568949002a096c030881d03a21354305894b07ea1a4416781f102ce051403b40219296018400c802112a213540e889471292005412d8003103a0f1c1e682b70052051409c83cf02ce08740418709034d00a64a582b7002a25244a3804900c2006404983ad009e00844a881d109aa182c12d824d0b4e13cc13e85ed02d60492010c9471292005412d803f00c2000c00c881d0f06242c22e894b009e008419383170c461144403841d0c160f34014814502ce) (q (ReplayFast.packedGroup 6 0x32a40268cbf0072015200cc12907aa1e9400c401597a62afc2768009172a055c4a286e515aa057c1e1897918de002c003894b00562d1c105805911be34e44a3868108d20d4c6a58003078a08c44aa80610172004c654804d0072081c2de8ca91a72000c2728d4b130615b448a88cf0082137c65f85688027002c003894b0a46111416083ad00121354003802b128e0744305806508fa25142e0866112de092c2f681c90e05002e00382c1129a0eb4198800b00260084182894b074a02fc05e83e1084a00544a340218026253419883ad1a96001c160894512960084009894b129a002c00484d506620eb400382c103a200544a385fd08ce182c04f839b003204a2010cce9015605fc3cc894b129a0cc41d68007058200245d48073006a2f4c55f84ed00122e540ab8795078625e46558c6f0b2a32fc2348353129613d446f81ad071a2ea4003847d15aa253426a8003078a1e4c463804d0a761f8c12285bd004205bc1248425009606ec0c68056804332fc663894516b61b940048cab17a62afc5a28047130e34e46638009071a2ea44a584f518de32ac00183c5172a2afc62d8983008e021c0104035928e119c01a842480af062c34340218cf601aa00ac813128a18943c180030a3e207c4a68331075a0ee44568519070214fc46885f7085208a445a86450b421f9413d8375071610f2009c01300ba2532009c94d0016135419883ad000e0b04009894b08fa016c4a3846705460fcc00a8007128e119c2fe89450e5a252c2d58003103a253440985a3063a225c3c284391312017c15984070d760cdc09482f1025a026438e4015815600d2009c94d09aa0cc41d68d4b000e0b0417081d1099211ec27484e3088a113422c894b0026092401a80150012253430580070582251429f8731085a01da00ac17f0f56012a009cbd3157e13b40048b9502ae2b544a286e502be0f0c4bc8cab1752193c1c6888b18de165465f84690b12252c27a88df035a000c69c83c5168a154c463804d0a76081c2de8057000e0b044a683ad0006002440e8947115a005465f894b195631bc5ca8ad5157e2514372815f1752193c5e9838d11162d142a988c7009a331c2768157078625e42ca853b0e3213d4409853f16b61cc40098731000600241e28abf09da2e540ab8ad5128a1b940af83c312f22ea4327838d111631bc2ca8cbf08d216244a584f511be06b469c8553118e013429d82070b7a331c4aa85ad053e316c4c180890ad2233c24c8040802701b43f48021002625145ad800300120f145e98abf09da2e540ab8ad50dca057c1e189791956193c445859508d2162446f81ad1a72081c2de894d0a360ed448a87e506ba233c13f80850082071c62d823e80271f0c3a9801280db204c3e081090025015e67487e3119e015c33d898309dd017600384d5066213241f883f30eba252a02dc79f1289012e004894d09aa001c23c83b1013e10ea01ac009129a13540e8860b0492001c2fe809f07c20064019860d065604a2010c075128900564a38003128a199414d82810095004e4098945128e1c6422483db12de014406b817d076226cc09581350069002e00389450b9a172c39e40099296001c03780090a0e33a4001894916b6002c4a4800700de002428389450b820c144cb88170042001c03780091292017469c82c71a96000c1e28abf16b6097c2768bd3128a0c144c681830dea1b9456a80b301b2162465f8ce909ea316c36a8013000e017423383ad057225bc03785071292058c1f983f1128a11e40b78003103a0cc42e0847d0e2619a401588ad0772150c216812900b60a042c7801510a1004e06d84d70ed20bf401b831f0fc616f44678013195613941c980570cf61ea466389830229004e4a48009000e01bc1638d4b1a7233a465f8abf17a6251418286e516b61bd44c68ad501b202cc36a84f509ae1da401b87e3119e000c1e2825f09da060c2c482fd063e16f423c85c108fa043c66380708017253465484e5072600ac291808d128e0fc41f98d4b010634e456a83c518b632fc55f8013168e142c12f89470d0204cc0058587128a1b9425080eb0db201b418f85bd17a626340d180db0cbe043c32c8055998e1f8c3d488cf00a901c64a4800702de2514158854300ae10b43b0867a80bb000c40e806f000e141c4a28713128e19a445686a10caa01ea010c08b04dd002603780070a0e00844a480790012001c233808f00de0ae40b183f107e601c2004c06f000e141c4a38949128a023c0108079000e14fc004843700b9023e4a280210b2625343e987ff0ee20f7203cc0cb017603244a285cb0c9600244a2881300f9017601089450b9601bc03c87e70fd600b4218805c80f3251401085cb0e26191a02ec999000201c2010c9450e2600844a68599000623fc03c826d066a0e72010c06f000e141c4a285cb0e26000c02e85990ffe0374010810080bb001c0488479129205bc4a285cb0a8606d403784250572119c247814d128a0d2449886b5100e172c38987030f0a01bc346800707e60fc41f7809108ce0ae40018331075a25bc094805b0502148409680ef024a155404786030aae223c1a0815304320ab202dc68d05ca016c02e8033093a04940478780802b1b3400a8602812325244a285cb128e0ee429f83490d6a0024403843100060eac4038945128e172c38983370a3e) (ReplayFast.packedGroup 6 0x1c1608467004234e46558b5b12922ea44a286e5129631bc23c859500920c7c1d680171292001c4a589450b8205bc22781b50e621c0a00bc0ad025209fc09f8097006632fc0538659118e1f8c0268cc70f52007c22a82d702e20a3c1bf809e802b2d6c4a4806317a6014a008c949000e11f44a28cd319aa0dcc28d836d006211c2002cc6f00122e5402a857d00c61a5c02f838d125a08344a286e516b62ea4001806d129a001c4a582b900160044053898b0b1232fc4a48ce90b8211f427a80051a9632ac46f8017002a1f8c1228bd3118e0134663802308f200643d4801a80472f4c4a5800300da2534004800b09ea2e5402a857d00c61a5c02f838d125a08344a286e516b62ea400382b90022029c4c5858911be005c00a8ce90fc6091456a80051a96251c5a2802319a633543ee836d0ace003c00d4023928a002400380631296000c036894d001632fc655805f071a1b945ad8b9517520ae400880a713162f4c463804d198e13d402a857d0d2e24b4106858911be005c00a8ce90fc609140028d4b0f52006a00cc007129205bc4a28cd319aa0dcc0ff80ad0fba0db42f680c5085a0ec439887a6802b002402a80630d2e017c1c6892d128a1b945ad8b951752000c036894d000e252c15c800b0022029c4c58cab0b2a14ec0268bd3118d003e655800900c60e3402f888b172a2afc5ad850b046201345d489450dca041c2b68c5b00d100164a5894900c605440038477000601b44a68009128a0ae42e0800b04a60b24007801500ae0d2c002801902ee05d422581a104c21a4c03f803d007605fc1fc8409082e0a7402d8303034a256a00cc0090016000c036894d000e25241648063128a00541a5801919d213d45ca80550afa1a5c02f838d125a083455f8b5b04be1b9401f858917a62ea415c8011014e231c0fe80171956019c6378955006e1f8c0978cbf009a331c456871902a211dc02581af005e00c469c81ff0f52180403882090bba260c2b440058016000c036894d000e25241648063128a00541a58019115a015c38c83ad057200442e0815108ee0644128882903420254032817d035e00bc298800500a200c406881bd00f9006600382b9000601b44a6894900c605bc2128171004e064404a4015801e000c036894d0012002c27a8b9500aa15f4031869700be0e34496820d157e2d6c12f89450dca00fc2c48bd31752001c15c8011014e231c0fe80171956019c65f8ad519d225240258947168e17f42338681080e034c69c80ad008a00dc18f8cc70fc61ea43008071041217744c18568801f25142e0824b001e1cc4381400f8496000c036894d000e252416483ad00160ae400889450b82018c0a884770032000c036894d000e252416482b9001600440a88477001e001c0318949000601b44a683ad02a2073c03f8333007a00ec20b829f04c608840f2835904fe0052007c1a1012a00940d7800f02e2010c04080c108c6060406140198322094441481a1012a01940be81af005e05c40e68531000a01444a380d1005a22b40de802302550046003843700220dc2005c00b003101ce0058288803f002c00f401b8016006a006c00b00190016005800480e3002c086406f80160c9a036c00b050901ae005885c80cb002c2a540478016011a015c00b0055010600580408073002c01c4063928a1704005827480c317044a2405f80122e5402f800b128a1a6c5d4405f8c9e1e544a4405d915a04da01bccbf006d00fe5ca8ba9071a00fa01bc71b006d016e3318322802f32fc00b40198ba6006200bc155035a139400b4021804233a2024ccab197e063a01fc64f0091007665584ef130608c400e82ed007d00d60e6803480932f4c44540358c76110200cc003128a006401080068033006418b8035100e016c3d7800d0b5201244a38719115a10a411e88b712ba017407d853e80bb14a42fa88490a4100564a582b90029016e08f81210239014e0048052804f009c4a4405980121aba009c4d50026254201ac0350c450116022894a809b01344a540578b82198a02ac009172a2afc276815680970f140014005800a2542024c62512a1011e1c589508083207c4a8403991da254201ac83712a1002e005800680570aec4a84021928a000c00482c108ce002c4a8881f12161e0c4a4816f0b9616741718361129a074c22883ad0c16252c23e855112de04a42f68063028a06bc39887028017141c005401f803e253a00cc78312a100563e581288027207c303400b9292004c198894d0016001c046894a8027252400580071296132c046894c801725240058013000e0b044a58097079a00ac29180650e8a251c1f883f300921af428b812504e2206c0bc85ed1251004e00584e51a962f4c0018009078a2afc2768b9502ae001c4a28ad50dca057c23483c312f2004c43780a10d8a1b1c5d4839d129601cc67484f5005616244a38b470d02082c69c823103fa31bc4aa806101720c7c2de8983022a00540038003001221bc4a58523095e129c222802b0bfa251c05081d305820eb4305896f0031005601c8ca90fc615b446787a90cf6091c6b1823703d61efc2ee8cbf0ad1004e0018009078a352c003800b129634e44a28015016233a45e98abf09da2e540ab86e515aa057c1e1897918de00ac5a3820b00b2237c2348353128e0a4c030895501720c7c2de84e50026))) (q (ReplayFast.packedGroup 4 0x81c223845b001618bc456839b19d219943f180110026007c3d48cbf198d004e4a48945000e003c4a380630696005c01587190bea004c23e8151003200840e18948804300bc28e401b800600240318abf16b6097c01f806d1956250462d86888033003c4a38945000e005c0158559025a000c38c894900da253416487f5024a01743024017928a170400783b9128d004e4a285c1001e03c44a3400f9a72000c0368cab129a25240048b9500aa15f4031869700be0e34496820d1752001c55f894500421a0400b81d3039a073c5e9806111160ee42c48b471242231c0338049063e252c63784f50026013456a853b001e1f8c2f8801f05920252009c007000a000c039801703a61414036894d075a13fc020806b00c225141dc8013039a25240b78467121e096c027869d006a1ca4361808503ba077c1b28196802f2524003816f004234e4001800500da32ac4a68b5b00122e5402a857d00c61a5c02f838d125a08344a2804b157e2f4c2e082c11116162400b84d909b614144a58c6f09ea11f423c859500920c7c62d8689128214ec3f1801b009e2b5437a801900b2260c260860100e208242ee8cbf0ad1006e4a58949076206dc3d5830d07920bfa00bc003000a01b44a680630012182c5ca80550afa1a5c02f838d125a08345e9888b0b12) (q (ReplayFast.packedGroup 3 0x1804189801300e22b54023820900520582005cc6f09ea00240318abf16b6097c01f800300da32ac4a08c5b0d1100060018007000a0044000800f128e251438c8bd300da25340048b9500aa15f4031869700be0e34496820d157e2d6c12f8b450a1600fc2c48cab18de1654024894908fa13d469c804b08b6002c456834b19d2316c18f8689128214ec00e87e3003e18040a88313092201c40178ad50062082400a81ff0bba32fc0c94011800e001400b800f128e251438c800300da25341d68009172a01542be80630d2e017c1c6892d041a2afc5ad825f007e16246558c6f0b2a012427a82b91a7200ac1a5801b0a76) (ReplayFast.packedGroup 2 0x94b000e00140058d39000601b40048b9500aa15f4031869700be0e34496820d157e2d6c12f800f168a142c01f8589195631bc2ca804900020e3c18f845b088e14ec3f1804100ca01bc01c800d09ea0ae44a3894d17522514372804b075a0cbc5e98cbf18b625bc28f801d003e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000820008050000800440080000000000000100840200004a0000010000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000820008050000800440080000000000000100840200004a0000010000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000820008050000800440080000000000000100840200004a0000010000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [28, 53, 55, 58, 77, 86, 91, 100, 159, 170, 174, 187, 204, 206, 215, 229, 235, 250] 0x4000820008050000800440080000000000000100840200004a0000010000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j17.mp hpred)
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
    exact (j16.mp hpred)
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
