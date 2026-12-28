import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1822c457831)) (.fork (leaf 0x1ae17c2b817) (leaf 0xb6565234))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1da3a472865)) (.fork (leaf 0x1021f43d85d) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a23346584d)) (.fork (leaf 0x1d21e434867) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x13a26c4a88d) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x17a2ec5689d)) (.fork (leaf 0xd619c31843) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1da3945686d)) (.fork (leaf 0x12e25449883) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1e61d439853) (leaf 0x10960b414))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xba15426845)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17a2d44a835)) (.fork (leaf 0xba1542681d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ce31c53867)) (.fork (leaf 0x19623445883) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ea3746a855)) (.fork (leaf 0xda1ac3284d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x12222408809)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x19a324628c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12781e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1722644b889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ea1d432835) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1be36c4f89b)) (.fork (leaf 0x17a2b45288d) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 90 [94, 74, 26] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e62d459893)) (.fork (leaf 0xc21642b819) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x20220438841) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1b6354698c3)) (.fork (leaf 0xf61bc35863) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x5702e)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1ca1d432863) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf21d439855) (leaf 0x10e615428))) (.fork (.fork (leaf 0xe214426811) (leaf 0xde1ac33863)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1762cc5589b)) (.fork (leaf 0x1021842e859) (leaf 0xce595242))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x11318d) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1be35c63857)) (.fork (leaf 0xfe1bc3384f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x4207c0e81b)) (.fork (leaf 0x1c22844f891) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1131c7)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762744d88b) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1378be))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1be36c6b8d3)) (leaf 0x1de2fc5782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1822c456831)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x2022043f87d) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d21a432849) (leaf 0xf15db256))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023c460881)) (.fork (leaf 0x1ba2744681d) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x17a2d45689d)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1131ef)) (.fork (leaf 0x1aa2644a893) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1e61cc31853) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc214427811) (leaf 0xb215c2a853)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x17e2f45d8b3)) (.fork (leaf 0x1be17c2b84f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19a2744688b) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe21bc3582f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x7a0d40e815)) (.fork (leaf 0x14227c4e891) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1ca354668c5)) (.fork (leaf 0xd219c23827) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xee1cc33857) (leaf 0x1368bc))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x17e2c4578a7) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 88 [86, 96, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ea2e45a8b3)) (.fork (leaf 0xc21642a819) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ce38c63867)) (.fork (leaf 0x13224444809) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b635c69893)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x2402803004003004)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x18e31461883)) (.fork (leaf 0xd219422825) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1e638c59873)) (.fork (leaf 0x1ae27c4c897) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1ea1d439835) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1da3345688d)) (.fork (leaf 0x1762bc558a3) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xce19431823) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1d239464869)) (.fork (leaf 0x14224447889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021c434831) (leaf 0x105e04406))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x7e0dc17827)) (.fork (leaf 0x16629451883) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b234464889)) (.fork (leaf 0xd219c32849) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1d2394718c5)) (.fork (leaf 0xfa1ec3983b) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xb255d2b8)) (leaf 0x1822c4578ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 90 [89, 92, 122] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1822c4568a9)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb8569236))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1ea39452865)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1a23346284d)) (.fork (leaf 0x1d21c434865) (leaf 0x12b826))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023f460881)) (.fork (leaf 0x17a2844e81d) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x17a2ec4e83d)) (.fork (leaf 0xe619c31823) (leaf 0x124898))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1e23bc738af)) (.fork (leaf 0x1a625c49883) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235464859)) (.fork (leaf 0x1e61dc39853) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xee19c2b847)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1722d454839)) (.fork (leaf 0xc217c2b81f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21b43284d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xda17426845) (leaf 0xba1340e80d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ca354628c3)) (.fork (leaf 0xee1a433863) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1b22644a889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf21dc33857) (leaf 0x114e22442))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1622bc568ab)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 88 [86, 84, 96] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3642e85b0b416628849032)) (.fork (leaf 0xf21642b819) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d239c53867)) (.fork (leaf 0x18622c41803) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1e6354698c3)) (.fork (leaf 0xf61ac3182b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x73066)) (.fork (leaf 0x1be2844f88f) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xea1b434865) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x114195) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xea1cc32855) (leaf 0x110619268))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x2023f44087d)) (.fork (leaf 0x15e2b45582b) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x10218428821) (leaf 0x122894))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1e23a4728c9)) (.fork (leaf 0x15e27c4788b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1021c437869) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1422744c821) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1d232463889)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1b62744d81b) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021e434839) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x1ee3cc738e3)) (leaf 0x3b8580af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1762d4598a3)) (.fork (leaf 0xf21642b855) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d239c718a7)) (.fork (leaf 0x2022043e879) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ae354698c3)) (.fork (leaf 0xf61b435863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd214424809) (leaf 0x7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x17a2b44e83d)) (.fork (leaf 0xd219431845) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x2023c4748b1)) (.fork (leaf 0x1aa25449815) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ba36c6589b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe214426849) (leaf 0x20238440861)) (.fork (leaf 0x1622a453889) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1be17c2781f) (leaf 0x121812))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1d239c72869)) (.fork (leaf 0x19a2b44888d) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xde1ac3382f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1822844f899) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ce19c31827) (leaf 0x1288a0))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x2023846f8a1)) (.fork (leaf 0xfe1dc33837) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1ee39c6b8c7)) (leaf 0x1de2c45788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x16a2cc4a835)) (.fork (leaf 0xc21742a84d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1de39c53867)) (.fork (leaf 0x19226444809) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e636c69893)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xda14426845) (leaf 0x11620c05803)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1a631c61883)) (.fork (leaf 0x1ca1d432845) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x110197) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfa1d432835) (leaf 0x13583a))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1be35c4f897)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1822f45d89d)) (.fork (leaf 0x1c61ac32863) (leaf 0x123896))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1a224446889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e61dc3a873) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1622bc1882f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1b6334658c3)) (.fork (leaf 0xe21a433829) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023f4768bd)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ea394718a5)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xb4561234)) (leaf 0x1822c4578a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1622bc48831)) (.fork (leaf 0x1ae15c23817) (leaf 0x11b806))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ea3b472865)) (.fork (leaf 0x1021f43a86d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1da3346584d)) (.fork (leaf 0x1d21a433829) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023fc70881)) (.fork (leaf 0x17a2844e895) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1c61ac33863) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x1a625449883) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1c23646a859)) (.fork (leaf 0x1e61ec3b873) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xbe15c27847)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1822e45a8a9)) (.fork (leaf 0xfa1742681d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19623c45883) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfa1b43584d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x15222414809)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1aa334628c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1422644a889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf21dc39857) (leaf 0x114621440))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1da394568a5)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e62ec59893)) (.fork (leaf 0xf21642b849) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ee3a473867)) (.fork (leaf 0x12622c41803) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1b635469893)) (.fork (leaf 0xf61bc3584b) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x6d05a)) (.fork (leaf 0x14227c4b88f) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1ca19431845) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1aa2d44a815) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfa1d439865) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023c440871)) (.fork (leaf 0x1762bc568ab) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1021842c851) (leaf 0xcf597242))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1d239c64869)) (.fork (leaf 0x15e2444788b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1ee37c6b857)) (.fork (leaf 0x108a0f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xde14427847) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1822844e899) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1a232463889)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ce39471863)) (.fork (leaf 0x1021e43b875) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1d239c728e3)) (leaf 0x3b85f0b015e2984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1622b448831)) (.fork (leaf 0xc21642b855) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x2022043f861) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1e234466891)) (.fork (leaf 0xde1b435863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd212422809) (leaf 0x5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x10c163) (leaf 0x12581a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x2023c4778e9)) (.fork (leaf 0x1aa2744a893) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be3746d8d3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xee1cc2b853)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x17e2f45d89b)) (.fork (leaf 0x1be17c2b81f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1d239c728c9)) (.fork (leaf 0x15a2744888d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be3646b897)) (.fork (leaf 0xfe1bc35867) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x13a2540e815)) (.fork (leaf 0x1c22844f89d) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x13e2744d88b) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x2023846f8d9)) (.fork (leaf 0xee1cc2b837) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1da394668c5)) (.fork (leaf 0x1de2fc588af) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea2d4598a5)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x19224444809) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e635c69893)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1be2fc4f897) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c631461883)) (.fork (leaf 0x1ca1d436865) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf21d42a835) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1ba3544e895)) (.fork (leaf 0x1762bc5582b) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1822f45d8b5)) (.fork (leaf 0xd619431843) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x14224446889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b235c6a899)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1662ac51883) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1d236464889)) (.fork (leaf 0x1d21a433865) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17627c4d81b) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1da394718c5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xb355f2bc)) (leaf 0x1e22c4578ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 90 [89, 82, 122] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1622b454831)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb956b236))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1021fc3783f) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1da3746684d)) (.fork (leaf 0xf21a432829) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023e460881)) (.fork (leaf 0x17a2744a81d) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1822f45a89d)) (.fork (leaf 0xe61ac31823) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1de39c5786f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23646a859)) (.fork (leaf 0x1e61ec39863) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe214427849) (leaf 0xda1ac2684b)) (.fork (leaf 0x15e2a4538a3) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3703005c8b61682a04c038)) (.fork (leaf 0xfe17c2b84f) (leaf 0x120890))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19a2444688b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21bc35867) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ce1a433863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b22844c889) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1dc39857) (leaf 0x115623444))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x17e2ec578ab)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 88 [86, 84, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 92 [91, 90, 96, 84, 76, 28] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1161b3)) (.fork (leaf 0x1b21642b819) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee39c71867)) (.fork (leaf 0x18624c41803) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b635c698c3)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x2102202402803004)) (.fork (leaf 0x17e2844f81f) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x2023045f8a1)) (.fork (leaf 0x1ca1b434865) (leaf 0x12689c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ee3cc59873)) (.fork (leaf 0x13e2644b893) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1ea1d439865) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1762b45588b) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xd619c32863) (leaf 0xd159b244))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x15e27c4780f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021c436831) (leaf 0x105603262))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x14227c1081f)) (.fork (leaf 0x1c22844e891) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b232462889)) (.fork (leaf 0xe21a433865) (leaf 0x129822))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1b627c4d893) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e639c718c3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x138840))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xb155b2b4)) (leaf 0x2f8580af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(bitC h 24 1 4 (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(prev h 0 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1b21642b855) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1de3a4738c7)) (.fork (leaf 0x2022043c871) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ae35469893)) (.fork (leaf 0xf61b43584b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x4e01c)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ca1a432863) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1aa2744c895) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1be36c6589b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10de14426))) (.fork (.fork (leaf 0xc214426811) (leaf 0xda1ac32863)) (.fork (leaf 0x1d22a452889) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1021842f859) (leaf 0xcd593242))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x15a2744680d) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee3646b857)) (.fork (leaf 0xde1ac2782f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x13e25c0f817)) (.fork (leaf 0x14227c4c821) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1ce19c23827) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1762744d893) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x2023846c8a1)) (.fork (leaf 0xee19c2b837) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1ba36c6a8d3)) (leaf 0x1de2bc5588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17a2e45a895)) (.fork (leaf 0xc21742681d) (leaf 0x11f88e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ee39c63867)) (.fork (leaf 0x11e23445883) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba35462895)) (.fork (leaf 0xe21b43584d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x14620c11803)) (.fork (leaf 0x1be27c4781f) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c632c61883)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x10413f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13225c4a889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fa3746d89d)) (.fork (leaf 0xea1942a835) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x17a2c4568a5) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xe619431823) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1a228448889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1f23646b899)) (.fork (leaf 0x1e61ec3a873) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0xf21a433849) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ca38c52865)) (.fork (leaf 0x102a03) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xb5563234)) (leaf 0x1622bc54831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e22c457891)) (.fork (leaf 0x1ae1dc2b847) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1d239452865)) (.fork (leaf 0x1021f43d83d) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x19a32c6284d)) (.fork (leaf 0x1d21a433849) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17a2744d895) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xd619c31823) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16625449883) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1c23646a899)) (.fork (leaf 0xf61dc39853) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xda19426845)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xfa1742a81d) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15623c45883) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ea3544a855)) (.fork (leaf 0x1da1b435865) (leaf 0x12f82e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1322240c809)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1aa324628c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12789e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b22644b889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ba3546689d)) (.fork (leaf 0xf21dc39867) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1b21842c857) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x20220430841) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xde1ac3182b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x5d03a)) (.fork (leaf 0x14227c4d897) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xca18c22825) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1aa2744a815) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf21d439835) (leaf 0x134838))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xf61cc35863)) (.fork (leaf 0x15e2b4558a3) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1762cc5583b)) (.fork (leaf 0x1021842e821) (leaf 0xced96242))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1f23a473869)) (.fork (leaf 0x13e2444788b) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1ee37c6b897)) (.fork (leaf 0xde19c2782f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x14227c48821) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x19231c62889)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1b62744d88b) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ce394718a3)) (.fork (leaf 0x106a0b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b85f0af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e22c456891)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x2022043f879) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1c234466891)) (.fork (leaf 0x1d21a432829) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb212422809) (leaf 0x20238460881)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x103163) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x114a27)) (.fork (leaf 0x16a2744a893) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1101d9)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe214427811) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ce2bc53827) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x17e2f45d8ab)) (.fork (leaf 0xfe17c2b81f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19a2b44688b) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1be3646b8c7)) (.fork (leaf 0xe21bc3384f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xba1540e815)) (.fork (leaf 0x1822844f89d) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1ca35462845)) (.fork (leaf 0x1ce1bc33863) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13e2744d893) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x116a2b)) (.fork (leaf 0xee1cc33837) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1ba354668c5)) (.fork (leaf 0x1622bc5388f) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 88 [86, 72, 120] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1722d459835)) (.fork (leaf 0xf21642a849) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ce38c53867)) (.fork (leaf 0x15224444809) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e635c698c3)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x640a813024043084)) (.fork (leaf 0x13e25c4781f) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19631461883)) (.fork (leaf 0x1ca1a432825) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e634c59873)) (.fork (leaf 0x1ae27c4b893) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf21d432835) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1762bc5588b) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xe61ac32863) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d239454869)) (.fork (leaf 0x16224447889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021c428831) (leaf 0x106605262))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xee19c1b827)) (.fork (leaf 0x16629c51883) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d234464889)) (.fork (leaf 0xd219c32829) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ea3b4728e3)) (.fork (leaf 0xfa1ec3583b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xb2d5e2ba)) (leaf 0x1622bc56891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 90 [89, 92, 26] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e22c4568a9)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021fc3d83f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x19a3144684d)) (.fork (leaf 0xf21a432849) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023e470881)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1822f45a8ad)) (.fork (leaf 0xe61ac31843) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1a62cc49883) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23646a899)) (.fork (leaf 0xf61cc31853) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc214427849) (leaf 0xa213c2684b)) (.fork (leaf 0x1ca2b452825) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1722d44c839)) (.fork (leaf 0xc217c2781f) (leaf 0x120810))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x15a2444688b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfa1b43284d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x13a2340e80d)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1aa334648c5)) (.fork (leaf 0xd219c31827) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1722844c889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf21dc2b837) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 88 [86, 84, 120] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x10f1b3)) (.fork (leaf 0x1b21e42c857) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1de39c71867)) (.fork (leaf 0x14624c41803) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e635469893)) (.fork (leaf 0xf61ac2582b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x79072)) (.fork (leaf 0x1be2fc5089f) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xda1a432825) (leaf 0x12681c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3cc69873)) (.fork (leaf 0x115195) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xea1cc32835) (leaf 0x110619430))) (.fork (.fork (leaf 0xae15429813) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762b4558a3) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1e23a472869)) (.fork (leaf 0x13e23c4580f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1021c436851) (leaf 0x131832))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1422741081d)) (.fork (leaf 0x1822844e891) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1a232462889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17627c4d893) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e639471863)) (.fork (leaf 0x1021e42c839) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xb0d5a2b2)) (leaf 0x3b85f0b015e2a85302e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(bitC h 24 1 1 (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 0 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1762d459893)) (.fork (leaf 0xb215c2a819) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x2022043e841) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xda1ac3182b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd216424809) (leaf 0x87)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1822fc5d8af)) (.fork (leaf 0xd219431825) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16a2744c895) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1be36c698cb)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xd219c32863)) (.fork (leaf 0x1622a452889) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17e2ec5989b)) (.fork (leaf 0x10aa13) (leaf 0x121892))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1e23a4738c9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b235c63897)) (.fork (leaf 0xfe1bc3584f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xbe15c0f817)) (.fork (leaf 0x1c22844f899) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ae31c61847)) (.fork (leaf 0x1ce1bc33827) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13e2744d81b) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x2023846c8d1)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ba36c668cb)) (leaf 0x15e2ac5388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ea2d459835)) (.fork (leaf 0xc21742a81d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1922a444809) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xe21b435865) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x12620c09803)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a632c61883)) (.fork (leaf 0x1ca19422825) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x114197) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfa1d42a835) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x14227c4e89b)) (.fork (leaf 0x1da2b45588d) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe619431843) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16228448889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b235c64859)) (.fork (leaf 0xf61d439853) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1722d41c835)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1b63346588b)) (.fork (leaf 0x1d21c434867) (leaf 0x12a824))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ca38c628a5)) (.fork (leaf 0xf61cc3583b) (leaf 0x139842))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xb4d62234)) (leaf 0x1e22c4578a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e22c457831)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1da39462865)) (.fork (leaf 0x1021f42e83d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x19a32c4684d)) (.fork (leaf 0xe21a432849) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x2023fc60881)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xe619c31843) (leaf 0x124818))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1131ed)) (.fork (leaf 0x16625c49883) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1e61dc39863) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xde19c27847)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xc217c2b84f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1962ac45883) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1da1b43584d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x19222424809)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ca334628c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1722644a889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ba3544e85d)) (.fork (leaf 0xf21dc39837) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1de39c578a7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 88 [87, 120, 24] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3643c85b0b416628849032)) (.fork (leaf 0x1b21642b849) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1d239c638a7)) (.fork (leaf 0x14622c41803) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1b635469853)) (.fork (leaf 0xf61bc3582b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x72064)) (.fork (leaf 0x17e2844f897) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ca19431825) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfa1d439835) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023e440879)) (.fork (leaf 0x15e2b45588b) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1021842c821) (leaf 0x122814))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1d239c54869)) (.fork (leaf 0x15e27c4888f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1be35c4b857)) (.fork (leaf 0x1021c43786d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1c22844e899) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1b232463889)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1762744d81b) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021e434859) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1ea3cc728e3)) (leaf 0x3b85f0b015e2a84702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e22c456831)) (.fork (leaf 0xb215c2a849) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x2022043f841) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf61bc3686b) (leaf 0x12c828))) (.fork (.fork (leaf 0xb214424809) (leaf 0x85)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fa2f45689d)) (.fork (leaf 0xea1a432863) (leaf 0x12589a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023c4778d1)) (.fork (leaf 0x1aa2d44a893) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1be3746d8cb)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1b235c2c857)) (.fork (leaf 0x1131a7) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x17a2ec5989b)) (.fork (leaf 0xfe17c2781f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1d239c728a9)) (.fork (leaf 0x19a2744888d) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be3646b857)) (.fork (leaf 0xde1ac3384f) (leaf 0x130830))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xea1541a815)) (.fork (leaf 0x14227c4e821) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ce19c31847) (leaf 0x128820))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f23d4728d5)) (.fork (leaf 0x17627c4e89b) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x2023846f8d1)) (.fork (leaf 0x1ee1dc39837) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1ea3946a8c5)) (leaf 0x17e2c45782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x16a2cc52835)) (.fork (leaf 0x105159) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ee3bc73867)) (.fork (leaf 0x15226444809) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e636c698c3)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x19631c61883)) (.fork (leaf 0x1ca1b432825) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfa1d432855) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1ea3545a895)) (.fork (leaf 0x17a2b4558a5) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1822f45d8ad)) (.fork (leaf 0xd619431823) (leaf 0x123816))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x16224446889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b235c6a859)) (.fork (leaf 0xf61dc3a873) (leaf 0x107607262))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1c62cc51883) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe21a433849) (leaf 0xeadce252))) (.fork (.fork (leaf 0xce12423843) (leaf 0x110a1f)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1da39471865)) (.fork (leaf 0xfe1ec3983b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x11a804)) (leaf 0x1622bc56831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 90 [89, 82, 26] (by decide))⟩,⟨(bitC h 43 0 2 (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1822c456891)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1ba3344684d)) (.fork (leaf 0x1d21e434865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023c470881)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1822f45689d)) (.fork (leaf 0x1c61cc35863) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3dc3f8780ef1d43986706e)) (.fork (leaf 0x16a2644a893) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b23544c859)) (.fork (leaf 0x1e61ec39853) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1141b9)) (.fork (leaf 0xbe15c2781f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x15a2744688b) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe21bc3584f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xde13c1780f)) (.fork (leaf 0x14227c4e899) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x1ca354648c5)) (.fork (leaf 0xde1a433827) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b22e44c889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1dc39837) (leaf 0x13683c))) (.fork (.fork (leaf 0xb215422815) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 88 [86, 96, 72] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 119 [120, 117, 115, 127, 103, 55] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(bitC h 27 1 3 (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1722d459895)) (.fork (leaf 0xc21642a849) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ce38c638a7)) (.fork (leaf 0x18628c41803) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xba13425845) (leaf 0x610a212422843084)) (.fork (leaf 0x1be2844f81f) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xea1a432845) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e638c69873)) (.fork (leaf 0x1ae2644b893) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c23746d89d)) (.fork (leaf 0xea1cc2a835) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1762b45582b) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xe619c32863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f23a472869)) (.fork (leaf 0x12223c46889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021c434851) (leaf 0x105e04262))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xea1941a825)) (.fork (leaf 0x14227448821) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1d232462889)) (.fork (leaf 0xf21a433865) (leaf 0x1298a2))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17627c4d88b) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e639c718a3)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xb1d5c2b6)) (leaf 0x1622bc568a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 90 [89, 92, 74] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e62d4598a3)) (.fork (leaf 0xc21642b849) (leaf 0x11d88a))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1de3a473867)) (.fork (leaf 0x2022043c861) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1ae35469853)) (.fork (leaf 0xf61b43582b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x4f01e)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1822fc5789f)) (.fork (leaf 0xea19431845) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee3d479873)) (.fork (leaf 0x1aa2d44c895) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xf21d439865) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xea1cc32863)) (.fork (leaf 0x1d22c454889) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1021842f851) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1e23a473869)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xee15c1b817)) (.fork (leaf 0x1822844f891) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1101c7)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b62744d893) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13783e))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1ea3cc6a8d3)) (leaf 0x17e2bc5382f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17a2d452895)) (.fork (leaf 0xfa1742a84d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ee39c53867)) (.fork (leaf 0x13623445883) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba35462855)) (.fork (leaf 0xfa1b435865) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x18620c21803)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1422644b889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1c23746a89d)) (.fork (leaf 0x1ea1d432855) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xe61ac33863) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da394668ad)) (.fork (leaf 0x340580a012223846010) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61d439863) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x20230440841)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x10f1cb)) (.fork (leaf 0xf21a433829) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1422744d895) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1da3a4728c5)) (.fork (leaf 0x104a07) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xb5d64234)) (leaf 0x1822c457891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x252a1d7c3b1075e091a1dfc459164a0ee648b89a4875b0e041c3825c872b3f147ea42cb8596381a1c7c2cb1c090dae1658e0286d30b2c7004355859637fa15dc2bb1a450d4e15d8d2086a30aec68f434f857634721a6c2bb1a3506660cc8d14869306646894347833234421a2c1991a1d0d060cc8d0c857f0afc67c433f857e33da19dc2bf19e90cd615f8cf286670afc6784331801633a218dc2d519210c6616a8c8e862f0b54646431585aa322a189c2c718dd0b361668c5e86230b3462e42cf859e314216bc2cf189d0b0e62082d7058630ca187c2d7185d0c3658d8794861726dc59242f185e2234c59343098146113c0954303864214da17ec78f0fd50bde2ab830506e50bd63f787830f950b8659388cd14aa284216dc2650d2e249434642d19c360c1c70e42cb9bf600046fe42c983c22c82017c12b005e04c201ec359007a0d82162c7cb175a1f22160cc670d4631a215fcced04da33ba0cccd091a16065e0cb879303322ca20cbc19716410af66928d27037f06fc3d48b208577345c1458d18819b1b9c0668b228233336466b8cab16d504460888cc28017002c6698cc302da002c16982d519a604646408c911946002c16a82c719a6046466a8cb9197632ac64f8c8f05b631fa0b6cc9516d2325a08cccc318ee2d7463c400b85c2046416a8c9305a632141688c75059a31940b682bd057e0b0416282bb00163f4c7e88bf48017002c60142bb85763042162c2c918350b061628c28857f0b0461c42bd857a31220b6c2cb18ad046616a82d3058e0b341678ca71952325464b8c911902320c63b8c7118be314408c82c3057e30c46198c2d184205b460f4119988230ec08c42e185aa0b4c1638cbd197e32ac16c8ca31922320c16dcc6f18ce2d5463442d9995632545b28c9685af0b5c60e8261183d0b5e15f8c2085ab321c1388c8885a70b1c1688c72858f0b4c16a82c705860afc6218c45187a30c46198c2d184205ac60f42d5859e314a169c2cd18c10b4616882cf05963152168c2cd18c50b3e625800318990b3662c826518b50b2e15e82c7188d0af616082bd186d0b0616282c1184d0b1616482c518310b2616482cb1fa23f3c5f942cb80163002164c2bb181d0b1e15e82c318690af616082bd18490b0616282c1182d0b1616282c71f9e3f345f842c780162ffa162c2bb18190b0e15e82bf18450af616082bd18290b0616082c31f9a3f2c5f742c380162ff2160c2bb18150afe15e8c13057e0b047e48fc717d50b060058bf8857f0aec60342bd857a0afc7e58fc917d90afe0058bfa857b302415dcb191809002e58a8bf6801300245d5800a854b00245d4800a853b00245d3800a852700245d2800a852300245cc800a800f00245bf800a800b00145a38006851700145a2800684e300145a18006800700145a080068003000459f800284db000459e800284cb000459d800284c3000459c800284bf2c6c58b8b3284bb2c6458a8b30849f2c5c58d8b2e848f2c5458c8b2c848b002c58980088483002c5878008846b002c5828008844f2c04005422595fe002a10fcafd00150876578800a841f2a54005420d93b2002a104c9d7001508064ea800a83ff23d400341f991e2001a0fbc8ef000d07ce476800683e323ac00341ed91d2001a0f5c8e7000d07a6471800683bb22f400141d99176000a0eac8b70005074e459800283a322b400541cf8f3a001a0e6c799000d06d63bb800283671dd400141b18ee2000a0d7c6cd000d06b6365800683571b2400341a98d8a001a0d3c68900050696343800283471a1400141a18d06000a0cfc67d000d067633d8006833719e400341918cea001a0c2c673000d060e3388006830319bc003417f8c8e000a0b8c645000505be320800282db18fc001416b8c7a000a0b4c0070c7600120b3c0070c7200120b2c0070c6e00120b1c0070c6a00120b0c0070c6600120afc0070c6200120aec0030c5e00020acc0030c5a00020abc0030c5600020a9c0030c520002092c0030c4e0002091c0030c4a0002090c0090c46002a08fc0090c42002a08ec0090c3a002a08bc0090c36002a08ac0090c2e002a089c0090c2a002a084c0090c26002a083c0090c22002a082c6070011040e30280088203180c00440ff8bd20022079c5e5001103c62b8800881df119c00440ed88c60022074c31b0009038618b800481bb0c4c00240db8622001206cc30f0009035e186800481a70c2c00240d18612001205cc2db000102de16b8000816b0b4c00040b385a20002058c2cd001102be1658008815b06d400240ab83660012054c1b10009029e0d78004812706a40024091834e0012047c1a5000902360d1800480eb05c4000407382de0002038c16b000101b60b4800080d702e40024069816a0012033c0b300090196058800480c702bc0024061815a001202fc0ab00090176054800480b7029c002405980ea000202bc07300010156036800480a701ac002404380d2001201ec067000900ce03080048063017c002402f80ba0012016c033000100ae0178000805300b4000402780560002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x23ec12746d5964a26840e989468da7001412e46d19bc20ab46ef46cf9b66363c6cb46cd930a2cda365c9b713620c841ac46c99142219a363c6f310cd1b1643d88688ce70c142744649832a139a29ac36116920d720f3c1e71641138e29a8b8d0a5910d6592842f0c69106659382ef0b7a12fa20ac97312de2cda198c91b123e0c6621a8b2a86272c9c17584f109850ae605185dd04510ab615682b9114a2c82156c2ad16450b662c98b2a85ab2c9c2398541097d0b4e2718b28858f158c33942bf84c2192215dc9251242093a0ccc419082a2cd2088cb2513462f744cf400b8d8a1b1c15d8199059a341c15f83190626002c16382d305aa33a466b8ceb192a0b640888c9719b231a437f411198de320c0888c9519ae31dc0864111992231fc6478ca51972044466743138626327c198811919690c661988119063232e4668800b19d51b1e15e8d308d8b34cc6a0433f857a34ba166c33f0d8a0c5c66882cd063232ea362cce7062e332c6618ce519b22db466b4317859a32dc65a82d9059f0b0c64d42cd85860c4c65042c3862e1b1436382cd059e1b0c16146c7858231b2362c6b718f91b0e61d80511879001e6f680071bdd1b0671480051c551afe71b832d1c711af677b84511df11aee35d8b271ed22a047b546bb9ed2150c7b5460b8c163e542d68f928c17182c59546b99f6a0a947db431b9f7a00247df43198626329418d86b705a63202189c3190d720b0418946b98d6e31fa15ecd25057a2c8c3d78d268d6f31dc0528c788d6b335c66c876f0ed2097a356c08100ed1aae32787168ad32c944b085688d5309c412e46a785fe0ca416e46a59656248c3314699919e253a348c6550f991a2e3c787e88a133d342848f4e89f73d3427d8f4e8d1325145ef894c874b2c9c5088bd714250736590861d039a1f9a1cdc3a507360972343c5dd0d021a16318868381360972340c18d0c6519f675e898d1d7d19ee5958ab517be2af233cc06b00ce084a181c557060516b62d686778b622c9a2ccc599165519d61d6825d008a123a06bc40701ae1032339c30509bd19c6227866f80960dca0dfc1bf0f5e2c8a336c927164916c656885b1165519ae3a8825e8c8f08dc11c823d04ba0e5c3238b348cc72b344ef8abe8cc314f42a28b348cbf2cd41518237045d195e2da823d0429192e0c982288c8f14f41cc836089e713c4279825c8c8b031406382468c87123424582468c8311441be463f91a226c44918acd128d18f64a58bd7129918ee1d6835a84ff09fc1438b7d10e518e62d484730b3918de5068b268c6b26945924633847208c2318c229045e0244317c23b04b918b6146829910d118ae3b5876d166d18a652b8a5314a2295412f87650ece2cda313cf4d14b23d3a312c3f10812188e4c4898f04bd18864d48b248c3f084c5a882168c3b1f8c590461b8a6a2e3c29745258752149230cc5d50b390f061e0852e83c31a5438b408f964215bc2ae84d306e60784069808f04b9124649c84908c2f2c8c3d5882310d115b62fd856d11022c8a30ac5fb164a2c8c37288810f4a2294435461391f2093a306cb25126e1832308cf9b0bc23e72306c8f91341180e59188810c05182e7c98ad51f2917c62ab85f08c0f2204434460592fe25ec12f460396461e9436b88a110d507965b881e48c03296c5308b368b6f27442db45ff9aba35ba2fecda3047e36922f8c30506fd17b659187a510e117ae23f85570a5917a654685968bcf06840d8824e8bcb11cc24a45e384fe2c8a2efc50f166917663d5877f0ef116de4558b028b431f643ee87c68b2f14b45ce85308a93155c2a4458d9efa0a4c7bf441d9d7a107475f458b9e9a3d3c5328a6704bd16261d485988afb2d6409745799d223a922bbcf0505223c1a2b5cf9f0ad515ce23f85928ae32e4c2cd456f8aba0dda2b6c5fb16461b5c3d284928997132c7d4456b89963e9a2b4c92f1349159e5298a51166d11863d1879108c115565748ae3166d15465248b288a971f4c3ed87c68a9311b4296452b965229145f48a488a531b4c34645258b52165a28fc78504bd14762ae83788a3716bc2cc451988e62c9a280c8190ef1136659286e51349135e3f7877b0f99134e590855d03c513463f887f5166d13367a684f51e9d132e7d1829d1f4913264128823049d12d644086d70e2d12ce2fd8b2308ca2c92256c7e317921f92255c71717761c52254cb2311320a1224bc7c517921f0a24ac495165511964408464892b16ac2cd427d84fa2c8a249c8a110d5124649b824e891f0dec5c3837689130a742f6417d82fa1e2c593447196460abc1424469850a2c8a233c597165511964dd86e50e2d118e191831f048d0f9e19383e688c309b440f877d0ef1117e0ca84de88bb2b4c55b445b96460a3414044178836105c12e44598f460f920f1c1e3164111564f689ef049d110e595881f17a2093c4f68abe887f2c8c2fd81c504f910ee237859c886f11fc21ac5d30b2510ce4e489cd166d0fc64b883f0885f26cc4d68b3687ff07cc4a583f192ea097a1f3c325048d0f963c889ef0ef10f7659087ed178e1f9a1edc47f165211cc2478b2715c20f3a1ecc139027609721ebc5d5014208a21e9cb7b10850f462ea8592879f233c52a8a0e8793246448e824e878f164c1e2c3b50766091a1e1c23316e608ba1e0c47913d62c9a0f9c94703e6) (ReplayFast.packedGroup 6 0xd6007800d04c2012c23180348a031ec44f1826d0f221e042804529926a1a4c13288210d6614a22ecc26d13d2208c2ec456595262a421a9ca930f2d072e2b281ca85870b0c1a942d78586331c16b86bb19bd0cce16183330d7233222c6c58d0c15205e40b860a905316344144893902e20a2446cf4b1eb5222e7a48f5a91133d2c7ac48859e923d6243fcf211e6d21d67908f3490e33b8c1c7486f9d763b42436ceb91da121ae75d8ece90d33ae476748679d223a9a430ce931d49215e7348e7e90ab39ac73f48519cd63a02423c3511ca90b2e6e582ca90873734165483d9b3e36d2417cda11b6d20b66bb8d8a8017002c6b44353998e0cca161c353058632721a9cc9919650c6e7d6831a86933eac18d433f9f5a3ec2187cfab1f61030e0618d528017030c0058d54859b0c3c69d40c3905a0cfc1a9834901860b34682482d861e34fa415c30f1a790c6e7d7831a89973e84265460b9f22182a414cf8f0c151c167c68704904f3e2c382458d9ece163240bcf650b191ade7b186b68d7b3d8435b44859ebe12121c7cef5071d0dae779836a8aef3bc42bb86bd1dfd15de2bb8f0c90273aac408ce97101f3a1c405ce710da3396c360c2d11c8d0d4670b8350869f38541a743479c260d1a35fce0f06890b4600386bf0d8238341688e1e8d831b0471646bf8d7e38ea165cddd05950cd66ed8334862b376418a43559baa0c42003c80906aa001c6e986d11bc5001e0038df0901336f4402cda70ffb36443f6cd7d0fd735b4361cd5b069b351c1a0c2bd1a690cce66e82d6857b1aec15e834d068233fc66d8332857b0af469446bb998a1ae664c8cae858330b4160439598560b0218dc39506361ae47dd431b86363f0a1cac3950d761ae47dc46bb86363f022c6c58d1ef61aec7b8458d8b1a3e1235bc6b71ef21aec7b746b78b1a3e0a242c4851eee1aec7b644858b1a3e021c7c38f0d7a3c0a1c7c5771e210dae1b586bd1e010dae2bb8f0e86d30da435e8efc86d315dc785435186a20da41688e2686d31b0471a43518d7e390a1a7c34f06a20b4471243518d8238ca1a7c6bf1c810d1e1a3834f05a2388a1a7c6c11c610d1e35f8e3e868b0d141a382d11c410d1e3608e2e868b1afc71e42cb85960d143688dea868b001c6fc4335871e0cd43688de8866b001c6fb431586d60c543688de6862b001c6fa431186d20c443688de48623001c6f9430f861e0d440618d03068d0c3e15e8d2c85af0b5c1a78345066a340216bc2bd1a550b0618a86b705820c4416b830f0d8511e62428b2908f2279459347e99ee6157c7ba47e79dd20c2c77346478476191a1e3cb2b0ba20f1a3f2cb2b0baa0f1a03bc265013a01da0b9c26d0372063c0b946cd9d7a3afc33e86cc8d172c843f7868a8fc7099403e80768d8f2c8c45086c68fbb2ca42e886728d4f000435346918fe61a423edc265017a027403b47d98d8e2c8a292c52516551f4e13280a100ed198e13280768c67198c595462b831218ca314ca5114a618ac31445b784ca01fc1d5807683c31b740f04009801216da254c88109510ede59583b707a10a16591828d05091f0e5958acf13ce2ada1f2c26d07c911661368458886f10dc59546ad8192099404f83ab0d590b6e37c881b05b51f0638c8bb50e3d1efe59289a1178226a22bec57d026511864f784608f7b21ac59140bb84e202ea3dcc7e716411ebe3f68b208b37166c59545938b262caa26fc4df16511ea63f48b208f431fac590479f800222fa3cec29315351e6e5078b268f3329145944795949a2ca23c9ca4716511e3614e8af48f17001447b478794862ca2304ca4b16510a9615286088f0721b4591477b90d22c8a16ec00105b919fe001867e8ef326a4592477793422c923bac9a3164912fe25f8b268ee709b40b9446b852211aa3b8c28b0f411d8e13280768ec3098401a475f934e2c9218ec0050639131e2638b26897b12f459344c389862c9a260c4c1164d13162628b2689c3138459444e989d22ca2273c4e7165113962728b288aeb0a4c2ba406f800601ba186c19706191d764cf8b248eb7284c5934759942a2c9a3aac2a515f51d4e55c8b2a8e972af4595474980122c0a3a3cab516551d164378b228e87282c5934741957e2caa39dcabb16551bfe55b8b2a8b2b1654595428185022c8a141c28316451a36132868c8c1f21c459144fd90d62c8a27bc86716450cee004860e862f13dc27e8b34859f1fd453c87c882db2c9c53f85b10c6d030e19d80c319c2046466b8cd919c61d5c6618cc719620b3c64a80cd192d030e37f8317198605b437f80c3059e32cc64c83150d6e0b0418882d70d860c3c6158b4b185905b66558cb102da0b3a061cc950186325a39cc2a9050d181675e86051d7d1cd65918869179a21b2398cb231102185a194c3290656091a393cb290bba2ca40ca82c68e4b21f4350871a8e472c840dc818f05911c46592899f17b618d2386cd570fee3562385c477048d1c2600485f90c1d0bf659087ef05f9073659083dd039a1fcc12f470786e60ddc17c805304b91b0e3618c3e862f0c5c665460b8c163e62382c60b1f2d1bfe18b8ccc85830b0463546b78d6e31ea37ec23b04720974175864706c11bde05182b304511bd610a8b6f04311bc62b0855316691bbe73683891cdd1bae75e89771d7d1b9e39f812c8db72c944dd860d1342))) (q (q (ReplayFast.packedGroup 6 0x2a4e1bc837d1699119632d84649523157c2ab8786951b277c5768ac0950f1bec2484a85950a00bc06b825c950b04e404c8130926714ec49943d187a22caa539c44f0146101a335c74f0cd529c6177854106b129be174836094d704f409f8b3494d303a412e4a618a822c9c3c48a810f89296e45089008b6f02842db4a4d95020c842984419964e150420c416d964e231c0b6435786ae2e341af44938de6124a4e9c28b04bd25a64d289488fd32c8c37287348c1f1b5c30747e78fd21f9c4e98e7d1d1e39dc4b449558fd2255240bc7e9102d21c63f3887086d3274c3f38368890b1fa424245778fce15da415c39510550d564c08354800f0e544c082c1000e398a1a3c981068d1ae61ca82c10d7237121a7c981069d211e4c08846859b0e5416640c3872a030a3f6c2c1072a26043f6460b872a0b0430546b3872a0b043594311858226041ca83108d770e5416086ba94970b041ca86b91b7d0d061ca82c106810cce1ca82c1066504661ca82c1023120b6005882c85a30e544c082c105a1224e3f488928b1b1fa42c648298fd220a235bc7e90d6d1af63f486bc90ff274c43f487593a621d21b5c7e706d50e3e3f38ee5071d29264e98f1c948f274c78f46dd8dba1b841274a4596460aa414241bb836e06ec12346c98d922c8a521c195046129060e281c7048d28f62998b770a6d28d62fe8db090971a4432a87f314692126425884904bd04be2278131025e027c0258246947728142358b3494731f3451acbc50f8d28be2ae81c10a59269e4da89a6944f0e1c01d835e943b33643ab8cd6942f05f43c48218942b277c460875a94273d547ab86271e763d02508c8cf04bd283e3278a0d91221f12505cb23055203041404a099e9a3d3c5358a6f08650af61608395057a17fc1a0870d1a89281e4da86e30eed28161c18385166927fe11d82390cea27e61d682fb06f9022e044808b128d27c647d89eb93621dda4f2c083047608624eec6ef1cf5276e3778e7693b31fa47a3899d111a20a435e89d78996209c2b589c08a0b29642828b2893ab2c9c56689bd919218da005c3951a6626f400549d39e2611e478a439599f605f467e42c1858219741ca49c19f660c6a4dec2cd018526e65948305135f155c26f4041808200dc3b042c7858e2ca20f6c1ed0c1126a617889a78d42251a4d2cbb5129d150e0fc81f1129112b659181bd055e09f20cfc543164d066e0cf819b0e2902562568b2080f3025403c41ed83da1e1a4b4ce8d1d463ad44b449a380fe1f6a4d0c53b166925fe59182a712fd267e3f7825e933b3d547ab84cd1e723d020facd5703ea356216bc70d0587351436041198586046416b499b9cee26667268e60932f355c4068d58932b3d345398f4e93273af42168ebe89cf17741828407172e104a169cb2905a62e1c27349919e5a3d024c6c5ab0b39188e75e86231d7d06ae4a781ab128d13be04b80ba89db13bc276498b91a2285a4b4c86f115621c476f887506d625a24c1ceb51d9501e603c8762930338241788e0a92ff06f413e497b8aae14da4b5c2a904f925a64428f1f12aa258e798895d9e8a3d524aac8930d7a132c413830f0ad60d22276c4ed16691e8e3d187a7049d254e6c18d9692a3156448949418d261a3249fc637039e1d62326c64d057d24f6595893b8b5e1652499c54f0a71247e4e1865b123b1a844488716922706f429648ff837a15742964677910223fa2e0c5c10ced243e2ee81950ded24360cf819b0e312426593878915021d6a2f6c87b0bd9240e1168b71045d240643d88ff8f4a21ca2d8c5a90b6123f659585d505b116b65668b2b0b5a166247bc4f717961e0a328c651057d062611c818903c923d63d987b1049d23ce31488c10caa1f02478c2a7050d23be3d687ab049d23b659083dd0fea1fc42aa48eb8ca60afa474c35b17060d7a473c23b11cb026c11648e391a22292470c69d0e9e1c6a46fc6f3136a1a743a788810e3523764f089e3049d236e463879e91ab0a5c59a48d38baa17843a348c194aa295c12f4607837a06fc30348bf88f211b423f8b27159e1bfa45ec2ad054e1e0a0f2c23116be08ca0f1cb2103ca078a2d8c5b10dfd1c2e23a870a91770a8415a8b349173227443b87bc8a37146c59548b7965617542c948b585ce0b72459c2ad054e13da458c18f0ee516fe050807d0cc516c62d885bf164d0f064ef83c10a822c9a457c03903821d82456c9e713d2093a0eec1d503ba1e1a455cecb1d9a107475888a99d2a3a72452c9b1128d227e59187a510f61d1244ac54108da0c0a2e4cb2909de172427448138a820c842994811965217740c984de901f3ca479e43699e323bb41b4480b9d863b5a168c2d11d65202674c8eb2900b3a6475647fd9ce63a223f6c0071cb91fae7248e5c8d7f3924731435586aa1afa3cbcda91b7d1e066d48dc48c17182c6c946d19afe364a362cd7f1b310d061a08d6e8d8734dc6a746c19a6e35221a2c31110263b12188c2d110223aba168c2d1101e3a6a168c2d110163a2a168c2d10da239d2168c0070d82397a003c2d106220d140038e1085a30b4472543118d760c444048dd68d771ae44028dc08d731acc3fe8daa8d67182c3f68d948c17182c3f58d808c170d043618d70869b169c2d1865e86830af41a68d5e857b0af41a08d4a857b0ccc15e8d38838706f459181c30d89) (ReplayFast.packedGroup 6 0x207452d4bfd855208bc0488228935f2ca44d78557012613a25fdc55709d52fde59382d50a822fda5fcc239042d2fde05384c697eb13245464afb95f60ffa277c08309dd1d3e4b8874e97e70aa411449af935e2ca25f8c09716b114761d6851c97df08f411b8b3497db025c09a4beb847206345574b4d86fa2d341bc481f903e20841274bad8ac6013c1b94b03888a2c0a38ec71d175a23823b2c7650ed6162a523cdd11132373a061ca4701862de46a640c3818635925bccd571ab235145bc8d4297bf3a143368e8285cf3d341738f4e8dc31b843284bdb964e1e2446887438e862f9431b4bd794ae230434e83fe97ab067412f4bd38abe14b25e4c55f0aae182222fcb290ba6117a326c8fb0c9924ee59583af127525ee23f897a8bcb17945954b9b8d2a1a32270c25d0c5e021c02dcb5b16c6016c05d42c796520b1c2b18305173613825e3cea11eaa3ad47a28ecb170a2bfa51fcf39147e3cea586cb2505762c325e2cb25124e2c324b5c96b16451e7e46282bb0f3d21ce36b887297873b1c76486eb1d5220122f1cb23051a19142f14bc18fde1e143e54bbd8cba1d82508c92316491d3e46789688e3b1a743a7871c940f2c9c56688c1140e2bac3c28a1096af085c5ab821897771d5c588475d964a24bc4e7875c9773114458e4b679646178c5b38282976b2cac2d58b3a905f20bc6c78d9a976717ec321859295ab2c9c5678636935726c449189aa90ff1c640d4871690eb0a34143427f84fe1dea1c7c38f10fd0d1e1c78874862b0c541a34a478186359a43fca4710fd0d465238f32869f0d3c4c083511cad2b061a78e52956f0d3c728436b9dc20daa50ac65d0f991ffe31188030ffe1b32047c48f15a9015602a808e916b0ca4123870b1169281e50a8b2693e3248c560460f9646228430749a593e22c92484ca071649236e2a089088bdb17b459148b991722c8a457cb2b159a277c55b46638756028404086628c930c9c45745439652174c32443cf879e2c9a27ac93711b50b9e28984f483f311d41d382e70d4d07c60f881f9134a150a47bc8f716451b0e41586c297572c944da86d90c692ea604b8130974f2bb43a04ba595a61cea240c4810906091a5cfc81d0dfd2e662a7855b16fd2e5e59586430b292e4e5668b2a971311fc5944b878a8214ba5c2cedf06d52e06026876096ff0a3c1448b3496fb196c32e8358831f0a9c0c7823296f70aa41e14b7588f611f412343b9964a26d41dc4b6d8192032c123487190e221d25b5c04b07890e8e3138b28873f0e7c1d18b3480bb17ec02e4b53936a18d209ac131169a04d202dc05b00be085202ec58300ba2d4a524cec70aef292476d857696d3008400c84fd055a025c3184b539646008400c862f012e2d14440405d9646008400c85830f4a2c8402e862f1206018402d8b5296cb008400c862f012e240a02ecb230f4a2c842c1806900ba240a5b1c06700d608525b0c54f16bb2c0c51d4b5b80c601a410a4b5980420064154863096ab1c6c5d6871c933f1fcc4cf4b5380420064317809b017513be010801f003218bc2774b4f99b2335c0a34a13964e3c8c7968f47111a224c26589c10ad6209c50986bc967f018c59f4b4b95b61d525a4c4cd0b162ca21d1ce6d074639ba1cfce6f073e39b2405c80b06d12d1e4838e44968b13f4156822e96872c94555861391f6184a5a0cf251e592cfe0348212967b038433c825c96772cac2ca8b950b351ba63748c970232330c50e80c119560cca59cc2a902612cce32d88990f8901961088065042d2cc66cb8dac941b196c5064b2f8d7a258e5238962965b2b4c4d344ef87b213ba317c2390c5d112e502844a963f16bc2ce4931925a24c412747a7838e003419380390f4d268601c8358862f04f409f831707b114fe29f89a0963b0c8417b4b1b964a26c449189f11633183412746398752175431c4b1786f22e141bb48b585fe0e9c45a4b1595da18ca589c2a9047a172c051822e93d72c9449189ea8f4f091c3228760857f1e9c32782be962326ec32d8718961f2c944918b0d936a1dda585c5dd0c950a6614c828d0927124c59145df9e9a3d3c28485de9093368c4248da496130d745c0835a960f150431d46fd8a821bf2582c09f0ec52ae605e80bf048d13d627a8511165209745328ab8960710f459a4b01936e18d257fca471e612bf6051840a81fb2c94306877711f6132207cc0fd01f20842225c53d0cc229ac21e844b08d52bee34e825e95f3157440945038a0629645944af78df61be41274af581121a8c4524af382562d840964acb96461bec565440b881a2e142054acb82a6048c5658b228adf013c2b7479b8f362c9a4ffc45113fd2a9618383050f2b2ca43ca8bc70f25134e5908aa500ab2c84023855d06ee01542694af1808a15f2575cb27159a277c3cd4ae5875a0d7256ec87d0d421c5a37ec8e900761bf256ac37706f6157c183878695a3011412e4acb90f623bc3bd4ac1903a2b4c560479b8f362f143ac4ac3931e230455ec003084e097231dc3210c7504ce0228132957705e41084ab98006097a55ac0dd01c214d2559c8d90f3d236e4f388da955f08c45ac822c95572c9437289bb0eed2a96027808e954705e425f48db91f2236a538c44114e12a7e0df853295372c8c40e887b0e692a6614c8210952b0ab454a4a978f4a124a54ac0a30451)) (q (ReplayFast.packedGroup 6 0x2352523c7ef0f0a1f22324ce9f1d622f0c5238ec68093012405f8648938327041234cb5807200d2659c0a315e532c61e2898c854b0a5c22282a4995f0304146873895bf0f6409a464d8cca1932551cb270b562a8a56ccadf15b22cda3fec8a10d922f3c27e47ed8fda1bbc3fe4cad8fd61ff20f5c8c5156507a60f581e9129d2e7e5958ad3173d32a626883dc8e9316cc502424d9b4609346d2431191461d22160c2c106223aa4375880a994f06243424b59812e0972571cae30e811dce0bc8772899f02644698b588573133c15c41ed83da267a3a8c6550ea21f02261c4c3164d073617e8b2104be199c0e64ca5964630e46174ca395ce2cda650c7f30caa1f1a64fc6e512d506460c8871a993b035c318499b9cb23914377899a993726d438b4c9987e21a7431e4c978342093a64ac99304ba324e75e84271d7d302648d8c0893b739647278e6113b52af675e8ebf13262af43114c91964e233c6314c838e9e2bea61fc5e10baa18ca5d7c5e10ba61d0212bcda304ae36921accbaf06b21c6a01bc037190530363f687fc94c73af42118ebe8307060c38a4a5f94be298c59b4bdf9192269a523c41d1d2927061e286a693032ca479c8f411819209e413856a8b3f2cac2cf85c70b3521862cf85a51669184648b89cf17550e56151822e86d32f7c3088860868b18444e042c197be30fc6b58a4706d226041608395068a3b5a509c6111425276630889d88fcf2f7c30887e6857b35ac61f82bc92ab18444aa47fd97be1ff2003cd6b187e291c00346b9987e35ac35c486797be219a2bccbdf0af11fb661f8d6b0fd9182e61f8d6b0c151ace61f8d6b0d650c465ef8d6b187e291c18846bb987e35ac35d4a4b987e35ac5254341987e35ac1a04119987e04622ffcd6b0bfd20b66b5882c801735ac0058d771b190b465ef8d6b187e291c16844cb8c22132a2b5c6110ad5323e5ef8e8c991b35ac6ba4c8b9ad635ca644cbdf1d1d321e0cb87a0990b17042d586fe990700fc3b04c8196521e3c52b860898ff025c0964359938e0d6263ec2a302862ea263dc1870ee5275e308882913ad06c659388d10362093c15d81a111c506c60d881b50c6d17b661c85ec98f3064c54a47818f020c5263bc1970c3931d6028861c98e72cac5678b9e98df11444e78408981f05e46074c6d81d202b412e4c59889a0cea5d2c8d1186d1b3e5958923174916c66ce86ce8b5316a459585c10b622fa439d4baf8e362ebc38f425b96561d2c3aa855484af096c12b825c96df245c4da894a946b363c6cd8a34898f316459244c3898e2dbc2614c6b832e07923e8c62f0de907b63e887d503d931660fb8c4918d631645958c6d0baa31ba638caff1e8931be59584730b56119c336896898db07dc6268b2898d7316428d8b2a98d32cac2398525965617542924c678cba0d62632ca9517e613f24d0c441134120de41b8c4a98c72c9c52a875898c32c8c1548b6d050131462208c5098bf111c5f74c5d964e0bbc16a4c5983ee2ca4626854118b1316e3cb835498b3248c62481f716521d0462c8795060e235c2ea8969075229ca583c25d00762c1a62cc9230e822ca40b381631182299462d847318b1316e4918c4903ee25a262ccb2705de16a426347d3848e19141e287d298af0c845028b350a9e0df262ac2ef06c1314e12e83ad18a300ec1b14c4f8e1629042974c4d964e29543cd48e58baa2392124cda304923692625cd7b0bfa360c5984c4983d607fc3ca4c478a8e14c2622c44f009e310a61ac6e518691bde2ea86f698871574190837282e705e40b94c418c5e08ca199c333187f325464b80cc8e0736146cb870283ef07a40fb87948b1317542c44bf381462fca61ecab71cc92cbe5c28b2e987729ac2be451b8baa0ea42d784671746146a61cc8191036093a5eec4731769094e1d68253140925164a28bdd129128760bd821286670ccc08c8a1d198530de4d8894e986b220427e4c338a8211cc51e4bd985f211341be48f1837a23c2304c55117b21822596c2f105de2cb2189cb2705d60c4c5b784c693a7109c4c489d28ca31b8c3284c31860a17745394c2f964621f439a4c2d9646207439a439b9cda0e6c7374c2b81462e42614c3151b5a370a1d3c3a7048d02a6054825c984f01d41144b91880e2e442044c25984a1d1a18aca4706290d565238354866b291c19a4843948e210a165ca4705951fb652387ec984b2f443a049d393a60972611c70b0a8214e2610c449029604da26fcb29060a1f7404984de983f2c8c1468b66983b0f142334b3981462ce260dc19509d5015e02b8059080d3066048825c80c310440308406982f270c32d87168ea72cac569891b0ea5258e2ae859690c339347338c1510a23a3c4308ea110d23ad44388ecb110a2e144b18954982b399c4ee445d9656248c22e4c13965624bc3a347e3876a027c3f149c19d3a3adc4378871110a224c26589c10ad6209c35e8f551e8a2bfc5c28ecb115630463758ea8981f16f410845058b822b3c10845038a06141412e46e18cd21b822ebc5d70ba61e6240acd57102a3562381c5fd1b591c06381870114710a962d382a497cb2ca43c38be50f3130367a88f530c4e3c944074c0b9e9a3d3c53382e698132b345464c078f5e1e84028855f06e52ec63e68bb10f95301643b8883166d300e3f887f508653006002825e97ff) (ReplayFast.packedGroup 6 0x189c41580c31b1e36e447b83210dde15747ae8d3305ae362451a8d0b156e399473d842b1a26393466a8c4b106e21ec570881b1b8613f2215cf23176e275c79c8ebd1d7e298c182842a9b871eb454f88dd0a8e18da1fac3fb07ea0dca6e0c5d508cd17362e68c589b7f17542d6451d864214726dec5d3032a08a2521c5d314851476027855d031214740238ca68a3b0084068851c9b6f21ec61c877a8ebf26c4309875e9b6b034406d86409663360c5988cd4854b151415242d78d86342416b8c8a9b6716ac0b98c1d8baa30726c0c5fb018236026d7c0d101b60dfa5f6c13917d936b654085369b1708e46c54dab81a2036c5a64da9889e32ca6d3c1bf0a5936862ae8a2f1b2214b26c6ca5114a62c943798635139627442b38c051b19104631584109b3f011c34244118d0a03742084d9d939610d26cccf550d7a1634187856b090a3d447a08f2d0aee3b1c4048d4f1d29011e0238d95870e2c5a6c9c6e51102237c3a888c09b2306e41234d8d94fa1d526c5c17b0c3d36060de82af10e92ef60268bbc9aff11cc29b4bbf903a21ec5df4d7d8e762fa437f4ba982722ea25dfc77b177e1d126bcc87d1aef1b943bd4d759b5a0cd2697ccd919ae05345a78d2f1a31350655b8d409ae7053412e4d6f866635ba19fceb11c9e0cfa6b8ce7b10cd35be3618d089adb17ec5088b2a9ad7234448847059c9a39947308c150e09275e7918c8d1d6a21b443889d69197232c57d4d139cb21bbc6894d6987e2200c20a48cb919625a266fce4d19bd0cfe7308cdc86370cfc18d4d678baa0f142ce460f8c1e2c8a2cacf890b2a16ac65e4d199a32336218acd8f0629359619a834e9ac73b1c1b54a75875224f23acca7514a21d626b0c64906d5349659088a11a49357e5608e649abb3b241b54d5b887a2fba6aac48d0c862c161e28b049aa7190c4e04d298d3a34a26a8c87f04bd353e2d783cb875218621ddc5c1159a2cea1a4c3bb07961032187c30f0691352e591881d10fa1fa245bc3c5116d1fee04e822e8ff31fe43fd8b369a9301443d4460f8232330c43e860e9a8f04643604d419cca34fe73d8c8c9a231a545a1422d9a2218bc116825c9a2303a417c8408999f00dc123442b8856315a61bc08b042101be022806e976f34f466746c59af6360c3628d1092ab3adc76546b39af61acc2fe8c5a873b26c461b8bb71299094e5f7839d12a909461298251140934060108c89812e18c2509c16502be2bea4ebce9d1a01210e1a88a131e8a13347aa888d13ad1e7e47c815d0f3d1e9e008800f0f4d0d3e421834e85970b2c1a748479086211a265c2cb108d0cfe265833e861f132c18748679912219a69ecc891d4532366448ea08187030c64643359b920cd2645cd631915112e2a2844a97eb24bc5fa47538ea62caa5d9cbb3165533066608b2a8ffb1ff45914c9f819a327a28dc51b165534ee2c48b2a996b114402783768dc31ecc3704bff8de62ffa636c0bf196918463088b248ca323ec32846098c122ca23f1c0bd0fc528560be8a148c1701ac63643558c160d52286c50b0a1a0f6269cc57710123b1a578c13b15e134de03e82109a6b01f43ed4a5f94be3d3a03bc08100ed34c6573896c938b27145a54a4b94960d52680cecb1d623402697c50d0a160972666c087017532ee65d8f4c98ff21c47658ccc95df051c63f431195de0c4267dcdad0f012f1e6c7870292ab33ec317478b87e223043c5825e82d730e40b5861c918721a455b88711cca221473d895519122f1a35cc8c312990c5635c8314994f17546534d2d800234ae36f86e3049d32f679c8b29164e3c8c3138cbc92bb22144ae4d2992ea25323cbc5ff0d89182e30585fd0f2d349e20f846a9a4b19a430e4753903e1d4a5f2c96512c22f923c5c8d7119e1e2a66dc6bf19fd323e73c8c8e9337266c66d4d2399b2053466b4d21875a14d2679c44f19e5346666b8cc7829e331a382cc890e091aa668c83548a233d347a7858b0a2614443544d1f8d6a1fb268ec3511e89346e32e87169a33339c3cb4d17830e325268ace451cb21bbc656419183221c5a689ce6119fd0a7e14f82869a2317f46d64d0f9d7a3afc211842b16693436145825c9a17371c19a45039e9a140c7a74d099ac2322a537c38114dd341e2d1859c9a0b2af45244cf3876a33ca681c099085a1022680cb851d8e2bfc2bb8a1299ff39dc6474cfd85660c2267dc39717dd33e636085fe99ef017c035840a948b2c8c0608a44863b0e0418e4cf5931e302a679c09f080d32ee65d8f4e99e317fc6c24cef82922cd2676c90301ae18ba675c6cd06d133a6341825c99cf17fc368422d812608b24e9cebd1d7e264c4e9470590ce1f9a2b5c7050ad526362ea898c99cb393c73049d3931e274a671c69d131e18f263bcc77045933863688c5a99bf39847588cdd9cee336e6478e9c93b7276c647468385f20e041bd44118822103417c868299ab370c18a4cd384ba0eb418e4a698bfe36146cb4061882201845344cd181462ff2667ceb510de22ac4388ccd970a221457f8f451eaa275e35e89d6999708ec31783ad05f20dea664cb2b103e1172663c1511669331617f82dc8eaf1d5c2354cc18b8a168c2cc4cbf9336323a4c6cb7513191aee35d8354997b221457f895d92ba255265dc5110a260972115c0a317de0a8c1154cb991a22b340d54cb7852a)))) (q (q (q (ReplayFast.packedGroup 6 0x2e8c2ae804719560ccc4158dc70186362451a800b105e36e4685834f0dde396442b89b51da617bc2fa8b271f12146c74a8579089e0b0c653862f055a2dc415088e509fa09743d687ab05162c3412f88cf085639145a381e10c250b0e1c0851e837315740dc804f089e175415980a30c562d94383812c8373076c1fc840511022c9c2ae8751037211fc5948b2511be0b0c5038923149a2eac0e0804711750b0e0ed8cab066620ac061855d1a660b5c6c48a351eba17f40058d8f107a2c9446f8ed3164e06e423f8b290c4e3ce4246847907f2101444087511d521f2c7918f890a363a54161855d13720f14298804d0a8a0fca161cdbf08ba29fc53b8a4d1c8a06f40df88471b7213f41618cd51a1622744538ac119d51bde2bc88688373076c20288810ea22c9c2ae8dad0e4e2c9446f8a07037110163728b2487f315741fc85f50bde2c944da86e5122e0efc31a804f196a310c12884050806240a1fccb2703b622043e583f9138211e423f8b29164a26d41dc896112ca27344798793032e1bda4e0cb2703b60fe4227804f110215746d38dad138206741dd8b25136a245c62183f508060b642ce89df140e16bc6488a129383113c0278b1d16511f2e53e89c487f31b9459241db83b617d4027855d0baa0a9458b838507020e4448180a283b71f2c2ae80470baa0a944e0855d008e175402680a30c86240c0ed823b047218bc29883ad05f22f6429e83f893832c5c1c0862f1206028a45dc451091a17544e0864287f3317c1be43f38aba011c2ea8b17070a0e0c1c08ca70c5e22ec4818cc107f20fcc62147cb815e1f2a4e0c3c5014233b23e5c55d008e175451787cb09c627040ed80a1162e240c1c0862e96ff248c1db4a518a7a0e1429a42a58bde0a924cbcb270efe278c31b48b788a204423e5c013002e1f2a2ffc6130eed09461c0838704a10f3e1c282528587363c16b8b2718960b0c3c48ae1132e20541e7825e8587363c3818c4b0bfe1ff416147cb891a36821c8c62f07222fba3adc9171ba11c8e3bf86128cc321ec3c487ca874b2c9c3c28a57074918b656b8b3684a3095412841b996561574517852d037222da28fc2f906f914761568af2894b245c56b89731749128e159872288af173c22b833a893f0e342ba43f7859a34241fb8d4c89331fcc3e441d795c2075a22ecb2711821d6c648851e81a328143308360815f0c8428e855d015e11e4068804f089e36bc592842f08ba2c9c24f84a301460acc096804703122cfc12e445d964a2cac4918acd0e82178405182b3008e18c2217cb2b103a11720ebcb2714fe2f6a068c0af08f21474595855d164a248c5cf842f03ae127c25182eb01a1075e5928b2b12462c9c56687410bc2011c0eb442f9b1e17f428e8b2b164a02bc23c8923173e35ec416883d0de63b4c7c3855d1b7210bc2368499094a0bbc79c8f4d1e4a3a54316855d0a3a02bc23c842f05d6128c24f8b2b164a248c5cf855d008e18bc30f462d995622043088b0f136a1cc419987511d52011c7ae882b13a6030c6c38dc7146a312c6858cd5069e2b0463f8e45168e078458d40d1854e06242ae804701a21a1412e83850706176c2e58b7f00c910be5958b2512462c9c56687410bc2011c0eb43f79a8a180a0ebc0a3056636ac31840d18aba011c58b862f04ba0134109807b0e1502ce2ed8c58815f1474595855d0e4e2c944918ccb1b1a2c9428e8b2b12461c9c178855d01a22eac6da80470c5e02bc5288b83153e37740f281d715f102be2ae851d16562c944918047175636d4317844f0e4e0bc458b8373067202cc54f8ddb1bba10bc0c4825d0d0a2be429b85db07ee3644057807b0c593636027844f01460acc6d7812d0ade014c3178d73164e0624481825d0bb6172c19c814300c614dc3168a049ae730fc4814ccb9656207465bcad31af929465938d9315d518b608086f481a3013c2ae851d165618b4023881d0e4e0bc40688b170c5e0ce41c28383153e10bc3a482a708211d26317818904ba1a1404185db0b9632dc37a4411964a1bcc15682b505421ef444c84110b721d22217cb2b164a1bcc4918b2715d62b345298a510d4a30fc574890301360eb40c482a7117210bc6c6462d964a1bcc28e8b2b12461c9c2ae8d7d115e17045698b2717060bac54f862d082315746c5804700b718bc02d825c87d32bbc6b940af83120bac0238b1706e6332c342825d070a0e0c2e5840300f62cd41f480af0de90fa60508189008e0dcc665841104ba0fa403d80ba9837177460d42238446085a33dcaed0cf5306e1828c1a9bbf22046ef4873910221ca0adc62f02b62fba6efc6dd0ef507be0f7825c9bbb0ab41538cf69bb308e46ec4ddb965628f45df4dd984762c1a0aac15502b609726ebc45109b131fe7268c151cce32344288eb510ce21bc63f4b159656246c58a4dd5966a2fbc14a82149ba70ab409a4cf791021b5c3de43d799ee09720edc1d703b60f5a6e8cb25139e1bcc3884dcf91f230e26e6c1bf0b2d36460e08d9084b321ec54c425584b2095412e4dcb8c8614e26e4c2b31b79371e69982d689bf2ca42e884de9b8b013c1598da89b8704fc23549d79eba1af20cec6550f82067451c48f391e618a434e8b54937307040dc83c481b72e8c39340d181a2036c1bc405b8106016a28ec51d056520de59485d1137110ae72c8b270e4e) (ReplayFast.packedGroup 6 0x225c3aa41b5836a325a274c89911020a02272cb2909d22dcc2724b71903a2b3c3a542f380da02341d682f296cb021c1094b4b97de085a5a3c1e700620b222b1c4fd179e13da1bac563009e0dd45d64b4188a21c4258ec8810f4a212a56ac7a517812a064568b2a8fb72b34346407f80fe1f6a096c44f025927662a08c5483af3e1c0eb8351162a2d044ec4407802e00441e285d5080d067e540819e9163151c29741b7836e05e44584ab3837e14ba54fcd43164234cc3868cf88b0b0ca42f543cf918e2aca1ccc55f186504fe09f84490261034e2fd8b23153e034c5908aad15621e941cc858f0b0a2c942f785f50dca220419089b51bae0f3a505cbeb14152a7e2fd8b2301a62c843d28b250a3d2a46317825d0c3e023455743e590460f92546cb23103a227a069c5fb01a62c8a52fc6a301121192525cec90aed28965918b250de61c4439f88f685e72d341bb804500960974179824694170c842ab8675003a237a472cb23164a1b94398851f104a1b6a1d0cbeb0ce90e664918b2484a708e411d825307320e8412e48df97d622f612e83ad05f62d3245dc92317550e2e1c58bee91731e2456a47b58f6a14ca049cacf125e2a32030c09300c122ce2b3888d94fa050a1e7cb6909fa0ab463280a3032e2d1411c83cf011e011412e8c9d058615a454840af815e2caa336c9230cda2caa421c5d514e50dd65c583748d4f122c35341bb83762e023e7c19704511e4e00f80190132105c20647638d4226d438d47498836026409c80ba8e570ccc4158d4d1a122f1a393c92316491a3659589230dfd181e32d8a7f0f9d12d640d868c89433ce45128f3a8823342c6578db887d7363c52543e994be3d3215ec375171e0dea0fac7630d4626d431e408181021d8a0f7cd571ab21c3459081f503dd0886110821b025508c6123819304610ad65958aed18250a863728b2483c72c8c1468a0a83af3cec4218b28828726cc5a54105948232ba080c659147101ee190807a81b7075c59340d3864201ea057c5d308cd01ee46f807b015e11e42178b24815f237c595807b0e4e332c4918b2480f7237c59580db015e1574592892300f6013c08082b303c62e746d48881136a375c069856f070e18bc051812d031228bc1d683e90b96176c0a180630f82281408286f483c7237c595807b02020acc0278cc3164a248c7c380db0aba05cc39382b5195626d46eb80d306e615bc15086ef070e18bc6c781e30aba237c5928b2b009e248c4da8dd70ade0e1c1b980d305660faa0f1cea919fa078c17f80a31e722db46b98f25057a062464a43eb8312100c34242bd9cb239146bd882d023220ac0618d87105e17f46cd8db1108e215c7698db91a162adc7ae8d331cca0b5c73d8c4b10ce33544348e4d10e2344c69e8eb51d962e1457f89d91e8a3cb4446857711263b1c18d8eb1104e3a7c35e8d151eaa316c65d86d1169e0af215ac07b0566013c6d442a1964a220449186070c2e150451e420f889e0bda080c0cd00f6013c67e40ab96562b34472407b91be2cac592892301b6157403d81bf0f4a373410784790202218c2f985f911a6113c0554101841e237c06d846d165217f46bd882d1b1e20f479c807b0f4a3d742ae8dcd037e2f2c59286f31656248c7698f87015e36e415088251176391472c80470dde132c42b81010aba011c5ce853514a20e0c1c087490565040665587510c22113c19985111d520b0c415862f0186361c6e38a351896342c66a8ab71c9a30546898867176e3c9425384a1187e085c5178101056a02aa150cb250de6237c03d820f08f22cac4918bcb117a234c2ae844f145d083e03d80db037e2be203dcb250de6237c595892301b615741f5847908da2e7403d820f07d611e446f8b250de62cac491855d13621c4407e84511166234c517420f87d6036c5ce80af0a6a2944150407b961e26d426c844f1bba0b0c023862f041e06f40c48a2f04ba17843a085c10a6209ac13d82150d4601ec25a8bbd0e15083e0238b2b1246113c161862f13a2272c6ee88810de622e428f8cf70e5628bc0f287c10bc2065c327874109922b2456281d503ba2cdc107879287d7036c2ae8541147a237c5958b25124626d426c8cf70e7d0a861c3838307020a841538748854310443a441e3832a306c2ee88e709e502ae2ae82c3008e28bc3178b710542240c47380a104ba1c2c0268c4306ee078c1f58a05015629de2d98488945f06241618d9e93f71a5460b49c58d3a1c824e0cd8b00b526e6450867691cb22b437f467b9656115433d48df81b611cc2ae88130aba036c2398541153e2c9437289b5009e22040e081bd09fa0ab446f863508a215bc0698387194d19b633689231b8104160828b7c91bf11cc4918db29177208c58d48a782f2187a44ec9b10c261efa383cd151009034e2b780d306e5181e5928d1108c9147e4408d7687f31b9430340db964e036c5958acd0aba0fe423c8b2512461d0422785e1008e0b0c3178903014510ae5938405919e31321fccb2701b62cac2ae8b251246113c02382c30e4e18bc6b980a287e727d44fd87c483b719ac5aa41b989921bfa06dc55d01b6013c22785d50566028c5b281890e0e04b206dc1db080a06e45d18b2501b6237c44087510aba011c1f98a070a8e113c54f82c31bba329a1f9c1db11020fe420281b90bf61d4459288df1d52)) (q (ReplayFast.packedGroup 6 0x11362268b348d03174458f45738ae62caa295ca570f1e14aa2b8cb2713be23341708c6302fa14121f0cb2504f62dfc066863513690da6590870d1a8634cc1668d4d1a12232c6c48a35066a2adc2fe800b105e211c6c78c7b164e2ca43138f3901e63aa4791827b04e62cac7c4821711fa175474a8b251da61ba454f86d10f020da475e8a6307c21b4a297cd4f0dfd085e53a8b2a821f17842ea874a821b08ec0f240f384f609dc3408de101e62cac5908ddf0d0231ec13d810d0baa15c2086cb25164e245c4da8b1d0776320a079c0c101e609ec34082770aae138a079c0f3125e2c92079ccab1a86232c590827b0d020334190870d1a660b346a68d091b1228d46c78333153e1c0c19a800b105e0d3c5a38677103a17f46bd86d10f022b0437788551cb2399473d886704ee138c2ad8823104a2ca45768c7b164e277c6ef8b1d0c0a14bc2a2853d1eba3c8c13982691da62d0c7228e4d1a2634f4435887117c234543088cc301921aec66b8b4f0d6a348c68c810d021e001446b862f0c6203cc10b4be19e722c9c5948627110a3c8c74f8eb71d962e1457f8cbd1e8a36647c34b47965231ec593885d1811290e3f2818703c9062e0ca8b47148636f402f818a97a32f4459549dd9cb22b04732885113ba15e46468eb510de21c44428ecb170a2bfc7a28f550d7a1634187856b090a3d447a08f2d0aee3b1c5f08eb09bc701ec58e8b209aa32c74440865b1aa1378630d8b8d11fd377e3408c7b164e09ec13b8b818c36151c271855d170137766408b2097032e045904ba18ab62e826e8c8c10c1124c61278613126131663c286069743173c19d435f87020d7a340cdd1165209ec13b8273060a17745d0832118b214c429e85450d02329c1d6837d0802111c5f783c29bb72cac41182b49ba331ec59380cb0192190c58a4be19c9a37423bac77517c21dda6d7cb25137636ba6ebc55d149936d623c8b2b056a24bc6da4dd19a263a725fcc381070e1382424c17b17f102a605481e48da72fbc117424984921b4c4244c7b98f611d423b8b6c98f70c8463d48c38af2230a506c5c10b562e2a4e3ca7f0f122832179c089181d085e10b8233032e35dc17942238ee605e411145398a82157429c471f86c2271c6e843598e3e0d626e8c35d0cba14d438c4dcd93722c826d3c45517a131ee13b827b170d2aee2d58aba89ff2c8445084d10f410d961d6809b045e090c0358a05016611341b2840882ef05dc63d44f986421e94590855d1b4d0c5e18b84f909fe29aa6e0c1bf0a590fe60de83f9164536fe3c487c49b6f0ad45944db5917e2ca24b1c32112c50d7e174835e915f248c4574db38bf62c8c47b86f3164936be30987749b5705e42d58064930f06ac4a7898704bd1f76594855708fe1f726d0c3a9082e104a6cfc8a1055a0c225bacb75048e0f14662c2e5198910ee2e8843a9b2700840118321075a0bec2ab8b4c8ae717442b94d7f9e72137479d44ed964e11bc27684c49a230cb42ab8532922b15046bf48039656277c639479d8b8216ac4918b8a8de3048c3098d108ccb2c843f986650f51199e59086670fe60f720ddc91510061e7201cc0c7007206ea2e6c5f70b99044e08a81130de21732286c50d14d5062e054818b04b936461548cb29af335e45954d8d915a31ca498c931079d35f646b8a4e9253115415a40ab965624a40554d79915a2b3c55f48b994fe22e2384c4530e1135de2af87869ae7028c6204d6b9656248c0554adf85522b7a4fcc9f904b922e645c8b2697a32bb45d38bd10e8d35164ef8acf174d34463d688ea999b026c6664cf9812a157c29949fd9646078c5bb8a4493ef27f44f389f70f8933de182844f082533b64e1865b14fe35aa5eacb2b08e617ec5da4adb8eca0fa205dc14701751f1647787c48bcb17842f24a7b8f8221fc5ea475593862b6c53d88870ea933ae241852c897b037407484bc99ab226413487bc8e3f197438f4cb589222caa621c9b50d2a076a408cb29060a20423cfc307060a310c3cf4ca7804200643434c9786662a7a5b2c5bd16c931561828c5485931cd43bd878316420ab402781bf05911c8632d88810e41319e1908c669197030c69982cc909b08fc42641c9837e0722067c0cd019d034619080d08b2b1654595472b9386232a14fc289053d0d061a0872a837700440dd42d39652063455780ad05a5227644e8b249923377c591475f8ebe2c9260ecc1d16550f3e4f083ce977f2efc5914a5186422942251c4a316411d6e3ad8b2493731b5c4dc451f8a3e2c8a5f1cdc116552a3e67b8b22942735e459147598eb22c9a188ca8b062124660b38a1283d724640f545938abe2a3a2b8cb2b0ae2164a55fcb2b0e962f8c37f45638ac62c8a3a4cabf165501fe1d8807e87cb1ec41f24085810a1d2203cc3b5018a01e2353c3b30d4d05ce23b81728f97225c3e5479f82a61e7a5d3cba7165531fe00e801903dd317e011801f03dd31562ee8408927324e44a04c4d8bc217543674c4393da2ca2619c4211b85306e1be803306e53056460825f11ae1e5201ec5410079304e2a08a3c9703220456a4ac794fa2b1c5c04bdb8f0a1dc23ceca890f392f662a08c4e979f277c5d34bcb85e2022a5e1cdb716450dae5e1836a977b1e1416241e795ae2b6c59b41b983722caa054c1e7168e02a25d6ca410a592e2e6be8b2a9703) (ReplayFast.packedGroup 6 0x152278cb2908da13c25f4c5c10b561d223d8c92316491b263d886c88b8b17146834bb7964a26ec372877483072e744d0870a830306040c14ae58a822fdc5724bad947206041ee45d98f2217625c4c04b0af92a8e1388cba88fb11f455149a185de2682056c0ad0c3d2e064d88b248a33034c2e08acd0a3216721dbc023076d2d4e3728b2495bb013c67e40dd85f203742044ac796421e843d480511b3d2a1605182a919a22a1201fc25d07b200fc2be483f82fa1a8c41f8a9894f70aa4051822e94eb008400c828d0c5e020c37a493d96560ebc49e4a5f81822bc206ccb21054e06f406c4a4398f603343de49bd964e2b844de486590ca03f24c2c47909c518e632d887e883708ec20d8ccc871b034c31c4053871a0df2019c03300a615f2443cb2b0b5611bc0574879819a1b9413e48738bf62eb241bc0e501a611fc2ce47eb8bf604123c0cc8f1cb21faa3acc1c70bd51c1659186030dc301ec59046d1855a1a12367cb27159a1d62362c25b1a660b3229cc321037a14e2243c47f0bf6121a340c69b08c919de5c488368c971b9456e4647965610bc5f486ce8c0f11545954595904622844394571964e29fc1d240d996422ca42ac80d880ef032403b44db89ba136c0c683ad1699150e066802709ed14be03d8dcc8a0b05fc0b883dc89ab3af44c28ebe890f0ea434044819eba2cac7c48437197a11cc2ca44679cb21bbc42b43e19326324c33a43b7803a0be46d043698b562f8a1b2c73d0e7e18721abc5d30c950cee15b833a860704ec022813684e734cc139429183ca18bc13dc38d071509de47d86e084e70b5c1998cab110227f2134c3331956026212dcb211a861c3466a41f1946a342a081cb53164903ae0cf830281cb16645d18466818f0cb4587407580320084270402780ea09ec13b861b0a8e3d7459280c718f62c9c0138b290dd220ac061800b04b63ce437784e30aba2a7c58e8dc71b1228d46c7882f0e060cd41a78b25019a17f46c78c7b164e277c76986271e4603cc754827b0776281c4da89230d3a396442b80e51a9e14bc7c38b9f01fa35ec72286d1156e1e0438240e5910231ec59380cd0c7a06bc38d80c0818f07c463d8b2704d223444678b25136a0bc413d80f300ea2cec595827704e603341db85d50c36138c5c083210206378c2ad825f11021a7431e81af0e36168c06380e501d6289c1ab864714860d92134c27b00ea085a0f8c1f11c8a09ec03a8b3b0b822c943748027165231ec59382771eba186c271854700f6040c29e855b153e371c3a187890d8a35ec1b441f184f601d459d85c1164a096c0138b2918f62c9c13b80cd0c362e042a38997042e030432d888113762cec2e08d5103c2184c67681f1124e0f4212dc27b00ea2c8419088fe816f325c368407580ea2cac245848d16d9017e04d805f045d01d6592847900ea31ec59387db091612345b6407584b6363c374881d016e132403a86ef004e15746e38c4b018239146c786e91056030c005881d0bfa20f46bd8d871b3636c44238335156e21445948c7b1eba098479c80f31d5232ac72c8e651cf6219c2fe8d8f164e189c79180c91da6190c7c38bb7197e1e0464b86d084b702dc03a855f004e2ca463d8b2704d20334592855d164229fc3d2825b1046216442e84c905fa1934060848108ca2c4452f81a914e9096e03a8c7b164e2c9423c855d16421e9453f802716520f8413480cd04b631ec5938b2508f2031c06286430fb5096e23289bb1102196c33b86a3158e2c4443f88a3113615c406580c9041a18a44cf86430c0e05f43c2850504be06ec12d40b7964a00040138b2918f62c9c49b8c3f016d02e64da8a7a816f09cc0518c2716d902ce1908046815321e44438b3680eb01d405c80b716d901d605c82f904ee09cc03a80a9091a0c8403a80b905f2009c5948c7b164e0f84228827704e609ec0f280b30a62311c29e854517de0e44148807b164a1e9445786a510b221740a188ed00a20dda240cb2516361a5431f410d8bc22fca054c10d015102e659280b90bc2161c63d8b27004e1a9459440b981e62fcc539807501722db202bc01700222cac24383c6804f009c13b827b0642155c2964027890203cc18283e108a2135402b802689030c842ab848104ee09ec296445f8fde01ec1ee418b8c9e28e206ccb211652150c22f80d9031513c659482fb09e21392428c8511cb2399268cc91712d93436027855d06e5101e22780a305fe101a360c3330d813386178894c985f1b9461740998272026409b4cdb969e348c68686b499ab35346844c778232330c36c4c6b98d60252192c32505b92a5e54b8b2297c324bc5924a7793be0ad2087cacf0bba2ca44ef810e8da7008c00e86d29207240c63b429b85360aac59a47438e862c9a4decb2713c226f208ec11d17de29da5bfc0cd0f4a3352189c3130c5d2d1e66d8e9c921b195448687f30cfd2c7e6cd8db08907325c670440d96562ca423f8b230bf610340e281c7078d1036594855716562c8c2fd8b2908fe138a02fc05f00d61032240c0f316520f8422883050bba015c013c48309020ca401382f6900f0c841bd48019aae35644008807166d29d62b8825e919b190c6a748bb936626b42684855964a26dc491863487c30f8406580c90c862cac066874b964a248c5a946ff8baa2fca369c41705d20c7235dc8bb1649))) (q (q (ReplayFast.packedGroup 6 0xaa427e47a9857618f20a2ccbb028a177a199c3331a12322c5bc86c08e6f339c67d45cf96a630b22e3c5c70b9e2812337c54114ea2fa46c583ad188e2c1a0f7cc5b03de339a312c7970bfa30a22c2cd330231014e17c805289cb286c51187a089bb2ca42ab84e487ef29fc4c5439382320fdc66142d995c22522121c04f0c3906961c980a513be2cac5198a2b1b920694156809500a20c8410741a5889e277c59585d3034a0b641c980a508f20d5c2b983c7045208bc1da804b044200ac2c241a58aae0e4c05289df1656278c4f08479034a237413085d30c4a17ec5918b2515ee17d42f78b230642174c2ab8b25146628ac48b83b900f624240bf81710c3a090c15684dd04511896496844f060a064c62a832118362fec3058aae85932c943098bb6834f17441828cf2834b277c5958393014a09942fd81a513c2278c5928b2315ee0b2427b82ad06ae18940d3866e8d5725cc3fc8d688cdf259c08146258aae1892164c393034a27844f18b2513be2cac2fd8b2315ee155c3378bcd10a62c840ca82c88cdf0e4c0d289e113c62c944ef8b2b0bf62c8c57b88f685b30e4c4ef8b2b146628ac4f0873705b21aac33788dd034a36ca355c32105b22c8c1c987330e6e155c5198a2b08f2370403d861c8d172c843d98d248cdf048c59188ef00f6349216cc9df165611e42fd85570ba20b6459585fb076a0ecc52084e2859729fc16546418dba2204355439387262c92312c40709b70c14227866e8727277c59588cb16460c842ab8a31146628b4515807b0726136c028820e89b70c1459087a50ba6025434587a90146113c3388c790fe6189468c892c8727232c591807b146628ac1908393055a0254028820e872711444ef8b2b0ba6282c00c8d931912282a1c8c38b072618ba1c5c38b0721090e2288a33145619041b980510c3a0ab41e1822909b6090c1258a04925b0f14618492996422ee44508c749197277c595855708f217ec1908b2b0a5a1d640e283c68da71b4c51a466f865219bc12348b98546090c04b822e8f1b1e344be897904bd22be59187b30ff9114e3608ce68677114c19d42cb8ca60b2a456c23f0ee1219e36f8b9a863b0bac18e44c5898a2e0c26048519b1e17f46cb8d74849b0934594466d92462cac2d5866c905736e4699870d059a33542ce4119823234246458b791a8d1f6e2d8825a8f5734cc3868d6e83e320b40f8459d8d861b4c4178a350b391e0e73e8c8c8eeb39f469e473f9cfa219a396ce7b1a791c9e56088508e132b047334703956e2142378cab71ccd1bb64658d868dd3232c6c4400b9196002a061c0c31b0d1b4e0618d888d87030c005433386661b0a364c3331055046608c86c2823b042408e45958f561652307cda71655044e4948b2a820f041c08945ed88c62dd2295c6ed18850d062f68b22862b0d0418a44cb8d922c8a217c0a316f50e361c68c6888232f3c5954075803e01d21e7ca7716550cd63ed8b2a864f2dc459543238a562ca216bc31f198909a6158870884572f74595412191722c9a055c159015500e61918038823f04943784117915e2caa08ac11f0242045c08a822a83473094595403781960c9c0e3803681cb039459540f585f21b4a02ac775164901261638e45164a1b94024807b1642296c13b881b10320aec5a140499a660b3406181a300aa2cac2fd8cc30182046416b82691b12363c51a82a91aca1c0c19a8a9f0e72012407a8135013a190c6f04335837a2a7a0ecc8f9125a0f3a0d1c1a30dca2c920d1c2c71c8a068c6dc88cb04d210420d1c33510fa10bc0d184cb1032076440c873f1b5d076627e87ad11de076458644cb834621f43bd87830f561cfc6d7442f944a206c40c8b42866b330c08c882b1b8a096a0d1c87d1036068c3c1872d0e4226ec5924055866a2c8403d8054859721ec6df4055964a0cd45908b23037a0b2c6e386e9055e0c8402a42cb9b76232c13482cb18f6342a124cd4d0492342219ac335164620743d2860f1056030c6dc8c271b8e10420f8c82f03e110461658c7b1a150cd6208842f058e39145bb85fb13fa0cd45c684ca866b27f419a8b25085e11e439386fb0df211544568b29164e15642a08a3c8e4f0b1c722842f08222ddc4fe887b103a1e9419a85fb12021f5c5d88789164e1504265433593fa2c945ff8cc30669132e23c8a11103a2aac6888b2915a62e2a19ac8cb023220ac12d82690669104659281e3099634cc16680c317fe330c08c82d71b1209a40de8a3508220d3a265c8cb1a660b3412d826903c62ffc6618119066b2a7c265834f178e0cd2217c42f03c62c945ff8cc3023220ac0618d8f184e27c40de825b0e4d27c62178cae8e4f2a7c6c48a350e063592217cb25085e248c2fd8b7718e629122cecd0b059507c60f882ca885f27f4592859d0bf610ba2cec9fd164a2c9c40e8727173e27c464284730bc216741d987e3020931ee6c48a34950b113c5424c779b1e17f441e45b1823220aa265cd891b0a16c2163c4cb058e2c92265cdb90996232c6134c4b9b1e17f458f42c793fa34cc16680c31b1e309c2fe88471b62366c6c38d891af60b5c1638d8104b50b1e595881d0232330c63b82a904b6296c625424d832a0b1a124c24d18fe20541244c4b804e0c840de8054988f0bac29a4c279b1e002c2fe883c84d3002c6c4882e80ab2c84027844f04d2) (ReplayFast.packedGroup 6 0xe207cc7a7004a29c45a080f916421e9445086f30abe145c32d88810d9607da07cca9300a60e2a07ac0630bf62cac40e80590c8e2c92076c04b0611018e031822b103a2c9401380ed01ea11dc0e281b716421e946268b5310f609fc0fe8a7a81eb08ac40e805901ea191a076c0630456207459281c701f21b94297891f01d904ae59286e508ca26ec3498b1881f30044006810481eb11cc2ea8cb081ab028c1548302818f113c52f40b58702311a050ca75051a362c02d83ad188d02562af8a3c80c70284592822b124626d4031809510ca26e204ac2a9012a028a050c07b164102562a086ef1c8a0284592822b00c618447548e59136a248c37280c71d2a35ec41685fd004e3b4c02c80b50006006463f8387012a1e3c3e7862318ee17842ea85dd187e3e1c79c8f2501aa23c43768d3318960b34423825b10ae360c2bc8f5d10a221a461e88711a7e3ad47658b8515fe25747a68f4f05ce28641268be90cde14d425880f8812b0e1c03188a1164a08ac37280a1161e248c227874b136a031c02c80f504ce17a43d289b900f624a404a40f5870e0284592822b00c622843728b0f1246113c4da80c7004e016447889b9019e02542af8b17008902d62a0806311422c94115844f136a1b94063802700b202d43778e45164a08ac37280a10e96018c4e889cb114226d449180c71d2a009c02c85e10baa03d444c828d04ce23842f483c10e821e9403d8ac9158a073427f8005032e310207ac22b164a248c61f8f250bba3ce42ea8f870c223aa44508e591af620b476988f1050e06fc3768d33105e199c1668c4b13a6144412d88471b06215c7ae8851118502d607a88a1136a1b9444c828d04ce23842f487a500f602d431840f591e20a1c0df88810c62001417e82c30cba157c0fb40d5905a31dc6c78e4511320a3465588e11a661b243d58b4900f6030c6c18a351a8621446cb88470d823d7439b89dc812b209404a868b00a2132422a808f03aa074c54e855112d206ac0ff818c816b00140e640638456028472c8b250dca248c22789b5018e3a546bd882d0bfa009c769805919862b7405182a90b62350c095802f026a030c3ed8051105e360c51a8063164a08ac491844f0552009c051812b009604d401789b50dca016430689a510ca1e7405a801304ca093c22a83e511a605f459f80f4816b0164592822b124626d4432879d0dca2694306844f0552009c051812b009604d4017870b1102196c05a826d002e2c6c08281e0816b091c6b382ff022e0354089824f08aa116446984cf02fa29cc11680b50981018e72286ef0a82211c42b85791a6622043868d471b1e21443cb8ce7187a33ec69f8cbf01da099c7ae80cf1e72018c2af836d0282175461f8f871e4a0d1465d85111752051c48641418f4a22043e78631158e0014175899f0ed21c7a031ca3d058611e431887d10bc2018c5f4884904b903b6592822b004e2c4c4408541089e0aa4051812b026a26d437280c7195e1ce42cb828f0ab6153c1b68b99198e03b438c865d06b503d602c822b07ca05f43ce85d90c620be407a8b9d08e612f4089840881eb359c089822d01ba130206ac65b1102078434a81410e41028619081c903f2009c04082b5164a08ac05085410b2a12441308c4e814335ec1ae8d430dda0e34592822b00b2312c6c7882d105e009c0fc808114820ad406a85e901423aa47c385bd0dca17f476986ef0a820bbc2ca88810e1a1e944dc8667104a39647ae86c50c3615245ec8b431b06060c79c80411c8a21446cb8cab0a2234cc4238c3d08ce1b046b88ce719f6393473087e71e4a129c24e80f50c5e084c5ab86a304c60d646358729175507260fc8027010229042de8b25089e028c1548caf0e7204ac017813511320a3c02588b50e1605dc3b9806d126607245898b3f04ba15046118a6f08722e6213bcb25126e09dc26489b886bb07e40138081148215742cb42b583f2009c0408a41164215742cb40a183f2009c0408a41045601641e082b512c62c82040c0a10756020215acb25045624bc02c8aed071a07e43728027056a376c4128663168629042f4854105de1ce4131835d164a2c044e783090096313a1aeca6f007a18bc34381e5032e1e1c46c84c904c2313a17ec38105d60d72126c6d70e3907de17e81cd0cd627120e5c1f303962b242aa419b84be267c32a819b0ede19fa0e5cc4903ee25320e4c6e50a5a2c4c588855b198d063659088a10f4a073206ac2ad114209f2033c18d09d501060e3804080b32ca4182846d09ba01642798557089e0114190838706fd016659485dd049a2c842ab84f1060a006404d8b2500b2035459188a10de6072449187a50f7a1ff444c87d100ce26d463786348393016459280d516461bcc594846d1656072402e88868393177424a40d59652033e23685570642304a02cc3211652155c02c82b7003213c43434059965217741268b2501362c842ab830508da17244658059084201ac29f8a3d16461e9459186e5121101662278b2501362ca42ee824d1642155c182846d1022104c2a08a3d0a662c8c3d284ef0dca24b402c802b019e03540e581c8925b24b40348908925b2c94591844f013604c41568c34921322045a248cb9652177445c48538706111c1be46fd8f62249c2b9415782ae05644128c9084a7094c37e4313847613cc18947b3855a)) (q (ReplayFast.packedGroup 6 0x9ee13d839082af30d4591410982ae2c8a083c109020d131649288668677176c19d447d88fa2c9a260c4c5164d12f60df89848157054c055411f8df6047a25ac7f70f8d12c62bc886a82db05b461c44a78de603345f6449f95ee2f0a24ecae70f1912564da864a849b2b6c3b3824c892300dc6aa44859e722ca47548649100a15dc7968f41133a1af42c6830f0ad612147a889811e9a3d3c21c880a8903002c63b44698892370a232c5f50bde34ba22fcea908bd0446228811088bf22ac01c8eb488b33aa443688691d6a107474a82fc807300e43ba43cf8cfa13541e7443b99b21dbc66b443994ce144c55e43e599b2335c691876f13a50f3e3fc87fe8783393c68943ab9b4a08fc6d143a7804600841cd438b8032006c1cd437f965624d46bc40c7818e15da1bac6af0d1e12d21b4c7811d390d7653c87c686b7207459541f79b1e07da1accb2715c223243cd4093903a024a1a2ccf110a108961128ca2865733fc3ba4327819a03cc3bd43099abe084a17ece4d008107de67881f685e733c43cb42ed970a1202020c70900810ad63778d4085232cac4ef832684ff15ac7ae848484ef0c14227837484d71784315868484d30064680404386d22caa018c031008615f207bc0f701f61bd20e0c12502a61902015c1c703822c845918269005600a46cf4269838e06fc5918c3484cf363c2fe86a884c7173c591424d8eca2d243b683e88487351c111c8a11985084e3778d3e841b17f459841ff8e1a33c46dc8d8f03ef365c0f2c5fd1851040653f8bc1133e040412f41d5838e070459081bf005600a45918d9f1869074e23c846d1b6d072e7278e5913b6398474e87751d6e21bc1a38ecb1d9a07263758ea91d6106de59186f30ff90636156822e830721ec54c403f817e00fa0bbcd8d1655051e2ab84da82833934378413f80a2090a09ec409172a103a095ce4f0d7d049e1e2843a823b0eac1d341138b86168c41b410f964611a45bb828081eb176c13440d596b23102063cea90c91028601c873e8103049c1b94075860a17742278c2a80db1c346a38ce680c708e450e4053814633da020c78300733964730402f964a1bcc3ae400580c6009c2fc85f304ea0c840028387089e028c0228b1318422c5c09b854f19dd0096051802e800b00942a0832100c617ec6b6805919962cac13a826b0be617e40138b250dca113c01c8063000a35b4020844f0bf62cac02c8b2519961b943a58b0f04ea09ac013885910ba218c06789b50642016403d8b2100da014418486830e52014c3e8406d88be0f743f9806d0d461a7403a40398f3a2124440852f01462c4c09a8b5b04ba0eb41758039198e1c7a03acc010fa101b63fa87f1104a26d438d8c9b041a193c264845503a6072c34481af133d014e3518b548083016459280630bf62cac0028d6d1996009419085410dca09d41358b77004e02d453a80a10c5e09743e8807b0b821e74351807d1642217443181e5032e061c029830b135a26cc036805106121e9c3348041048d01b62a0832119f223b423c866e80a71ddc36a84c904c205c43858cf880830004264402580c617ec6b6805919962cac13a826b0be617e40138b25136221945c5879d15922b14424802514ea01ec59087a500822c9401380c70de62d0406a404184ba014c379885f0df21bec184811308aa113c051805111a62c4c09a83dd045e08b453587f704f614ec020405385f201ec592805906422d04388805316421e9445089cb13a213441ee8c0700a2065c14882bc80a7028c09a813f007229ac28685cb084a0472020c54f0ae900e62a78052804b016403185fb165635b46658b25136221943ce826b08ca2c9437286a30d2a084458d817d07ca1b82002c06304ea009c00280ed00da0104177854106422c9403185fb16ee09ac002844f014609d40138309008a009401c847702ee105c09a85f30bf21b9443e88130a9e0dc41b6871f028e331c12e850b19a501b604088b4809b15044ec8b09136e346a020cb2500c617ec0128b2b00b2010449185a88083018c5bb847702ee009c00280a30bf62cac13a830900a209b4592826b089e0114012803915ba2c843d2804115be0bb409a813d027e016444085f30bf2248c401804d02fa01b45d88bf30fee172c535853f0a9e141c24f404d80ea172c087804c80eb08bc25f84c101fe14fa026c53f097d01065928651025500e623b817700b216f40bc822309c20be45c883cf08310096002806304ea009c184805115ba03b40fc8b7710ba218c33182470e161dcc0cb861d0abe204a002c0250aba018c290854f171e145c0028b250de607e42fd8b2b04d62ddc2f985f900820bbc0138859103a198c12385bd02f205dc60782f300ea2d5c1d686a3046e2fbc1ac8199088e00e2020cb21137100e621c8756804b00140318b77004e204c040870a800b018c19580f5004e010413585bd10921384012800517f22c5a002c03900c62ddc013832b01ea16f4020826b1092138401287610cba001459286f300b2157c28b855d009a15745908063164a17ec59589bb04ee21944dc404d94de26dc440887f031900961958261009a009459080f9164a1bcc03185fb165626ec30684c9137103e62a082fc8073018c07a80270656010413585bd1092138417682f9000a2c9437985fb165617cc2fc80591246022437a80f9001a) (ReplayFast.packedGroup 6 0x3d347a784390c91049659382a108ee01040928b2516ee0932150c041024a2c9c5928b77083205e4126c1f90db20aa422780a3039e2db402584a9177604da092cb27024a11dc0f04033808a00cc1bb4125964e07840bc841882472c9409281230dc61b6a0f0c2a903f21d840e7c6ad116906a6386879719f6363c673414d8f4a06fc13e4041829a0aa40208b2703f200143568a4104fa032c5b6870b02f210620a6c14d112a2c9a0a6c14d04562c9a0a6c041164e05342398d4e829b3ce45948cab0d9235ec06186c5146a36e468581f100822c8c1508f25164e360c59087a51102363c2fe8d9718521c9c5928ed302121cc458d8e4503521bbc19082ef0a82393438480a108a6316c35f8cff0072345474f8f5d0d96126c0a681ce835332ac3648d7b01861b1451a8db91a1607c46c18b231642010415087a51102363c6cb85fd18521c9c5948b2508a6316c727870901423b4c79c8f25164e3914377832105de150420c86bf02fa33fc34880391eba345474f86cb0b1614440a6c387009a06a438f40bb84ba105c05d412d808a053409641cf9546126a020c04104562c9a020cb27112a010430883e4808301041908b27039e2c9423985ab090a2e1a0e7c04116422c8c4408b53039e2ac439a41cf96422c8c4408b2507ca01045a983210f4a26d43de82ad164e2ca45a98aed014617542b487cf1aee2452020ccab0d9235ec06186c5146a14bc6c18851069e363c6cb85fd039e330c1f286eb1e722ca4590870d1d2a3c946a18f5d1a66114c67d87270af207846dd8c5b1c9e010472c89db1d3a2554769866b0c923d347a7880914ca299c68f41e1800a2c9a0e7ce9519561b246bd80c30d8a36e40f88a351a162c8c59087a5164a04241f2891b0dca1cc423385791cb217f46c18d8f1b2e30a46af830911021fa44da8b270a820c843778cc316522bb43758f391e4a093423c8455154214dc7ae864f1232157c699845318b6276c0e58e9d12aa073c74a8cab0d92030c3628a351a16360c6cb8c29061225547ae8b210e1a350c21d81e1181a28644048f4f0d99073e5a485c31ac6202468a861313561bc44b081ce849b3a5465586c91af6030c3628db903e228d46858b2316421e94592810907ca246c372873108ce15e472c85fd1b06363c6cb8c291abe0c2444087bd1136228c4da86ef19862ca457686eb1e721c347928b271a861d243b28ac91eba34cc2298c5b13b6072c74e895506ba3c945938cab08761954606871910120934366435d86ba1c6c68a86d286bb196c30989ab13920d720f0c88116421e9432a866503c2115236fc8d90991144e36f89fa87cb0f945938005164a3a5465586c91af6030c3628a351b76342c0f88d831b1e365c2fe8c290e4e15e4754845318b6393c38480410aaa3d7459383210a2616ac2398485170d144e7278ed31d2a276c2894485964e11cc01581c51acd0f967548f3916421c3474a8f25164e35ec65586c51b061b240618a351a862c8c6dc87050f4a07c46858b251246363c2fe8d9718521c9c2bc8f5d1a66114c62d8e4f0082155476988e510e232fc68a83e509090d76268835d166d10ce3f68808815327244e686e5086602a444d87bc8ecb2b14571428f851e2812241c4831a291ca617e8cbf0e51052e0a58b348ec32db407644539a86114c590475d8552007c0108bf116e603523abcb9105f218c20f7cd7b1326324c1d581ee8a273ce45948ea91e4a144c59347399932097a39bc5fd1ae91cae3d2815688a734cc38684528a27117c74e8eb10a250f061e08e9c8e37162c12683e90d3a26fc38d47299d3a17a2315c18b049d17260e28cea8a2721c45c28c71111617242908f4d1e9e0c3c2898a6709e22af431544859ac231c444584848e433af475f899319e919265c28f2510d629241a3864887cb330c65589830a923ac474e83c107ca0faa378c3f10e55126e7a68c0b093608ec5b243cb8b5e034c23f83ca8dcf3cbc2ca4503803e140a2e7c3510b9d1b862bb888b0c4e3cea369c8090d9b358c2e143a3899a0e8a324cf25164e3cb42ca899d0d7a13c4324831a839f2ca43c787ef0f32073c3e646cb883a19aa362c6c904b51b0e59589370f851abe3748a348b533d0418d8f570b51128e754841d09451aae1c38c508cdf13c418d44a390d2128a325c5210cdd0e6e65d839b110a33fc270845f0c950c7617c831c8d0b12ec34246a985a22922347c44f01460c0a345c5fb12251a2668782930d991a1e69983328493363c3698249163d1a1625b85348cff1a845b744a390e21942194c4a30652134a33ec41d0bd321ac4aa83470bd1173e29085ce8cdf16a418d466b90d625542e446639d621bbc66e464b8c960c6a328c9830bd1192e59784da8c931634320c88b0aee133479c462b94921af4796899c8aeb3cb42ba460d8aaa3ac443885490bd322145c2852118e2173e18d8f550b5117264388b850b87221463885211eaa0c3c2d4c6bd09e1165e4078f5286a30d44444459586a23d1a2bbcaff111115d657f8f468ad73adc76645559d6a21b22a4ceb51d9914fe361883c8a7720b441e452f8d8620ba005c00b105d14867c388928a1b3e1c41444f19f0e209a270cf89112513767c4882889b73e2441344d588a20ab4373431386262c9a006c00d1609133e4b786aa83a711cc0e943918dbe24e2165c1230595))))) (q (q (q (ReplayFast.packedGroup 6 0x5240a540418bf601020b9c32102e5072e59185fb095905ce2ae84730d150516012807b164e05cc2ae854106422c8c51e847516da2b72063c3f915f101062398538804b00940638b27164a2cac2d5846f015e249c2e98041028a1b9402e83211b260e842288102828b009459580410bf62c8a097c055077e0cb41d0412388c60932063cb2100820094595856d024604bc6dc8d7b19561b146c18d8f1b2e17f46148cbf08a6316c68a8e9f16421c3469986ef0d92030c51a8d0b1c8a396461e872d198600e442387031ae23ce402080251a863c94769851b1d2a072c404856b170a31c444581451e5a031c3758a48828b2cac7698f25164e3d044ce84dd0636136c35b8f510b2e3d342848465058104be02080250bf62caa076c0cb01d903566c785fd08a633ea012c0251642180c59380051b76033c7ae8f39004a2c9436c80410d7627444e589b50e3a2ca405b8ed302461bbc7228cab0d9235ec01c80c30d8a28d44238e5910ae342c61e8d710c222c8438680d51d2a34fc2fd8d83025e0eac6148d8f1b2d035602085fb02461bbc7228cab0d9235ec01c80c30d8a28d44238e5910ae342c61e8d71004a18447698d831a863c9406a8cab1a661b0206ac625197e1cb47ae84a2816f162c3a8888f112e0fa201cc0c30a5d009601c8305089e0c845908025164e150423685570f6a02dc59280a30bba306c18980a98dca22045a240638a820c84175838106c100e601c8f3919561b246bd80c30d8a28d429781231c8a211c05b8db91a161c0c02080d30dde3c945938d831da6396461e8d710bfa363c6cb8c291c9a32fc22f8b8518e211641a38f5d07ca3cb424180c680731bac79c8cab0d9235ec06186c5146a14bc0918e45108e02dc6dc8d0b0e06010406986ef1e4a360c7698f5d1cb230f46b880d5024602dc6dc80250082034c5948f5d1da62c9448d8b271642363c2fe803908f2074c3b28ba71bb62094564894305de16f459286e50e962c3c4da8b2915da150419087a51102070405487b30e2e01341278a8918ce0e1c1c081dd07aa065c03140d59d2a34fc43588710bfa363c6cb8c29197e3a74241841680c7018c06a40399e4a048c3778cab0d9235ec06186c5146a14bc72288471a161c0c72c8c3d1ae21bac6c18d971852393465f803910d621c479c8b2919862c9c6a18b21083234cc229817d0e1a1e944408c5b0d22345474f89550bd22e1428881d71a461aa205bc025000a2c9a012cb271646033c0128ea900822c8c65586c91af6030c3628a350a5e048c72288471b76342c3818ed301a61bbc5938d831a862c840a284771eba078474a8d330af21c3436086251c9a0bf41338b47016d05165918025039e36ec2fe8cc31eba34cc15040b79e722ca47928b271d6218342b580b6825f3ce45948ea91c8a3c945938e4d197e117c74e8eb10c1a02de3908648814301443d7402596462c9c067844f0dd601045918cab0d9235ec06186c5146a14bc0918e45108e36ec68587031da617cc2fc80d31e4a2c9c6c18d4316423ce415480a108ea11dc7ae81e116da04bc74a8025021e15e469982890e1a1b040a286250e5102865918f390dd6363c0e78e951e4a01047698cab0d9235ec06186c5146a14bc0918e45108e36ec68587030bfa360c6cb8c291c9a1c2405086ef1a7e21ac43880d31eba02dc62d86bf19fe3a7468a8416839f2c9c20c817903c106d6593841902f2073a091c123164201041ae856d1655048e1ae8b2b036a048c2e88305034e113c59385ab0aae101c0518beb028e31541908b4d02f2306c59e41239e72048c591804106ba2cac59286e51da606d45908b27174616ac65586c91af6030c3628a351b72342c0f88f251b06350c699870d0cb6220430a84b316221b0413386250d46393c39380430a36028c03187090142017474a812d1cb2072c7308f5d073506d6219835d1656048c0208b23164e2c8459289bb0dca221c49386351392273402c8b230f4a2c945918bb711f623e4372865b1102147c0ab84b30a26226c2f381b505921f1416787cd0f22135c54187d5017208943008d7c8867048c5918b21164a2edc37288f911f610cc1dc89c916461b944dd8b290cb61e944408c170c72055c28985e7036a226c3e282cf0f9a2a0c11281ec8867048c5918b250dca2c844408734882f3c94593895510122e145248c711e5a0f96445899d0c950d76590812316462c9437287a50e62042458d424d8096123a092c0390249048e09180cf164d049625188a90c19048e02081230bf62caa091cf5d0082049476980d31d2a2c9c6bd8cab0d8a360c36480c3146a048c3088e590bfa00146dd81f11a16119c2bc8d8f1b2e30a41848d5f049a114c62d412399561b246bd80c30d8a28d42978d8310a20d3c6c78d970bfa330c590870d008204946b685f30bf2034c74a8b271a8634cc2298cfb0e4e15e41f281231da62c944e18f39165232ac3758e5906120d746dd86e5110203f4289867a87cb00146dd82a086bb39643608d8f1e4a2c9c13389db1d3a17a44aa8f4d0a121924697843285433a5465586c91af6030c3628a351a1607c423385791d523964590870d00823b4c0698f391e4a2c9c6c18d430d8206a41848d5f0aaa093443886b319b2335c21d8d230ed22d244e98650849b3aa474a8f3916523c945938e4f13b63a7422f860d1d62) (q (ReplayFast.packedGroup 6 0x21e0c9808685af04ac1b442b188f60ecc16b41db8db2076a13ac27518220ac21c8c9b516490e2e52e877086ff133479c89908557158415585cc86f320441e2435d8aa60e141be4353883a09d21a1c99f177a097a198c2f30e6d0c56467898912d10c3616c84da800f0c541f58e4f000d0bee7ab89d685bf3d5428642dd9eaa163216ccf5513ad0b2e7278708858b3d7427042c19eba148215fcf5d102d0ae66b8855485631cfc2aa42a18af2155213ccd7110d109de6b8886a84eb1cfc43541f58f023a7a0efccff1d3d028615681df014102a60548b2283130624595406380c637620e9c063160d041e2fb81068387155c15041a995da17920a9c76516550036009800c81b3054c165403980722ca406c83cb0351069e37181a6820f0ac408341a98a3603620d3c64f0b420afa03bc3b100ed0656440884b15aa320a04fc09f06ba25dc0fa412595c224845ef40d980722ca40928b2301b200d62fd81a7080e00d2091cc31034e113c1d681230789043e681867481b300e40928b230bf604942068125164600e4594847f01b20cc408785d317e22fac0128acd0e9e0c842ab80eb164a17246e089b51232267c16287851906000c425825d11320bec63083b305be0b72087c039024a2ca42e9810e828b22444da8342824b00e4092812f965211fc0d384070aae20440a3412580f62c944da89170dca0efc59286e5136a00e43bb832d11022c843d287b31652174c23f8d9305a609a433a40b991920b62052cb1d11021e9416086f08073051401c807b164100e60928145164a1b940528b29136a364c0e18881025e04945958b25125e051437780a519561b246bd80c3004a312c01c87ab0e1a01ec6a18d330d820d141a784671cb217f46c181a91abe35c43728b0f11020a2465f872d0f4a1f2c6c78453163a27a44f383b9139a26d45668f5d1da63cec4128aa90992062c0b78171032a1fd43f787f1180627dc43f80b914123c8c536867d0f1a3a7c4268d15109e316c1a985651b720c342c9885d0c3904be39a85dd046204ba0e1cb2b164a24bc37283b9004a2b344b28740833f063448141958316193c3f783f107e625a2052c14505720294595881d10fa2c943f4827504f204941908db51652033c2ab8b270a661b0c0cf87a50f12283c13b4069812e04d403483c2814b2cac0a2881d16522c840528b270ab211b42a08b2507f20c8429940a596560ae40a2887d103a04945948acf157e156423c89e713d21b7419081c30a66151c3c48379165620745678abf13ce27a436e87ad11de0dfc4a0838b014a065415981d286f31dec507827504ee2c9215ccb25028a2cac40e8125165236d419083911656051409286e5064220746da892f1652254459087a512020ab41bc8b270a822cb429b82b909850e466a58a13164215646e043798dca2cac40e8901055a1b0c3c4827701d6283a1a1c6a105ea32841ff423180321d720a2c125164a2c8c5948b2b019e0c842ab8b27028a279c4f48d2b077227fc2174145965204946c98b2305522cac0678b27159a0c8448d8baf17d609a42278674821f364c59182a90aae0c8459289b517d609a41a1812f075a00dc02280cd028a043c1ea81fd013a08c21a1cbf111bd09de5958acf11221e2440f8d79073e0e4212bc64f123904961d58b2b06f204940128d4b1649049659583791b722c8c1a18e9507563aa479d8b2919561b245928ed307a6352c72c82771b2639146bd844f0dde0c142ab83210d8a030c60d8d8303e228d412b88571a1615e461e8d3f0aaa3d746c780591b2e3c8c614812486f30aa459485dd089e0c846c98ca70741049665f8e4d06f2140c0924343965201d201ac3210aae113c52085c90a622db4123804b006a0d0c2f843d5845e07f408743ab96422ca448743799d52117c74e812506f23ac44ca8d048747226c59b41259d520492180cb231a960c020a4cea9083a260a098c5df18fa0a8c0a4813087172cac1c5874686f32e141bc838f07463c8c1d543d38dca26ec595863f13d60f4c34a89e90c250f4e595892301fa0cd21d5cf2d0b2a173c37086270a423cec2d4433b8ab60cea1d3cb2b15da277c566891b0e910e7e349839b814a0f4c1e1438b97ce1cea0ebc3a703ad0e061828c1a86f32e141c78d1d0b9d0d86157887886bb174404f8cf6863f0ab40984313819a1b6456e430180f62c82167c3a31e450b2620e895485831fbc62c42a18abe15746ee428f88f21172144ca7f0cb6144c391849684ab122c2468a41049b2c8c5b6896a84530aa46a786ad091612343b088cc844b22644408b6683c31b5c440875083bb11d45c341d7871609541cf41d38bc208a20c4c4c90cf5021e2ee88e6804b00940438b27019e01ec591417385120a3a0a2c301063e0de205dc463199d02de18285d109d5021e0a28705028a2c940b98b2b164e009435d89d10db2272c59489b50e3a02dc587832d08a2184475489231da632ac3648d7b018634cc1998a350072360c428834f08ce363c6cb8f391e4a0a9c0c485fd0dde39647ae85410aba001451e8047058628bc6dd847904ba3254317826b16be30a43a08d5f1ae221a443888850a420c6c27886bd1eaa31c45c289831a7e3a54043894301762d520b9c17300f600920b9c025164e05cc59141cf965617ec03d8b2282972db423841499e9a3d3c2848cbb0a1e) (ReplayFast.packedGroup 6 0x2bac464818b0371066e74a8e591c8a266466e8eb11ac6066c6ae400b99561b1420b8a351b1e001c5928b271e46002c5908e951cb23aa42fe82571af6254c6ba834f08ce3b4c2298cfb06120a8443882a90146001c59589230072189c1908ea90f961a9461f8ae917e22ff411787cf038208fc2ab8f3903fa2e144c18ebd1d7e0f3c55e8ac317b5095e12b8b268383028c22781c0850711e451e426b8aba0c84023800700721a9422782c304d5095e01c8b2b13be04941018cc883fb31c42bb81fc849b028c227875683bb15040df8ab3029a077423b8b6c840f1b644da89230c6908164648aea83c32c8c03d81e11641080e4da836883fb0b6416f866e83f729241c781239a3a222c1608123063507860038b2b1a962c92004cae90011075e68e888b05820c3c091c4f102230b6417d82cf1321001e00385fb164601ec6558d43082e1b145908b25000e17ec59186e51da636e406985ef0bea2e8c75486c9007228d444087a51a16363c2ce873502ae17f428d83e51136228c74a823703ae048c2d58541008619b45e28e5908ce078400380d30a362c944da8ba3022220ec10189a9097d07866bd802512a6189c3e58c290d120c2437b8983170a0e3c699828908a61b0472283d318b632b41a88805058a202c0f0831a8247001c2fd8b21164a2c8c3d288810dca0f9411c823701a6146c74a85d516d2055c451889b0bfa36e465586c50d9216746c78417146a342c76985ef0bea3aa401c8b271e46189c3e5868902de35ec4a98c290e4e1bdc4388e590612260c5c28577058a0c6c26d82d918e23ce463c812283c31b9c18641c181760b0c318416f936a2c8c3728257024a3292088c00701a6146c59289b50bf62c8c3728125194a1c9443e849502de2f140884007800e0704020807b164507065908b25000e036e2a0847306422acc11589b50072175406d84730b5618641da85410562290430d40db9646352c3728881004a1dec27e87cb18ca277c55688a3032e14dc4798bc8817701146ca40378dca26d434e81c116aa06bc3d44007800e0c842ae83f2800f32ac20b86c5146a028c2ea85fd1b1e00e459386271e462c9475486c9000e146c74a86ef0642113c2038037017636e42ce8d0b03c20ed476981fb08fe190c79c804b1cb2119c0fe823b04720eb41bd83df1d7a1bdc4388885058a0c3c26d82d918e22e144c18d3f061230f46148e4501b6254a0fecb210f4a02a206dc0db1af507ee7698cab082e1b1451a8007164e02ec6dc8d0b0d92167422783210dde146c74a85fd1b1e00e43138f231d522cec72c846703fa08e41038d7b12a630a418482a110e2114c62d8ce519ba3ac42b58b850aee0b1418784db05b231c42ba81fb1e7107f665584170d8a28d40038b25164e02ec6dc8d0b0d921674051844f080e00dc2338e591da62c8437283210dde146c74a85d50bfa363c01c86271e463aa40c682831af6254c2298c2918b60c2467282a119ba21c4758856b170a15dc162830f09b60b6463885751e7229245f583e083f70f8452441e19956105c3628a35000e2c9405d8db91a161b242ce8407006e0cec22783210a363a5459080a30baa17f46c78f231d52166406b85a703f608dc103862f04a235ec022895318521c9c72c8b170612153c1508d0f130607820fdc7a5014602a20f0c3471da60bb205dc407006e113c19080a30baa0aa4013822f03c20ed4520828703f62cec24686430176012c341863083c3028c2ea82a9045e0f442cc8c9d040a124201bc0a30baa2c8c154822f006e0ed45208b67049a07ec2468b3a806f17541e88599091a07ec6304007964a26d459080a30baa2c9c01c89df159a1ec42158321080e001c37288810f4a2c743e58037076a164426c81e116421e942278321014600e4154802714821f3c5e988b106ca281c59c869d0ed22d520f0c7e909fa02a45b48c65155a228c11c819711e60eb45528bc9169900de59287cb0f4a220437287b1159a00e44ef89b5108600dc3f484fd155a228c21c40079956350c20b86c5146a1b241d58b210e1a2c9c59285d5014634cc3608345069e101c19086ef0072277c566842b0f6226d42fe8d8f0c4e3c8c7548b231b760aa466881f7045e1c9c01a8f39006e0ed41d485911da6290474a88b103c22d9c1d28cc303fa1ad455e83551af61bdc165800710e234fc66e888513060b7201bc0a30baa0aa4117823f00721f3c2278afd193a000c01b834119c60c54460899f17b50d0603b88cc862b338c18a825e850726d412b81250681078601c8b2713be10ac36c89b50e3a0c845908bd311620e9422e852b0ea2078444c8283055a07343d187b713a90cfe190828f80722c9c0de8dd7051e23fa096cc7105b1044639a881b1032175412788f5115e05bc27e8c6502220ab442180a307ca04b402f82f9183107be4c1854903de0cfa21cc8f315490b3e1678f248017105c00544338dda002a20ec6e90015105e34386e8881b161437442dd970a3ac46388a4913220b647a882dd04fe0c3a1fcc2f303c90fce159844f0baa28ba1f5cea9083a1bbc13c43e983ce261a188c9cd06210f962ea80a316890f4e72c8ea91c8a17f46c78c2919be0f2e7548a491496066e0f78706830305840c0819a876325c435c43ab9b1e17f429f439f95c232041ff427d9646032413e40ed855203b21b4c6e304ad))) (q (q (ReplayFast.packedGroup 6 0x2c8402580bf1b3d033e2af813e80f3245c570878911220732034c53d0a9a14da026c079164a01a44fe881d009a03d45908bff019e00144fe40cf964e024c20381e100261faa034c0f5164227f43d28b2903f617ec23f80cf0642155c2f58b271b5a09bc3308079164a03d459089fd17fe1fdc0378b290aae0c8423f80c100d2174c16988bc83f701e459280f5164227f43d28b29103a248c45f80cf0642155c5938a3d0f12151c1548a0f15a621ec40e87891ad60b6c34b839a821f0c14227810e83ef153c2ad837106de30ea0f9c3b305ca0c920e6c9b50d22320a03ccb2b0bf601e42d78588828b2cac03f86430bf61fac00b893a826f012c3d3406d9a6601b205cc357048d02662ea80a31b521f3c09f4079965602642af89fd004e051415483210baa113c0518cd101760b0c1ec825d026e01e405c4145965602642fd832117a6071c0e287e48173012c3214099964a02644fe81f301ea2c843d28ae1165617ec05c847f01d6051205ccb2b13fa03d459081cd017222840fb40b996522cac0e680f5164207cc04c847919021e241ed89fd0a022c9448b887b0f4a081c34f897501722bdc1ba824f04c2190c3f18b2a83ef123424580ed0c8601f43e941cd965617ec0f989fd01ea2c8404c8b2506421e9457083d107660ed452088b1028902664fe802706422cac0e6855f03f6123404c41cd93fa0c840fb8b2903e603d45908b2b0baa009c3c487a503f612341ed81e11142073413881fc81331754154844f0146334405d822f058609740ed8b6b0131081e590825f133e2eb20fec2a9089e028c66887cf060604fc67441fb965617ec1e883b3076a1faa0fbcb2b0bf611fc21b855700ae0ed443941f396562c9c2fd822a83d30304154868e821b363c08681e483c3175407683c5035d07761da85be80df04ec03741db81ae0f5a037c03b070e01ba0a2c9170289075e6c986748393159c0dd41af81822a120c7ce9505fa26640c0ce950cc615220b9cd4707f1058659485570ce5053632c84988297155c1828b4c821b1f6c6a18b211a661c346a38a6881eb030415381bd00f60a1206dc955039215aa026cb2b124632da01ec00700722c9448b803d16562bb456982030e762084307403d8bf62c94590803d009a036c593404d864222442fd8007122e26d4350803915c21d3c31e878912322f5c1ff899f0f1e1dc4422804d0abe0e645458a89082a29f417a84bd074901364da8007122e2b8448c83210e9e267c35083ff0f1200e45eb878f0ee220cc4d3863d024a22442fd804d06421a84003854713ea25ec1cf404d85ea01343d1895b098900f65908b250079013615485fb000e245c4da80390f4a06fc0ee814d193e2d9c13e8b27019624741058ae11906295c32187bb12321e3c2eb8a070b35011e19082710d360eb4026403d855226d444885fb0d4205840af81630caa06040c881db092a033464f843f026a06fc0e3809d0d22091c3be8d2c801711cc5c34007801600940038b25056609aa005c0070aba0c84023844f058618bc0518d0d05fe15bc0f0807b037a03d4589818f02e6052a003c03d1642001c595800b021a1e94592815711460ab444086e50072078401289df00ea028c2278321136a248c3e588f3187e2e440e087cf060e157c2a8410d807a2c84002810d164d00f65918b21035e002c5918b210e1a32ac3628dbb1a8634cc36081f71cb2105c51a8d0b1abe1bbc364859d10ae0fac01e41af804a043601c80071656277c227800b06422c9449189b500ea0aa405187cb0d4a30fc574810d17221f3c117824d03820c1c1b880030abe15441918a550c52230434e81db16aa0334110403d889e002c1908b2504062244350800716562b4c49189b50552028c76986ef1cb200e45c58821103e110c2f0834917222ff417c879f1c8a26641958149170a0e3c0d7800b055201d479c8321164a001c59580390c4e07f47918b2d007a09320d7cb270a822cb401e89d916fa09741b384ab15de1c52005c00b00f6002c59182af164a075c0038b2b124626d40058313055e113c02783210ade2b4c3508891129607cc5aa8191035e097c14583ad15de1cbc10341d784d6009201bca0314021f22005c00b1642113c1908007165600e40518b25136a248c0eb800511021e9437283010c2e055c01282ad1146277c56680370f9630fc47987cf045e09a40e082390abe155c1d68551060e07a4403899f1a91075e7548e590dde32ac36286c91b76167442b8e951a86105c51a8d0b047e17f46c78d7b12a630a418482a116460094154800716562c9449180a300162c841908039187e08bc5fe81c1046e155c2a7855b1e7234cc22986c118b607bc6728cdd1d62095c32d8a7f03ae17cc7698d0f03f5075e59182a90642001c0ee8a47157a358c1c781d71da6292212bcea91d2a1bbc72c8dbb047e17f465586c51b1e35ec4a98c2908a6316c6728cdd1d62350c20b8a351a160c2469986c103de0c8459182a90072001c5958b251246009461f81c10aae3ce4364859d10ae0a840cd8d15071e20140918ed3149507ee5c281fa847f2c9410186a1000e2cac5698b230552248c4da80a300722e2c410881f088617841ea80cd0da907be74a81ee8017001c5958b25124626d45938acd0072277c590800b16461b94346874910462ba421588810f4a1f2c01b899f11e6) (ReplayFast.packedGroup 6 0xa440028b2681db00e40038b2b15da2c8c5f0812516462cac0038be100722bb40768b23000e2cac294816c81db03b40b58b230d5a2cac0038be100721c2c6a281b482d72c9c4ef81a2824b00f4592816b164e080c4ef81250ea505ae2ae8321000e05ac01c416d9656001c5f0803917a2183c23c89df04c206d20b5c54105062f420b0c2d906fe0bea07acb2311421e943ec4053809a2c8c03d8b210f4a014a06ccc2f1645014e07a883b009a2c8c029856301ea010c06c86fb10320aec61c88c502c2229207ac04d164601ec5908053113d036602680f50086014c1d485d5025e2c8c43d8745103a206c63480e5164e03643c488dd02d9058641c88410e89051e15b8ba0821b245c3af40f580a6010c0268b2300f62c843d2887b0e8a206440d861301ea0134591807b16421e94029887b0e8a20740218c69164e271a07ac9b1122e18844ab839d118a2bdc2b1406b99ca0432029c04d164601ec59082ad1142014c03585d50146113c07a8da9008a2a540c6809103b60f14136804d164601ec59085d5031a076c49388a1055a36a40288043179a047c02189b1009a2c8c0a388f9118a1ddc253825d05f21024213839c828f127c591406b809a2c8c03d8b21179a0134021806a826339641844079868e082a029c04d164601ec59088a100a601e41c68b2680a71754051844f07520edc029410d8dde0caa05cc6ef04f101e60268b2300f2024c28d40b78bea156c22b406d9a8601b45904079825e01e402c8b2680f32ca42ab847f1652174c0268b2300f62c8445082ad0086137c22780a301ea36a41828811078a01142738da1122e2b845d2406b96462edc50988fb1b9d010e592804d164601ec0218b2b1642284440e864700d60164593406b96462cac40e8acb02ee1be454d404985fa081a021c6ef0086013459180491c8a01ec6a18b211b7234cc38687a510f60b3466a86af1a161c0c1d48b95164a3b4c74a816b0b1e15ec2f785f517462a5c0b08cc319ba113c051810d00f2050413a80db170a0e3c05b8043075239140268b23009236e403d8d431a660b34590870d19aa1abc6858703164a21ec0b58a9702c23a543778cc300f204340a0827519ba036c7698b85071e17bc2fa818f0b1e0ecc1da87a5017201ac0ab40b7964e3c9402f806b078a13f40668af102622c9c2a080a3089e155c585819310260a8c05b8aaf00e213b4305843d0706370a098cf3918e21904162831b09b60b640988cbb087a0e0c619406b8a820c8405a8043164a0134591807b164221ec0b58a970146113c5d185f50bde2e5415680f5152a06346d483c50122011403983d904ba14cc45c806b04962d8205cc6271e4607340268b2300f62c84280887b17461e942ab81a5017213f457b814706b2064c52c80b6839b15dc11f418f889e0ecc59487dd0cee0c5c0c983c515722e220b5c04d164621ec03d8b21164a2a5c0268b2310f60924126804d164621ec124833b064205ac2a08473122a2cec2cf84b90b4a14d4502836d054636a20b5c04304ae189c0268b2300f62c8443d83b507660ea41248e951b72350c69982cd0e1a33543578d0b1c8a330c08682fd1da6012438186ef1e4605ac79c818f1e723c8c3138b211d2a36e46a18d33059a1c3466a86af1a16330c08682fd1da61bac2588871110a0b1418d84db05b231c45c281cd12a9063e75482a110e22214162831b09b60b646388b851cb2063a12bc33b089e0ecc1908b290fba19dc4bd81930a8a0f1455c8317171109361158b2682d72b843c4804d164621ec03d8b210f4a0c8423f81a512f603ac05c88db14c226f43a28a1f145205aa124c04d164601ec5908262840f26644c18cdd170a3ac4103423f858a3ce411f42079492081a105c8851ac6082a110c149031d081e1c78d1d06a2081a105cc71040f0b1411041fb970a078668e81e0836f0afc0db41e185b2264415f8f51036f09fc18d404380862c9202fc02b18d9014e22780a3055a063454a8da900be0244568404380a60134591807b164221ec1318b2b08e6010a029c04d164601ec02981fb1641014e10381b703c2014c6188f391da60134591807b1986103459386271e463aa43778e95009239146dc8a35021a342c17e81410e060ae44388885058a082c5c2823f98e2088616c84db0635082e72c818e840f0134591807b164221ec13141b7809a2c8c03d8b2110f6098c59581b708e6010a0fec7030d5e342a0dbc053009a2c8c5938ed300f62c843d280930c4e2b8479186eb0dde078474a80491c8a350c6dc81b7198616c4206824900f2342c38184b110e2028c2278ed30dd61bbc74a8e4502c233744aa8b850aee0b1418d84db05b231c479c84e70cfd05866618db9021a0582029cb291862016402940799b72103451a8d0b1a7e396461e405380a63b4c791804d164601ec6a18d33059a2c843868cd50dd228d40fd8cc31a8e0d147228db9021a050402487030dde1bac0f08e9505fa09dc43887a5164e3cec0b08cdd12aa2e14638888b058a0c6c26d82d9132a01e20b0ce591331014e48b8b29009a2c8c40e88bf0bba01ec59080a3060a058402989af01d20f64591881d0f4a21ec5df8a8d064e374a0fdcb2310f61e9445086f309f9063e754818e81730ab405180f5017107860268b2300f62c8443d82630a35073666e8e59133103d60268b2300f6)) (q (ReplayFast.packedGroup 6 0x2c740a88037113207143ca8c61060e07ca000c02f0132009456680331652277c3d8823f0722034c0bf8f23005e02640128acd0f622c940198b29161e302400088f9120a26940d84001837a2c84592802f0132011c012803316522bb460480010bb20772000c0331652026401286271e723b4c01786eb164a014c0008cc3037a03646bd85b1018634cc08c8a350a5e0d3c72287031d2a1bbc3d883911cb230f469f84b110e222146a18d47047e32ac0da8dbb07f2266466e80db045229240fd417f844a068c57d8655033a06443e086950eda1dac5928b0f181218d40bf81b3139a093c4598204820b001c0628407020908a66a18b211652277c57688091a2a15a4359879514ae1ad20eecb29004a277c58e8825009d026600082a901a600cc59489fd195e06fc19081dd181221742ea80990abe07020eec9fd000a2c9a0d0c541049501a669981191af6350c6a382f319f6363c036402f8002034c11440018002001c3084015875a2c5a000c0d30002122c2468645018a290415488748003030400a8001080d005606280d3148208c2000c3b3002200540ee80d3051a03044788b21034200cc59485d5131a146459389fd002a005c0088001164a2c84004802f17ea01a428241dd81a6353a062c0c503b9044e591888116d100ce0198b2316a600cc591807b1642174c1908112824f1144190816703ad044e59187a511021d2c5b484511b260e82029c0530079027e5318d0f17de0e5201acd5b04a500ce019803480d31fcc1424033824e01a43538305090e155c019832d164a11fc3d880d30ce2172443983c516da027a034c30501a611fc019832d12f6155c3ac85c9078a044c2a2806904de214c14d426f8556034c019832d08fe25ec19c854500d20c142e8855710a60df45f78401045d092e2d5804d049629d46c58d20824f00cc0698b27065a16ac2ab87590b92049a118c2a910e900ce144828701820c842ab8b2502ce08c413788b700650a2614380070aae0c8459289b500aa113c0668167046200ce01989f8850f2c943d887bf13690a163d882b11aa62c9c1788acd15d6294c4608283917606aa0dbce451d2a39644cc827519ba21c406d8885170a31c416c81b71ea20f4c4c8427f92e21a6213ecb2b08aa2e9a13cc4c9165509de029835a810b08ec2778085085a2e92137c6e513f909ae404836a826704ec099406196521f7433b82570ba20c1403042639046132a12bc5570701080e1018b2a84ab006400f824d8042016a125c28d097212ec1728d37048d02ce2ae80b284930c84513423f959a1d3a0dac1b50e1a2c8210ac5a70b4607fa105c643077500265458008840f2cd4581839708d1080e4978410836b06f438688151ab2355c40682030072001c0128b150bf62c944da891706c218d402a82af08a20cb4269856f04e206d2101c07b13f907fe223844c83b71c3459041d1808218f44b883f1068636b40e189f513e6251a0e6cd7b04ce0b2a0dac3890f15068e59383a5038629320d0c2ad1142116a0cac8c10327267c12f878f1159063e2e0819482ef34d43f5417385e603e20b7cb27014e05ec26041678ba62faa0a8c2251095011e0af8046812318fc0d0889c8027071400780130bf6372a046c091011a2d5a0a7ce450dde0b1c42b412582322c846a1870d02e503e62fe8d7481b335ec2d880c30fb628d46a18b211a661c346a38330815b02b43ed40c79a8e02b65478cc2814f029c0564025807a0092049c089052e16ec10a404f800e00e401e802511821e5446c88f511020492023c007122e26d401e8025008305940b38738807b2c940238b230082033406385fb095a00f40278039193e01dc0e381c500f2290449e800108c234aa020cb250d4222440638047164617ec00389b5122e064402080471646031c2fd807700f2353a020c03d00822c9c5708919067d01e659185fb04a9013e0238b23164206f406385fb009e0d84592404f964a031c0238b2316420104593855d0bf606f457086a111220c8400389b5122e0644147827112320efc157804f00ee0ca2023cb25008e01e434d8271018e0c840038975136a245c24a8b6f1a5218f432e85c105e2242c593847315c9011e063804701a6146a023c0790dca21f43408047000e00e406385af012634ea023c0c70b5e2c9c62e817b008d01e6372887d018e001c01c80790bf603e435089b5122e1d8c101807b0206064459089cd13921e9406c8ca509fa0ec436a81d1133e097c41a8ad910621e3c1c540f9818e01e4069851a80f332ac69983330dca21f40638321000e00e40bb8e950d4226d448b84950ec6305c03d81910cba39145908d43007a162c0a8870d0f4a1b043578db904c61ff40b784fd105607fc6c783451cb2119c5938f25055a357c4cc8309122a03e405b82750a9e053c03c4177818e353c0638007007211cc59380930a3505b623c860882d701ec0208b2282a31e9444880070072151c2a08a6105ea3284593864f04be140457083c90e9d053e5938473000e32ac661835519ae2d3c6918cdb029e054412e897110c233845fb4079818e0c844bd8f391c8a001c3758e9505ae036c03c8d1510110496003803901da1e543f788d90c5503b60038c150071031e59280ed16562074092816b164200e40038aed05222c9c6da80c682d703645924125807203b40038b2b15da) (ReplayFast.packedGroup 6 0x2da069c0d31bb5000600082168243010c0908b2a809b01345468b2a849701345df8b2a8487013454d8b2a807b09dc01e41739af605ca120c1f108cd01ce0398038847f08fc18d404d809a00f2021c043007908fe278800109b5022e0458b2a80ff01fc5954049800201220a2c001028900260048b2a8463000416241cf8002073a115c0010a3508a64f58b2a844f000411542118d9e2caa072c00101c908165668b2a80af000402b420190aa2caa0fdc0010ae507ce000822a83db00045ea40af800202ba0f0c00117c5077e0008c1c83bb000447e41cd800233020dcc0010a4906de000893a836700045d941a393562caa0cec0011769064e0008b968323000459d418d950e2caa0c5caeb165505fe58d8b2a82e313d4595416b800223f20b2c0010631051e00083c6827f00042cd413b93da2caa095cae9165504964128b2a822b00043f2411392462caa084c9df165504164f48b2a81a727bc59540cf90462caa063c001086d02fe051862f085e22045a240bd8146063204dcb2b104a24ac5c54099870e18c415b82a31409025659087db198609cc24940919646090c063408f8dde3a5469f85ab1cb235ec7228db9005e266413a8cdd01b60d1c44282c1063613c416c8c7104d6099c68a408b80fe1c12033c557060a13cc033404f9b1601ec19081d300c62c84138804f1102026c30f8b45052e0a5427e85db0bba172c0f68a05142a23a203fc005164a2c9c00089df16a60c840398923022e1a940a98c3f10c6216442e8ae900f6223403f82450482000c21a84510552028c0e08d910f9e033a03fcb2115d22c9c4ef800102a62b3403988ed09a20144272879b119206e43348171116e3642039c007074e0092027c019049900ce3778e591c8a17f4614899919ba35ec13383d31a2a1bac69c402d805a19c2015c2f1097630da001c2411b3900065928001164600cc594802b0006001c576804f008e302403d882303ba2c82027c0011b722c940298d7b000632ac36480c300662ca4591802b00e601fc51a8d0b03e2350c003892f15da1bbc2fe8ed313be189c79c8d33163a1e9438685d90c06147c084802f0d82013c47282671b1e330c55384c70e4e07340b28e451a2a04ac72c86b50c0a077c195835305920b445c28a49071e0d440f0838d1e4501fe5928b29000e2bb459189df0f4a2204395851f0fc21f5c3ef878703161b7a039c001164601ec590400380062c84000807b1645000e0008b230f4a2c940008b2316a6000c4978073139e124c31a871280e72c94029800116462d4c069807300fe16bc2ea80a3089e23341db80bf15e203d2039c0331652000c576802b13be034c19082a5089e051c039801900360074022813b15e20e1c01f8377017a201c04786430a9e065c2ea83ed07f604542e28b5c80e7028c0158b2500062b3449780730766175417f86a708260bc44bb894f128a1c3a039c03316522c94001832115da034c0a38053054a00040198b2916462d4c01589df0baa1f8c018862f0c6203d40c68aaf054615fc2d18197140a023c025813f048e01cc5e940318d060b0c028855f0a9e067c11b823d17de107c103400380022c8c5a98b250062014c06985d50116028c19d844f0122000c04c803100022c9404580a300a6113c0698091000636e46bd8cc30b62030c6e287db146a342c0f885fd1b1e254c61487271e4604140228da9055a0252082c581089e028c2ea8001164a00cc59480531da600ac79c8c9d055a01e204cc09900620004592808b0146014c22780d30122000c6dc8d7b198616c40618dc50fb628d468581f10bfa363c4a98c290e4e3c8c0228da9055a025204cc09901eb044c5484099854a113c05185d501ba0be4528813d083e109432f409580662ca40008b2500a63b4c0158f3900f1000e0158acd0f6217545928001164600cc59489df16a618fc4d888d114fe32e407e8c630c6e24fc12f877b09ee20fc00182ad0b023272048c44f0fc6028c2ea85af07520edc4668793017e2bc4548408b8002180a03cc6ef0c4e2c8c03d8e951cb239146dc8d7b1a861bb46258d0b187a34fc6c78d330e1a02b401780c712a606da018cb2500a60004591802b16a6034c23985ab0f4a362c6a78a1106422b3401880f504c6124c14c80910a8202d44e08019070e074c29a89b705e212ec0458a98806300ac0698b2508e6353c56685ab1422000459180331652277c5a9803117021c4431f8ba501fa08043bd84f7110621dc41f82270ace0fda018c0530b56362c0008b2300562d4c2a08321054a02d4018801909de270433c82950976044c2e3853480630c842a080b503a60eb412e89b710aa14d4037845105e212ec0188acd0116039c108407181be084201bc09709de2d8c44c80e7063e1ef2017c3931a862c846dc8b23024a0fe466188a1018d00ae0158b2701a60c84005402b837e17545938473004a00045918b5301a62c94029802b0b56359c508826d00e601c44538a9518ca23dc12c8aa7104a2c6c03182d5136e2f2a000c0d3020a00bc3d88b2500662ca40698aed013200940238391047e0c844ef8acd000200bc04c802506421ec411f8391164a011c15480d300662ca406686e5193e25fc27481bf1642267c42587010e7223040e887850326161c3fd807880030004239816b0a822c8404a8ab3133e320457d8655033a)))) (q (q (q (ReplayFast.packedGroup 6 0x28c20387eb00f603d45578db9012a168c35780991a162c5c1be8141009635fc0c082471a2e012200ac321047608e41d680150abe007400a855f064202ea00ec62f05f22d3200ac239002e08ec1d68237047a0c8400382a5003a014400a854f0ab62c0c0ff8bef0d060af40aa846b0c5e0f7c01d863b0a2a145c0ee401d814608e400b823b075a0c84014805f164a249c11c8017047608dc11e822b000e0a94006801d007601842a7855b160607fc5f7815b049218ec51d842305e2145428b83bb12d1018619080ba80bf18bc17c805f169900a611b80071cb2053c1908e450baa0034072802900ca189c594806109f60852032c0b3000e019445087b9007d019659280531af61bb46258e5906421bbc00382a504563a542ea8ea91da601940d7800680cb30c405b80bb1b723ce42a78d0b00ca076a02fc2f9047208ec1d68237047a001c152854f0ab607fc5f7813d01de08d201fc7f700dd00a62ea840b01ca0c8400382370c5e2ad406b853d0429005e592800d002e00fc0148b2900a608ac4688e951b1e35ec2fe853b0baa3c8c0038ea91da639640388017007e00a402f8b25124e1c444e589d1114208ac4d8877711f226941d983b5001a005c01f80291652001c03d873d14fe1fac3d28a9711ee0f7443b888303621fd4316407182d616b423c848b00f6350c3768c4b1a661c343d28a7f132e15c41668cd512a635d41a7846700e2003453f88d1164a001c75e8ebf0c462af44c7864d04720aec57a816280e31bdc438812d170a260c1848c291b7205da02fc3b3076a3964592805304563a542fe8d8f1e46001c6bd8ed3198637143f585b100be36e40618a35041a09046858309050e21c40968b8501b60f040368c5a80532c9411589b10baa003423f816500ae1bf4182855707760ed44d283210eee113c1b9852d10e629fc47c80290362091c47b8c78807f00fc661856c807f01ec59285fb1b72014c6bd81950186312c6858d8f0bfa14ec1a7822b007e017c10687271d2a005c7918ed300da316c098828710e204b45c283c101b50196051809e80bf01ec3ed403f8f4a2c942f785fb00a608ac4d8800d11a21754003844f1862249c2bd832100be095c07a402b864215042398b2500a616ac0068d8b0cda09540e983ad136e10f434285350c6a2d2c01589d113960a4c0f34017889e005c592847300a616ac0038d8b044e078405b85ef00ca2c9402982270bde11cc33680b7080e16ac0f081b9000e362c22780170fc6003446889b1007e2c94372403f80ba0c8402f803f04ba091c02288a7196609ec10d83770a4e1dca032c541064202d4032825d138213bc2108429052a0f7c62b40658642150459280530b56362c006801915e200ec1c3863b0d0a01c202fcb25016e028c2ea8053089e001c17c8277081203842138425152625342a78284802f2c9402980070b561e9414c81f3002e187c03280b1124e160c02f8321164a014c0f985ef0bea001c2d5829b152200d42a780ba816311cc2d581e080bf2c942d586f3114207b454b8007002e09640f988830f4a0034468871115ea27444e5873d15ae01640e78ca8802f2c9437988a103e607b454b888310ee001c3d287e3001a05f40bd8179096e12ec00b89270752017402f88d1136229fc388814d13a2272c39e8059039e0f743fa87ef07d2134202fc3e7075a14d200bc4730b560782006cb2701c617d42a08b2500a600941528473002e00342d587e300be113c2f68dab02f22aec23e815f0982187c35182f105d603fc1ec825d00de03c40588b03166a074c51d8423136219b44a640e3844e2c9a00bc3a9164e16ac23981e0801b2c94012828d16460c8400680e301ce03340298b2708e616ac0af85411132005c0748017164e11cc2d5858303c103a6072892700ba0eb40e9836305d6097403d89b116421ddc3d2806f120e241425a4017964e11cc0ce400d964e11cc00685ab002e00440ef400d804a0a3444c81c9004a2c940298b270b562d44074800d00be113c12381790356187a0e4cb25164601ec54b8b2083572bc431740e9964e00942a0847305d6130c28380e90a160a5414b81f30bea081a0cac2630b6105a60b48785032904064d88311122e2c9c4688a7f094a2e9413f81ab0e8625bc0808785110621dc60281c907e1019e75e8ebf13262af44c7801b05ce15dc11882d918e23ce423685dd00cd02b659087a50b0a088c056429b8a8202d2031c063114d05867928b270aea19040b08230825317ec3ad8b22810304a404041db8dee01220b1c163029a040444c8a16805f076c01742919d5232544c1428f85fa12c20c0c32b04e90526754814903010a2604482ef0d561f42143c2a1182212c2038c0e700e1042e044844102150a163518dd484ef112420f813c84e73c8c5c2826f868e04b2131c603198504b679c8b29164e3c8c313812c84a734cc3d28090841b363c106424d88a2273c57842458146026211fcc2919f636e40da8ce6846b10f46934031814600c20c7cc05111a0e8c27e40d59a660b3412d8b210e1a350c36082f301a900561908014827f063c09f412d910a04b41184003846a0914001403d807a014c3234231847e08c41604217964a26ec2ff419b8086066a019c043006505be02183ca81db03b4012410d821a2c920afc16f004901060af804080bf017c01240b7856e) (ReplayFast.packedGroup 6 0x26b400986b10e6602dc3d2829907ba1fd43f8899f03ce00ac202401380020c8400888a10f4a199c00e8b25002a245c37989cf0c6a26cc4d68311001a1fbc3fa87f1099e22ec0f385670026127200ec3dd00a2083a008c001164a004454b86f310ee014c3d28299001e1bbc722805f1b7235ec3768d33146a342c0a082c70e060a9472c8999016e08ac195802b1d2a01ba009c015164a0c4448b86f3139e18d445d8ae7053a113c19087a511420a94009896d035a0c1c3a680b70baa028c02880310132201a009c917133e22ec46b8d30802334cc2fd800f1c8a0b1c02f800d064204dc02a8caf1d2a07140d0801105fa1c0c0374011964a014c6bd86ed146a363c00e40019a66000400a8db90022004c00080411d2a017c0078e45164a014c6bd8d430dda330c3ed8a351b7206d46a3817305fa0b1c3818dbb0bf6089c037404180aa36e2000cb25002a1f8c0008041122e26d40364041801e391402f8b2500a635ec3768cc3146a342c0a086ef1cb2266419582c70e0609d438687e300022c8c79c8b2500a6003c722805f1af6350c37687db146a342c0a086ef1cb226641958d331a8e0bcc769804100ae3a54032406d964a2c8c37288810f4a174c31a8b69024d01960328b85071e00cc0254057801e15042398321164a014c152844114e226844ec80fb01ee015c2fa825080832c940298d7b0dda28d46858d33008208ac74a4001964a014c6bd86ed146a342c2fd81370c8600040608012800300042fd800f1c8a017c0a086ef1cb2266419582c70e063b4c74a818119ba036c5c2838f03e604b202fc05f19862c940298d7b1b1e17f46998119041a254c6dd8cfb00f601b203bcb25136a1e9400a800d08fe174c075813e80af2c940298089181e06da009c5fb026e1f8c32181910b460c8400a81fb00ae041c2ab814707c62904009829f0895017e00a861080ab01dc02f40479cb20122008cdbb01e636e2007c0551646011c04f81c71646004400785fb0bc5027e02380551646071c2fd8015001a2c9401c81d904c2027c12785130449027e0068a7f0efe030a023cb2500aa2c8c00a800d013e00e40ec80b1016a02940df8321018a027c02a8b23014a0c840e281bf016a02c42fd8039001a29fc59287910efe2ccc0a680d5008e06dc2458b23038a17ec5b682a90501035602a8b230bf60054006825f1182235c17083990352293a062cd2b018a11fc32182651262193403b8b25002a003401c81d91a56011c086896501d9031602a8b23038a06fc2fd81b7164a005400684a500aa2c8c2fd89170072076469589bb14fe085c08187cb0a261a544e689c9111e07442b381bb166d029602a8b230bf6196c0068a7f014a1dfc24b8224814b02c402a8b23013e17ec00a800d164a00e40ec865b137629fc69580a508fe190c13287a31262184c0a888eb044a152c31c81a71ba1029604f801500aa2c8c2fd8b25122e003401c81d91a56000405240c38cb6125c11240b581620154591809f0bf600540068b250072076432d8a7f148e06fc3d182650c86070c27140b180aa027c59185fb08f2000402a8b25001a00e400a8b230bf611e448b81d913c634ac052c00d164a0eec5d288e312ae1a543af409f80aa2c8c2fd805503c501c6190816703ad0156115805480df0a1c0204055964a00540068a7f0f4a12944d8891700de015459286e480ab015431a8907180628e4440406f801a2c94441814280cb34cc6a3870d164a014c6bd80db04ce0f02020ced31e4621c409680411709018618589b103a5017e3f580110289012e68e888b022208c2020c04100de017c5948b2500a635ec722804b1b72018424580d500ca32aa025cb25002a391402f80531af61d6c66181190419010603880db0dde33740208db916522c944da86e50dde337400a83111a86245c00680531af608ac04f80a5054a1f8c00a83211746190c0258c6d0a461754227868307ea2c5c0e68244814b39644cc83c11c8a1d5425280a5025218d466189c91a8e200413340a5964a08ac00a8917001a0eec052409f964a014c6a18d7b19561b041e0870d04cd010659283211652005448b800d0722396437f89990456175415481971c8a01040e08b1d00c223042af816c80e30b346a18071036a335459285fb1652005448b800d00a635ec4da8d8f0bfa08ac2ea80a30552254c11f8041045e1b0458e81691956320c3f18137041501c600a8b2500a635ec6dc820d0fb61844661406f8dde34fc72c8c3c80cb1f8c3f54061964a17ec00a800d000213e41dd810080bf396418440499c8a0ad2014c2130541007659280530bfa35ec6ba895304b634cc1664015802a2c8c2fd8007003a123424585e3018a290200ec015164617ec00e81c5038e045200ec015164617ec0038c1e802f30f46bd83f90426088200acb250dca01ec00a87a5164a001c0298d7b0fc6101c3f58db9012a083200ac7a5000e175400a80bd003a005c059803f190e2aba00bc01d164a014c2ea8015017a3aa400b86ef04563a547228e591332001c0a783210bfa363c0068d7b1da61f8c0518407089e04bc3f5807b155e067c3138095032e01444a986af0f420bdc6ba81851e7205044e9818100910076097855f064202ec00686270abe005475480170dde2c94029822b1d2a391472c8999000e053c19082a50baa3b4c22782c30fc6)) (q (ReplayFast.packedGroup 6 0xc841d681d706c63ce401d829119760d1c442823105b231c47698b84808b001c4fe8015015e0014051844f018e30fc0108045000e031c00a85410642074c1d68ba506c600ec12e822d084e0c72010c0070032008404184ef0842021413488b90fa210a452882b711a9010e00380251a862c8469982cd0e1a335437489fd0f4a0c843778e59164e3c8c0098043075a005405780a500aa03846bd8ea90bc2363c6258db904a600bc0a582411a16099c6af806b0572011474a81ef07820d1c758812d1ac6066c2b88abc808b028c22787a517220be402686e5110213f2021c0250642001c6a18d33059a2c843868cd5083a1ba44fe8b270086312c2fe800b1af6363c4a98d75069e119c04b823b0272264c13880131e461e9472c8015014a015400780e11d5217842158db904a600bc20d8085045e2abc4cf82671abe02e474a8e45008e34540cb80a107820884135820f04dd010e00980c48003001c0128b2113fa010c59382ef01c21e94175807305e20b9400f83d900c2001c13680011cb2009459089fd00862c9c17780e11b72350c00a80af1af61bb43d28a351a1634cc0178d5f0e1a094c12082eb00e60bc4172801f07b23c9405180450b8212bc04d8f4d00c6184c37280ca80c7074c04780871e710116003817913fa1e94453818300c618bc37280450f7a13543884061848e2ae404e8881092604d415681568003001c0218b2705d60094590807305e20bbc17289fd0f4a007c1ec80150106074c12e8061008a1b9422780670002022a033c57d0e2201dc2a180a309a9007e0038d43164227f400a80af1af61bb40708db9012a090474a8e59164e362c6258d0b041a0c241438d5f0b82007c00d8cbb02f608e462f8f251a66094c13383c101b60d1c038800713fa038400a8b27015e362c506800d0472006c44c8067030e2abc2f08be900622bdc3de82ad1ae501c610c807d15ea091c04781871e7217745574067800e27f400a8b27015e362c2e0823905163c941238d35013a019c44c80e10136005406b86fb07fa2d12033cea91d623b4c5c2816100ce2922021c0a5000e028c2278025164227f4021807105d20f6420d825d0f4a07a437280451102124c28e84fc80e3001c02180a3089e004c1788025164227f46a18015015e034c02a800f187e35ec6c780dd0dda312c699870d0f4a038401780ad012236e4120895301f2099c026802b097612e4001861f03562204521404d800e0ab436888a1008a36a2021c00700260bc40128b2113fa006c00f8023047201fc011807305de001c0128b2113fa0b8c11c80a3089e0bc41908039030e05d43d280b704662abc30f8b5701260ab40218007047227f415682a9023622042db824704da061c0ba804d0f4a2abc30f84fd0bc2170403880b08087172c1de83cd05322dfc02181f7081d010e00382390146113c58b8385067a010c04987a5017a0adc1518199140a16d42e580a7091102f6003801b15e635cc14c808c80ff005405780d300aa003c61f80bd152212e43d2802b80560054590806f08561394141899e80e7001c0ea8c6c8073001c123811d1345009603d89fd000f00e401280a5000d002619582748007000416587a500e60a6403f8a971106044c37983210f4a1b1c09280cf001201ec125870d1b7201cc769817f1cb2391414d8d1500d633942a0828903ea09d474a80db04d600cc1c78161024604243198f3902a628fc51b800309fd026e000809a81c3000403f40d98002080a06bc00104f90356000818881a700040a940cb800208a2064c0010421031e0008204818b000419a40c38002034a060c001040102de00081208157000405540b58002045a058c0010e910136000804c815f000466540a580022c5204fc001034501de00080fd165501c6000818c80df00040c5406d800205fa032c00102e1017e000824280bb0004540405780021a9202ac0010c65014e0008cb48083000413c4031800204ea016c0010c0d00ae000812a803b000409240158002044a009c001021100460008104801f00045c9400d8002033a005c35b0003002c000807b1641002e59185fb1646000459081bd0aba072c06480cb0c86138a000c001002a311403d840307f62c8c0e580cb019206ca000c01d0002004c6618b2500a635ec219800f1c8a1bb451a884706421bbc02f8015001a3b4c01587030baa08ac05189171d2a004437589b505fa2c8c1478e590dca266466e80db170a0e3c09684730016204c31a855f17ca18543e7402b964a014c06c401d80022c9419080150bd617ec59186150dca174c134812707710006000855708fe0c84592844f0ba20c1405b80a3005a214c1ae801d0bf62c8c3728071069a0174057401d964a005448b822b08fe045403b81c51645000600e800f1c8a00540008b2500a635ec6a184330dda32ac3628a35108e36e40fe8d0b1e72004c661805f1da634cc38686c105e608ac74a86eb05fa0a3c032401d8026330c59280531af610cc0078e450dda28d442386ef0bf607140e380d90e0600442d783af0d5a064a008c0151d2a1bac72c80108027184400a401180be003c722828f1da6017c0078e451332337417e80db170a0e3c0f6812c800327f4000856d00220c842f58557002611fc0638379060a00b2009c001001a00440d28015164a0c4448b86f31142273c00782a50c6a) (ReplayFast.packedGroup 5 0x12040058d7b0dda312c2fe8d8f1a660b3412d89531aea0d3c722870316421e943868f231cb2011c14380170aae0c1419080a30786020200bcb2901b203847548db904a600bc00b834700331bbc594812d01c236e40cd4005800e002c03d80050036008c59087a5053202346b9807b16421e94154888109250016003844100f62c843d28299064200141af83d9000e042c0138602800b001c03d800b16421e9414c803b000e1104044865700322ca46c9825d0c5e016c277809701260f0c21883cd05460adc0684003965217745f5400180b2007c6bd807b1a861bb469982cd16421c3466a8a3501c236e468587a5005e009416581f10e4e3964672806b04ea363c1298a69000a3c943728003003a00340008e950782036c1a38ed300da2e14019816080030004001804104c2001401c400380f62c8407087a50a3d0006003807b1642028c07087a50642000c2f0800102b20574372806c80030a6c00083870c5e02a2001c15902ba1b940368007003e01ec59087a501c200540188be91b16000c22786e506420a6c000804f07b200dc1d64003803e35ec03d8d430dda34cc1668b210e1a33540708db903e228d468587a5005e1c9c6c7825314d200940014001800e15040008534800b001c01080590dca005400240218a82007c02c80570bc2005400783210536028c000853500420e1c54885b90b660262012c70d1af636e41298266803f00f402c4019800e11040124005816a26c403b4001800e3964000834b029e39147698337002a02bc6bd807b1a861bb459087a506421bbc1778e95000a052c016800700f62c843d28015089e028c000830b05ca01cc05782eb05de0bc40528019003e0974014824d02661bcc31a402d9b72025479c8ea9041a28d46c789991a16337402482211d620a1c5c2838f0096094c0b7402980b2001c06687a500be0b9455c817900020d2c07389e5000e0bac12e802911420004059803f01821cf41ee4029800e0bac12e80a30002111419780c1017611442ad854f026600d407380df0de9009600380251642010c4fe87a5000a147c00389fd0052030c0008043002a02bc2278321003a011414d86830c26014408f80d5005a07aa022c0070a820c846298019800e113c00c808309de10843e8842907de0fb414a829704d20adc62b4029800e39640128b2113fa010c0028db9002a02bc6bd80010e1a34cc1668d4319aa094c17981e50dd228d46858d5f04ce01ac6c7824100e61bbc75480451e4a0ae401c8e9503de01344c980071e4a39644fe80051b7207946af8029068e0f047588d6302c23b4c524403983f200e40bc847708310136003844f0a82))) (q (q (ReplayFast.packedGroup 4 0x1c9c72c89990dde00240008f230656007c0a483471d52351c3d2801700310086005807b16421c3400285fd198601a40098e451cb226646bd86ed1896363c69982cd04b6254c6ba81410dde0cac00f814909020d3c3938009000201d47698272803f01ec5908001164e1b943d280a5002e2ca200dc0130dde1bec00585fd00f635ec3768c4b1b1e34cc166825b12a635d4590870d000a330c0348e45028212041a787270f4a000472c89990656002400d8221002e3b4c139401b8df601ec59087a500022c9c00b80a51651005e22783211b26177412b80be8027004c00b811f00a20c8410740178026003400e8001164e014c02e804100ca005c0008b270082019400e805d001a014c009861300ea003c4d880b112be1de200bc00f0bba0c846c980b1174a2fac4ac810e802b2924025401380022c9c53f801d001a184c03d8b210f4a2ca4009801715ee01043298015013e26c4468805701a60384064821f122208240c7401780022c9c59488c7002e0192002c005003a0034379806c802f00045938057144201ba002c005064201ec59088a1002e08e411d83ad00022c9c007807b0902002c6bd86ed189617f46c78d33059a096c4a98d75069e39143818b210f4a3c8c0a58b291e7203640708ed300f1005e0008b27000a003c74a807b1a86) (ReplayFast.packedGroup 2 0x1a439380131c8a050400d805300ba010472c83210dde26641958009003e3aa40a4844f068e008474a800f1192266c058879b1d62128410e801910b63b4c0158003170a00541f08b288033008400585fd00f6350c6bd86ed1896363c69982cd04b6254c6ba8b210e1a00146618069002639140a08481069e)) (q (ReplayFast.packedGroup 1 0x2bdc05a8b2900f62c843d28016800700047918b2700f62c84005801d001a35ec6c784810dda17f46258d330e1a1e94166825b12a635d41a780051986) (ReplayFast.packedGroup 0 0x164a001c4fe8001164e000c06280110156))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000400002040000040200020000000000008000480a00000a4100080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000400002040000040200020000000000008000480a00000a4100080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000400002040000040200020000000000008000480a00000a4100080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 44, 50, 53, 55, 77, 79, 87, 90, 107, 157, 173, 182, 206, 213, 234, 250] 0x4000400002040000040200020000000000008000480a00000a4100080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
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
