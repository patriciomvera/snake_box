import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1d61bc35863) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xb9d6c236)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee35c5b877)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xb615429813) (leaf 0x12c828)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f63bc7586b)) (.fork (leaf 0xfa1d42a835) (leaf 0x14167b284))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xd95ab248)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0xde19c27847)) (.fork (leaf 0x17627c4d88b) (leaf 0x2bd))) (.fork (.fork (leaf 0x10115f) (leaf 0x10d613266)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1be33c4f85f)) (.fork (leaf 0xde19c2782f) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xc9d8c240)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x14620c11803)) (.fork (leaf 0x1aa2744a815) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1308b0)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1021fc3785f) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x128820)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1722dc5a8b3)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11862926c)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 2 6 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 0 (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 29 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fa3746a89d)) (.fork (leaf 0xe21b42682d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xc2d7e23c)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x7)) (.fork (leaf 0x1a228448889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xfb5ef25c)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xfa1ec3983b) (leaf 0x146685508))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xdfdb824c)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023f44087d)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x111e1c436)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd1d9c244)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x14227c1081f)) (.fork (leaf 0x1b22644a889) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x106e06262)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x19226444809) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xeadce252)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xb1d5c2b6)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x139842)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 5 3 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 27 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 9 5 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 24 6 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(prev h 0 4 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x11d88a)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f63cc758db)) (.fork (leaf 0x12223c46889) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x12d8aa)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ee1dc39867) (leaf 0x144681286))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xdcdb224a)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xf61cc2d853)) (leaf 0x17a2844e88d)) (.fork (.fork (leaf 0xce19431823) (leaf 0x10fe18268)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e63ac718c3)) (.fork (leaf 0xee1cc29833) (leaf 0x13866927e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xcdd94242)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xda1341680d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x103e00260)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1f63cc69873)) (.fork (leaf 0x18622c41803) (leaf 0x1478de))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xe75c738c)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f63ac6d8cb)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x11c63126e)) (leaf 0x1be35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,(up h 78 [80, 70, 94] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 23 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(inc h 30 7 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xe21bc35867) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x10ca17) (leaf 0xc658523e)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2102202402803004)) (.fork (leaf 0x1aa2644a893) (leaf 0x1508f0))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xfedf625e)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fe3bc758af)) (.fork (leaf 0xf61ac2d83b) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe25bd24e)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3545a895)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x114e22442)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1d239454869)) (.fork (leaf 0xfa1d439835) (leaf 0x13de74282))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd5da4246)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xea1cc1a833)) (.fork (leaf 0x1b627c4e89b) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x10a60d264)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x19a2744688b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xeedd63aa)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xb5d64234)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x13a8c4)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(prev h 28 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 10 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 25 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 1 5 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1d61bc3582b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0xbcd722e2)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x19e2bc4788b) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf4de2258)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f63ac658ab)) (.fork (leaf 0xf21dc39837) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xdbdb024a)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xf61ac2d84b)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x10e615266)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d6394718c3)) (.fork (leaf 0x1021c437831) (leaf 0x13766727e))) (.fork (.fork (leaf 0xca13424845) (leaf 0xcbd9031e)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x15222414809)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x102dfe260)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f63dc79873)) (.fork (leaf 0x20220438861) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xe65c5388)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1be35c678c7)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x11a62d26e)) (leaf 0x1be3646b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(prev h 3 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 19 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 26 7 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 23 5 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 30 3 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xda1942682d) (leaf 0x13e84c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xc4581300)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x6604c)) (.fork (leaf 0x13625c49883) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xfc5f13e0)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xf61cc3585b) (leaf 0x148689510))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe0dba24c)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1be33c4f88f)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x113e2043e)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf21d439865) (leaf 0x13be704de))) (.fork (.fork (leaf 0xd212422809) (leaf 0x123896)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x620bc1682b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x10960b264)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15626c45883) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xecdd2254)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x11a804)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x12263d272)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 5 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 28 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 25 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 32 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c23746689d)) (.fork (leaf 0xfa1b43582d) (leaf 0x12de54278))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xc0d7a2f2)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14224446889) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xf8dea25a)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1021e434839) (leaf 0x145683504))) (.fork (.fork (leaf 0xa213425845) (leaf 0x12689c)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xde1ac33863)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0xe619431843) (leaf 0x110e1a432)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1da39471865)) (.fork (leaf 0x1e61cc29833) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x122814)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xea1541a815)) (.fork (leaf 0x1722644b889) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x105603262)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x13224444809) (leaf 0x148860))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1298a2)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1da3ac728e3)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11e635270)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 4 6 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 24 3 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 31 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1be35c6789f)) (.fork (leaf 0xde1ac3382f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xc7d8830e)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1aa25449815) (leaf 0x1518f2))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xffdf825e)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x2023c4778b1)) (.fork (leaf 0x1021f43685d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xe35bf37c)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x17e2ec4f89b)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x116e2626c)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f63b47586b)) (.fork (leaf 0xea1cc2a835) (leaf 0x13f677282))) (.fork (.fork (leaf 0xb613425843) (leaf 0x124898)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x20230440841)) (.fork (leaf 0x1b62744d88b) (leaf 0x2b5))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x133836)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x15e2444788b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xf0dda256)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xb7d68236)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x125e44274)) (leaf 0x1be36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 22 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 29 3 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 2 2 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 33 5 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xde1ac2582b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xbbd702de)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x15e27c4788b) (leaf 0x14c868))) (.fork (.fork (leaf 0xe615429843) (leaf 0xf3de0258)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1ea1d432835) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x12581a)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0xba16c2684b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x63e))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x10de14266)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x108a0f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xca15422843) (leaf 0xcad8e240)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x12222408809)) (.fork (leaf 0x16e27c4c897) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1025fd260)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1021fc2f83f) (leaf 0x14685c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xe5dc4250)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ba354668c5)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x13783e)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 3 3 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(finish h)⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 23 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1fa3746689d)) (.fork (leaf 0xfa1b43284d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xc357f2fc)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x4e01c)) (.fork (leaf 0x340580a012223846010) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xfbdf025c)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe05b924c)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ba3344e88d)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x11361f26a)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1da394628a5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd2d9e33a)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xea1941a825)) (.fork (leaf 0x1b22844c889) (leaf 0x15687c))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1328b4)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x11e23445883) (leaf 0x1498e2))) (.fork (.fork (leaf 0xc214427849) (leaf 0x12a824)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xb2d5e2ba)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x12163b272)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 5 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 9 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(prev h 0 6 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 32 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fa3746d89d)) (.fork (leaf 0xda1ac3284d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xbfd782ee)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x16224447889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xba15422815) (leaf 0xf7de825a)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ee1dc33837) (leaf 0x144e82502))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0xdd5b324a)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xd219c32863)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0xd619431843) (leaf 0x110619430)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1e61dc39833) (leaf 0x140850))) (.fork (.fork (leaf 0x102145) (leaf 0xced96242)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xba1540e815)) (.fork (leaf 0x13225c4a889) (leaf 0x1548f8))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x131832)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1e638c69873)) (.fork (leaf 0x18624c41803) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe7dc838e)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea3cc6a8d3)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0xee19c23827) (leaf 0x1388c0)) (leaf 0x1ae34c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 4 4 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 15 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1be36c6789f)) (.fork (leaf 0xfe1bc35867) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xc758723e)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2402803004003004)) (.fork (leaf 0x1aa2744a893) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xff5f725e)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1de33c5786f)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xe2dbe37a)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee35c5b897)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x115623444)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1de3b47586b)) (.fork (leaf 0xea1cc32835) (leaf 0x13e675282))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd65a5348)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xf61cc1d833)) (.fork (leaf 0x1b62744d893) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x10ae0e264)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x19a2744680d) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x12b8a6)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xb6d66234)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x125643274)) (leaf 0x1be3746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(prev h 28 7 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 10 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 1 7 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 33 4 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1d61ac3182b) (leaf 0x13c848))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xbdd742e6)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fe3ec758db)) (.fork (leaf 0x15e27c4780f) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xf5de4258)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1f63ac5586b)) (.fork (leaf 0xfe1dc39837) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xdc5b124a)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xba16c2a853)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x134838)) (leaf 0x1e234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x121892)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xba1340e80d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1035ff260)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ee3cc59873)) (.fork (leaf 0x12622c41803) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe6dc638a)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1da3ac668cb)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xee1a433827) (leaf 0x11b62f26e)) (leaf 0x1ee3646b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(prev h 3 7 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 23 6 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 30 5 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c237c6b89f)) (.fork (leaf 0xfa1b42682d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x11f80e)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x6a054)) (.fork (leaf 0x1a626c49883) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12f82e)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e23bc758af)) (.fork (leaf 0xf61cc2d83b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12781e)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x17a2d44e895)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x114621440)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f23a4728a9)) (.fork (leaf 0xfa1d439865) (leaf 0x1418d2))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd4da2246)) (leaf 0x1722dc598a7))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1622bc1882f)) (.fork (leaf 0x13e2744d88b) (leaf 0x15787e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x109e0c264)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x13a2444688b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xeddd4254)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xb4d62234)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x12363f272)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 28 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 25 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 1 3 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 32 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ba3546689d)) (.fork (leaf 0xe21b43284d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x11e80c)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x5)) (.fork (leaf 0x1a224446889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12e8ac)) (leaf 0x1d63346584b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x145e84506))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xdf5b724c)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023c440871)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x11161b434)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1ca38c62865)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xd0d9a244)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x13e25c0f817)) (.fork (leaf 0x1422644a889) (leaf 0x1558fa))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x105e04406)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x19224444809) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe9dcc252)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xb0d5a2b2)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x11f637270)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 24 4 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 16 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(prev h 0 2 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 31 6 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xde1ac2782f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x120810)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x11620c05803)) (.fork (leaf 0x1aa2d44c895) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1005f93f0)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x2023c4688b1)) (.fork (leaf 0x1021fc3b85f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xe45c124e)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1de3ac578ab)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x11762744c)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1de3ac718cb)) (.fork (leaf 0xfa1d432855) (leaf 0x1428d4))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xd85a9248)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xda19426845)) (.fork (leaf 0x17627c4d893) (leaf 0x2b9))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x10ce12266)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15e27c4888f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xb615429843) (leaf 0xf1ddc256)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xb8d6a236)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x126e46274)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 22 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 29 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 2 4 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 33 7 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1d61ec3786b) (leaf 0x128649276))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xba56d236)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x15e2444780f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x12c8a8)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1de3ac5586b)) (.fork (leaf 0xea1942a835) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xd9dac248)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0xa213c2684b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x2bf))) (.fork (.fork (leaf 0x10c15f) (leaf 0x10d613424)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x202384688a1)) (.fork (leaf 0x1de1bc3384f) (leaf 0x13666527e))) (.fork (.fork (leaf 0xca13422843) (leaf 0xca58d240)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x18620c21803)) (.fork (leaf 0x1aa2d44a815) (leaf 0x152874))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x101dfc260)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1f63d479873)) (.fork (leaf 0x1021fc3783f) (leaf 0x14d693524))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1288a0)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x17e2ec5b8b3)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x118e2a26c)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 2 7 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 71 [72, 87, 7] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 23 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 29 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1da1c43682d) (leaf 0x13065927a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xc357f23c)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x87)) (.fork (leaf 0x1a22c448889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xfb5ef3dc)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1da3ac728cd)) (.fork (leaf 0xfa1ec3585b) (leaf 0x144858))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xdfdb836e)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023fc4087f)) (leaf 0x1ba2f44e88d)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1358ba)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ea3b472865)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xa212423809) (leaf 0xd259d338)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xda19416825)) (.fork (leaf 0x1722844c889) (leaf 0x185703604))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x107607262)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1922a444809) (leaf 0x149862))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xeb5cf252)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xb255d2b8)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1398c2)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 54 [56, 22, 118] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 5 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 78 [70, 94, 110] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 9 6 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 24 7 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(prev h 0 5 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ba36c6685d)) (.fork (leaf 0xe21b43582d) (leaf 0x12c651278))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xbf57723a)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f63cc758bb)) (.fork (leaf 0x14224447889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xf75e725a)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xfe1dc33837) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xdcdb2362)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x20238440861)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x110619268)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1e61dc39853) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xce595242)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x154878))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x103e003fe)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1f63cc59873)) (.fork (leaf 0x14624c41803) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe7dc8250)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1b235c6a8d3)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x138840)) (leaf 0x1ee35c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 4 3 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1be36c6b89f)) (.fork (leaf 0xe21bc3384f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xc6d8623e)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x610a212422843084)) (.fork (leaf 0x16a2744a893) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x102159) (leaf 0xfedf63ea)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1de3ac678af)) (.fork (leaf 0x1f61ec3585b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xe2dbe24e)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1be35c4f897)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x11562326a)) (leaf 0x1ea3746c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1de3b4758e3)) (.fork (leaf 0xea1cc32855) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd5da4346)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1762744d893) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x10a60d418)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x19a2744888d) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12b826)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xb6565234)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x124e42274)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 28 7 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 10 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 25 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 1 6 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 33 3 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x102139) (leaf 0xbd5732e4)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf55e3258)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1f63ac6586b)) (.fork (leaf 0xfe1dc39867) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xdbdb035e)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1a233c2884f)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x10e615428)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d6394718a3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xca15424845) (leaf 0x121812)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x19222424809)) (.fork (leaf 0x16e27c4b893) (leaf 0x153876))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x102dfe3fa)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ee3cc71873)) (.fork (leaf 0x20220430841) (leaf 0x15069928c))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xe6dc6250)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1a233c668cb)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xee1a433847) (leaf 0x11ae2e26e)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(prev h 3 6 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 26 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 23 5 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 30 4 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1da1b43284d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xc4d82302)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x6704e)) (.fork (leaf 0x16626c49883) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xfcdf225c)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e23bc758cf)) (.fork (leaf 0xf61cc3583b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe0dba372)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1de33c5788f)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xd219431845) (leaf 0x11462126a)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e23a4728a9)) (.fork (leaf 0xf21d439835) (leaf 0x141852))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd45a1246)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x7e0ec1782b)) (.fork (leaf 0x13e2744d893) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x10960b414)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xc214427811) (leaf 0xed5d3254)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xb4561234)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x122e3e272)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 5 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 28 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 10 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 25 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 1 2 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 32 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xda1ac2682d) (leaf 0x13d84a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xc157b2f4)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x2023fc60881)) (.fork (leaf 0x16224446889) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xf95eb25a)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1021e42c839) (leaf 0x145e84286))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xdedb624c)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xee1cc33863)) (leaf 0x17a2744a88d)) (.fork (.fork (leaf 0xe619431823) (leaf 0x11161b268)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ea39471865)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x122894)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1b22644b889) (leaf 0x15587a))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x105e04262)) (leaf 0x1de33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15224444809) (leaf 0x1488e0))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe95cb252)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f63cc758e3)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11ee36270)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 4 7 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 78 [74, 70, 94] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 24 4 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 16 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 31 5 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1be35c6785f)) (.fork (leaf 0x1de1bc35867) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x9611421803) (leaf 0xc8589310)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1aa2744c895) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xffdf83ee)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x2023c4768b1)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14c691520))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xe3dc037e)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x17e2dc578a7)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11762726c)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da3ac5586b)) (.fork (leaf 0xf21d432835) (leaf 0x142854))) (.fork (.fork (leaf 0xd613425843) (leaf 0xd7da8248)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xba15426845)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x2b7))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x10c611266)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x19e2444788b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xf15db256)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xb8569236)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x126645274)) (leaf 0x1f637c6d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 22 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 29 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 2 3 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 33 6 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1d61bc3584b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xbc5712e0)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa3ec758db)) (.fork (leaf 0x19e27c4788b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xe615429813) (leaf 0xf45e1258)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1f63ac7186b)) (.fork (leaf 0xf21dc39867) (leaf 0x14267d284))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xdb5af24a)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0xbe16c2784b)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x10de14426)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1021c43786d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xcb58f240)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1322240c809)) (.fork (leaf 0x1ae27c4c897) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1025fd3f8)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1468dc))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xe65c5250)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ea3946a8c5)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x1378be)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(prev h 3 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 23 4 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfa1b43282d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xc3d802fe)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x4f01e)) (.fork (leaf 0x13625449883) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xfbdf03de)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1da3ac6686d)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x148689288))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe05b9370)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x17e2bc4f88f)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x113e2026a)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1da39462865)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13be70280))) (.fork (.fork (leaf 0xb212422809) (leaf 0x123816)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xee19c1b827)) (.fork (leaf 0x1b22e44c889) (leaf 0x1568fc))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x108e0a264)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13623445883) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xe214427849) (leaf 0x12a8a4)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xb355f2bc)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x121e3c272)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 5 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 28 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 25 3 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(prev h 0 7 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 32 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1c23746a8cd)) (.fork (leaf 0xda1ac3282d) (leaf 0x12d653278))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xc05792f0)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1a224447889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xf85e925a)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1021e43b839) (leaf 0x145683286))) (.fork (.fork (leaf 0x10114b) (leaf 0x12681c)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xea1cc32863)) (leaf 0x17a2844e81d)) (.fork (.fork (leaf 0xd619431823) (leaf 0x110e1a268)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1e61cc31833) (leaf 0x1408d0))) (.fork (.fork (leaf 0x107145) (leaf 0xcf597242)) (leaf 0x16e2cc51833))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x13a2540e815)) (.fork (leaf 0x1422644b889) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1318b2)) (leaf 0x1be33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x18628c41803) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x129822)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ee3cc6b8d3)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11de34270)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 4 5 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 31 3 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xde1ac3384f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xc758730c)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x640a813024043084)) (.fork (leaf 0x1aa2d44a893) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xff5f73ec)) (leaf 0x1da3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2023c4778d1)) (.fork (leaf 0x102a03) (leaf 0x1458da))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xe35bf24e)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x14227c4e89b)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13683c)) (leaf 0x1ea3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1ea1d439865) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x124818)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762744d88b) (leaf 0x2b3))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x10ae0e41a)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3545a875)) (.fork (leaf 0x13e2444788b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xf05d9256)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x11b806)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x125643484)) (leaf 0x1ba36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 33 4 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1d61ac2582b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x11d80a)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x19e2bc4780f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xba15429845) (leaf 0x12d82a)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xee1cc33837) (leaf 0x143856))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xdc5b1360)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xea1cc2a853)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0xce19431843) (leaf 0x1348b8)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e6394718a3)) (.fork (leaf 0x1e61d439853) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xcd593242)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1035ff3fc)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1f63cc71873)) (.fork (leaf 0x14622c41803) (leaf 0x14785e))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe75c7250)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1de3ac678cb)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xd219c23827) (leaf 0x11be3026e)) (leaf 0x1b235c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 23 6 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 30 6 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1da1b42682d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x11f88e)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x6b056)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x150870))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xfe5f525e)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1f61ec3985b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x12789e)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ba3544e895)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x114e2226a)) (leaf 0x1e635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d239464869)) (.fork (leaf 0xfa1d439855) (leaf 0x13d673282))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xd55a3246)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x720dc1a833)) (.fork (leaf 0x17627c4e89b) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x109e0c416)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x19a2444688b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe214427811) (leaf 0xee5d53a8)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xb5563234)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x13a844)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(filled h 42 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 28 6 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 10 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 25 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 1 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba3546685d)) (.fork (leaf 0xe21b43282d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x11e88c)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x85)) (.fork (leaf 0x16228448889) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xfadee25c)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e23b4758cd)) (.fork (leaf 0xfa1ec3985b) (leaf 0x146685286))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xdf5b736c)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x2023e440879)) (leaf 0x1ba2f44e895)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x111e1c268)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1da3a4728a5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xd159b244)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1422741081d)) (.fork (leaf 0x1722644a889) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x106605262)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15226444809) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xea5cd252)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xb155b2b4)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11fe38270)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 13 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 78 [74, 94, 110] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 27 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 24 5 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 16 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(prev h 0 3 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 31 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1be35c4f85f)) (.fork (leaf 0xfe1bc3384f) (leaf 0x13f84e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x120890)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x12620c09803)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x130830)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1021fc3b83f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xe45c1380)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f63ac5d8ab)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x117e2826c)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1f63bc758cb)) (.fork (leaf 0xfa1d432835) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xd8daa248)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xea1942a845)) (.fork (leaf 0x1b627c4d893) (leaf 0x2bb))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x10ce12422)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x19e27c4888f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xf25dd256)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xb956b236)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x13b846)) (leaf 0x1f636c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 29 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 2 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d261ae83451e8f0c241858e989e8b3cd43e08f438fd63a7a799c9291e5e3ccc13d8e989e83123c24886749e7f03dc07c8e9c9e7b23dc47484629e771e4c3cb8e9a9e730dec49787e70fc13cde3b7892a9e6b24b43de8e870f813cce49489251e5e0da474c8241054d3cae7958f3186020bf474c4f2f924a0da4796c08301893cae13e8ef09e530c1c1828e989e4f0b6c1708e9c9e4b35d46c24ee79dce2fb2791cee717d53c867738be89e3f3b9c5f34f1d9dce2f9276dcedb16193c6e76d8b0a9e333b6c5844f179db62c1a78acedb16093b3e7678afe9e273b3c57e4f119d9e2bea787cecf15f13c367678af69d833b045714f0b9d822b82784cec115bd3c1e7608adc9e0b3b0456d4f039dba2b4a765cecb15013c067658a7e9dff3b2c53e4efd9d9629ea76bced714c13b467688a509df73b445274ed39da6290a763ced314813b0e5198ec31d8e289277ccec314413bde48e80949deb248402e4ef38f2a24ba778c35506893bbe31789ab0c593bb62e785d112753bae02b80510d9e16c2774c0ed124d3b9e5f08ea717c53b9633e867f0d021a0c74f8ee38f121e2c49d4ee1810601e275ec85110a63a6a75fc911111d3b3649482a71b5e0aba764ca5914b63b162a0809312593b0656b8ea515b13b3e57985f915e93b56587815916213b6e5808ead16053b7e5618ac1152e257c54c4edd950a3b7476c8ecb157a3b7c5388a8115223b747658ed7157a3b7c55f8aa5154e2a5c54c8a8d14fe3b6c5374edf955e2ab4533895d14d13b7676e8edf1d962a0c76c8a751daa29947688a571d9e3b047628ec91d9a3afc75e8d831b02279a75ecebd13e93afe75f8a029d9b3b345064ec99d92286a762cec514553b067608a3a9d9f3b3c5244edf950a2a5276ececb1db23b5c5548aab152e2a645428a91150229cc76dca6114b2255c52d4ec39d86283c7508a109d873b0c5094ecb94ee3aac53c4ed99dae3b545314ed79dae3b647658ec71d8628d451b8a2f1446289450f8a131c5e284276cced314893b5e7688a529dab3b547698ecf148d3b567688a549da728f47548a3e9da3292c7518a4c9d9f3b047658a389d833b147608a289d8b3b247628a189d933b347648a0a9d9b3b347678d811afe2792767cebd13e53b3675f8a009d973b047638a269d833b147608a169d8b3b247628a089d933b247658d7f1afa278a765cebd13e13b2675f89fe9d8f3b047618a149d833b147608a069d8b3b147638d7d1af62782763cebd13dd3b1675f89fc9d873b045028ec31d8a35e46bb89dc9d8b3af44f54ec39d7e27e2760cec11d8635ec6bc89de9d873af44f64ec193f63afe49089f69d7b24744f44ebb8012268c0054eb9801226840054eb78012267c0054eb5801226740054eb38012264c0054eb1801225e40054eaf800a252c0034ead800a25240034eab800a251c0034ea9800a25140034ea78002250c0014ea5800225040014ea3800224fc0014ea1800224f40014e9f9246247c49b4e9d9242247449a4e9b923e248c4994e99923a24844984e978016246c0044e95917a002a749c8bb00153a4645c800a9d1f22dc0054e8d9086002a745c707000d3a2638280069d0f1c0c0034e858e02001a741c6ff000d3a0637e80069cff1bec0034e7d8dba000a73dc6db000539e636b800a9cef1b540054e758c0a001a739c603000d39c630080069cdf17fc0034e6d8bfa001a735c5fb000d39a62f280029ccf178c0014e658bc2000a731c567000d39862b280069cbf158c0034e5d8ac2001a72dc55f000d39662ae80069caf156c0034e558ab2001a729c557000d39462aa80069c9f14b40014e4d8a56000a725c5290005392629380029c8f148c0034e458a42001a721c51f000d390628e80069c7f146c0034e3d8a32001a71dc517000d38e628a80069c6f144c0034e358a22001a719c4e9000538c627380029c5f13940014e2d800e138c0024e2b800e13840024e29800e137c0024e27800e13740024e25800e136c0024e23800e13640024e218006135c0004e1f800613540004e1d8006134c0004e1b800613440004e198006133c0004e17800613340004e158012132c0054e13801213240054e11898a0022707c4c30011383626080089c1712fc0044e09897a0022703c4b90011381624d80089c0712640044e01892e00226ffc449001137f622380089bf70e1c0044df9870a00226fbc26d000937d613580049be709a40024df184ce00126f7c265000937b613180049bd709840024de9847600026f3c2390011379611b80089bc708d40044de1846600226efc145000937760a180049bb705040024dd9827e00126ebc13d0009375609d80049ba7045c0004dd1822a00026e7c1130001373605a80049b9702cc0024dc9816200126e3c0af0009371605680049b8702ac0024dc1815200126dfc0a7000936f605280049b7701dc0004db980ea00026dbc073000136d603880009b6701b40024db180d600126d7c069000936b603380049b5701940024da980c600126d3c0610009369601580009b4700a40004da1804e00026cfc025000136760028023000d366e0028021000d3666002801f000d365e002801d000d3656002801b000d364e0028019000d364600080170005363e00080150005363600080130005362e000801100053626000800f0005361e000800d0005) (ReplayFast.packedGroup 6 0x225c4e6888ea11f423c5184ed79dae3522876ced71a8d3b467688ab89d933b2452e507ba0f629aa875c929007636cc15450b184fa0a0413990b1111d43a649686ef103e1ef2873c73d125143960d49076a1c734942218d26a1c307444b281d4a1bf10fc2198938a1bb24b41ae836312521bbc3e250db8252377c0e950d998aa0b8c62b50779d460c0483b50d7971a1a145c750d599461fb465250d3971a1a2c5c750d192520a9c6f782a8a19f1b2c27e862ea19b18ec0cd8e9f21973abc74e50c9978e42845e250c797362e344bb8b8ea18b31543be8c56a1870aac49450c182720f7a85fcf4708cd42f66e09028a17724ac3b883dd0df224ba839cf5320e63a7a85cc4ad043942de47188dd127542d61a4898506854116495827306ee4112859c8b3205e223a858c8b3125542be1268483077142b63f487e5127542ae3ca87991e9d42a612483e70779429e49280cb129a0322852c5511eb9428e21e814f0821428611786d3124d427e10a909d837e06f474c509b86ee0de449390998aa216c284bc157042942564948e3d1c8a1ce276ec32d0fda24b2781c2d312553c0630a86171d353b2e1c9841507713b0675084ea9d9f18443058e9a9db724a438788a30e853b0e62a82f318ad42468488ec31db63b3c7858af11d823b2c5428f01151a3c0c76f8aa09d973c0c76f8ecb154a2aec76e8ad49d873b5458d5091963a2caa769ced516313c2e7858ed31da22aec8488ecb154d3b4e5688ed1156e2ab45578acf158625845604ed1a1222a8c54290939dfe2a22848ceff1e022a3a77fceff2122424c7688ed3211e3b0a849cec914bd424683d8a6ca11f423c4938a2f0a1a28b2847ca2d200a28ba846cbd31d622f52845cc0d1d5e303a844cc1b2112306c1408c1ca11324a48448c1b051a3072844c92b0e263072843d087124e333c1bd8cd0a10f333c7de8cd0a10b346c8068d1c9daf351423b8d42a107359475c8d669db335b475d8d6e9d973c045498ecb20f63b645384f019e02420c7648ed6a10741ec5374ec994b23b24492808f14b5420649790811802097c5ff508192562ffc37c8c00a0ff0e2c7b0507d971a081c5c7507b94ce3dbc534507995822b0c2ed85d71d3d41de0428078a0eb24a438c881109e21cea839c6e90e8541c640d8817127541be340867f1ea541ae753827920d541b67458e9ea0d7090c11e5069912e273c4485067912a233c4495065a0824162831c7a10a6a14ba830c56b0ada3a6a82fc70f1146225282ec2f90efa24a282dc9270a8a16cc72f8674a0b31c843938344a0af18a47358e471d3d4156496905113aa1f0a829c9271cae39842d950518f7624b2827c19d127139ae3128e6b0c51413617d82f51d39412e36785f70c49412644889bd1131411e36585b0a08b24ac7938e9d00963dda821c84910963a6a820c70f06ba24a281fc9270b6a407c81ec5c11d3d40ee1bb8346a07337b474e50378b5a249281ac95903a540ce0f7812503a940c60d18078a05f1c7c3928e9aa05b105c1ca83b8a0570eec814c3e707d23a72813c3a9074e3a62812cfbd124d408e3c3878f1d3d408649687c1138e1f0a80fc9270b6a394c2d8501d8f7a24b280dc4730726119a80cc1f11d39405e04680c4a02b24b474f853120273d0c3e150118c6e24ea807c8a30e2a2242806c42b114e24a2805c1271f0540261f481270779401e1f48127077d401602d850f1255400e2ee85df127540062b888049fff1a34343893a9ffb18b44d3862a9ff71fcc3f88e9e9ff31a4449d4ff78fb624ba7fac2d112553fce5a28b5a9fe32e340fa8b8e9fdf151433a4fed935216ea7f5c6e30f853fa63f089b30fb53f9e07889269fcb37840e64fe38f8a24b27f0c7e1136a1f7a7efc5f70cdd3f5e3c18fd69fbb34bc75a8d309fb725cc10a4fd9872611927ebc5c510893f5607989269fa73a7c37487c49fa3249c4ad80ec9f9f0d1c4c683429f9b31e46454fcb99b23acc66d4fc99166226a7dfcd4f1f7d3f1e493822901d93f167a187da9f6b3ed44944fc3931e118a7e0c39308b93e867d08d589f7f3e846ab4fad9f5a24b27dec83f125d3eee1c68f7e9f7311944b8845a9f6f16dc4d385b89f6b1d643a8873c9f6721042858f989f6315ac2974faf88f211827bfc48f1efd3eb6190897f06453eae45988929f5322544ed88929f4f34141f58d069f4b1dcc4d587709f4724a439d89cb0e713e866a98eb71aa93e7e4c8834a9f333e644934f9d8cba196c74d4f8f8f5a3e3a7cdc90b12313e662d889b70b653e5e7318e9e9f2b196432a8e9a9f133e244924f938dee3a6a7b5c5f903c63daa7c8c5f71d353e3e3d58e9a9f1b06ac10a4f8b8eee1de449d4f898b4e26dc2d24f879cc23a7a7c2c6f70ed13e0e1de897f077d3dfe0d28f7e9f0324ac3b589cb0ed13d167a2892c9eff11d42314f7d8f6219642ba852e9ef722cc7bcc70f11253dde4958f7513020b427bac2d512553dce75b849c9ee30ddc4954f6f8aa624ba7b6c22904353dae3298f5c9ed31b8c39d4f6784ee09c474c4f6592563a7c7a986f50ee13d8e048854312593d861dc83c11bb20f9c74e4f5f8fae3a0c3ee4f5d91fa19ba7adc13907ad3d660d582189eaf086c4ba82169eab249404680c89ea71dec3ba8e9e9ea316ac4924f4f891e116a7a6c829106224ea7a1c7e71e853d2e40588071275)) (q (ReplayFast.packedGroup 6 0x2cc28d6cb211661469e8d391ad1951469e8d391ab1929469e8d391a91905469e86491a718e5432684090c918b942068449081188d42268448f1f1e323c745fb5089a11230c278fd1a31e3e46945de51a3a342468c5d451a1a33e46845ca519fa11e467c5bf508fa11e46745b5508f9e0a423c5ae4f059e1a3c145a34f0d9daa3c345994ee19d4636347948ee09dab3c5476a8b229ecf36246c38ea100a23d9c0164eb390323acc7eb51e99f7a0dfa8f3cea3010606d403c50cd8c6a064c8664fb18f5a14cc751864d0a9a3ec27b5cf6f21423daa8f2c2310145478e118805e9daf111412b5083896e0cca842c4b704a93bfe25b820a9e173c2c77f507b9e162acc83d908515913c567858f1521062ad27eecfdd1dad421e8438ed6a3633f748d851e1a10e46c28efcd011a1d47766818d0ca3b7340468651d999d633da8ebcceb19e947566608efaa3a7327c65a51d1994232ca8e7cc9f1965473663c8c8ca397314463351c998a6319a8e3cc5118d147166298c68a3873c1c61d4ee797663b9a8e0cbb51dcd46fe5c58b9ea37b2e245cf51bb97162e828dccb6316e942468488b52a36f42445a84eff95663c52785cf0b1dfe2a2a785ca87153d3c966ae8f249e13356c7924f139aba358278dcd5b1ac146d68da8b3a9da746d459c5091a36a424459e4f179e2e2c928dad1b51da63c6c7898f091e162bba8dacf17165146ce78b8b269e4b357c7924fa19aa23e8276bcd411dad46c669f8ed6a1db34f487651af9a7643b27eecd191fb9421e68b8fdc9df3345477c4ec79a263b1a77dcccd1df53b266658ec89f9733247e5908719a53f2e7e58cdca35b32448d5cc7f235331bc8d3cc592193310c840d08918593c1e5fe8f069e1f2fec7874f1197f23c42845cbf51e31422678e908921162fcc8408c02a117422c6085089a112307a773cbc31dcd3c8e5e08f229e432efc790508d97763c7a78ed1a51e3a42345dc90c9179142368468bd6a34b2e948d1cb9123432dec8cfcb67233b2d64847cb431e0b2cbc786ced5163d3c56563907a9dab421476a8f151e1a2ba45628f049dab3b5458950859562420e5438a9a9dfb287c77e4ed9943a3bf2792cf251db2420c6b54ed99db235ca792cf25210a420c6b450859db235c27eecfdd1a5a42146914fdd9fba34da77ccef91a5642146904ef99fba34d2763cec71a52421468f4ec79fba34ca77dcefb210e335a77dcfcb19c13b26764908719a93b267e58cde9e0f3c1c764908118153b268458c189e0f42246134f0f9e1e3c1c8408c089e0f422c60b4f0fa1123092788cf111e1e42046034f0fa1163052788d08918453c6678c8f1121023012788d08b18253c668448c209dcf3b9c78c90c917a13c668468bde9e473c8c78c90c9179d3c668468bdc9e433c8478c90c917993c668468bda9e3f3c7c78c90c917953c668468bd89e2f3c5c78c8f0915da3c4278bced5162d41ee83d8f171e1e3c1c575507b9daa2c5277ecefd20f63b2477d8ec71df2423a8cdccc706be33127decfbd124e0df4495883b125d40e67538929055e3b3481c823ca0231fa43f290111e853dc638b871d0e1e3dc41a150319d46027c81851998256074a8cbc157042943761ac90dca32b3a8c29c852ea04b3a8c0408078a327464c1bd9024a3271fd41a45191a0d2225c221892aa31f3a941c881210231418e751856b20c540d60f78125206a40ca7ecc4731fb1402e1f4900aa31b013c0288053125622cc3124f9b9d4a057409a81189d773aec7cd518b9d463ec27d9cfb3124d3df67518f7ca31318d40c98ac3158217342e390cd021224928c3c21512d608628c2cead07d204c40c58127028d460e231899108bd4606232897508bd3f467e88fe69ebf3d7c4974fa59f4a24aa8bfceab016d45f675886d8a2f70c7449651799d4e1b7a75bceb7120545de7578708a2eb1da44954eb99d7212ea8b9c0c9124945c62d38924a2df1694492516d8b5224928b5ceab0ad145a63e1892ca2cf1f6449751658fc224ba8b1c7bf125945867b789210141457e753823ca2bb1f04496515b9d5214928acc7431251455e3a08928a2ab1dcc49551538ee224aa8a8c76b1255453e3b6892aa29b3a9408c514b863e24b28a4c3211259451e192892ca28b3acc1c451439d5a181a8a0cea300f144fe0658924a27b0314492513b818e249289cc2a7125144de750802ca26b0a9449451339d5e09ba898cead028d3ad675a844aa25f3aa4037512d9d4a179a895c2cf125544a61578928a24f0ab44945125855224a2891c7391251448639d8928a23f3ae448b511d8e7e24a288dc2d712554466166892aa22f1f7449751158fae24ba889cebb123144460758926a21f16dc493510d9d4614ba885c5bb124d44262d88926a20f16e449351058b66249a849c5b5124d440e75d84c69da30fb41f889389e133c247688acb159a2b0c5608edf22063b445658edf15822b0c56685c7155e2acc54e8a852125440e49280ff155a2acc54e8a8521253b467689103220a3b445429093153e2a1c77e907b1d923bec763908f1df228744a78a1ea20b3b4454c8a9d150a424a881ca97153a2a148495101833e43fe112821ca1fb328c7fd8ca4a1f70a1c1478e98a1f32494359853f1ea143de1b18809068d3bde4928ec51ded43d61cb8e98a1e703bc49350f19d421c4428484eaa1df) (ReplayFast.packedGroup 6 0x249a993cdc121c14c961ae892924160d841a983dd0bf2374c96790a50a060ad4493862f044238fc31d893921ce108c75a53239e363c22990c151259a4c126e9c5f91ba642949828fe70172450285ec3d707c217e498590a5124d419e1ae8359125a4994494920b24ee0d0c10a8151260a0a24833900d1d524c6c226812b204a02040eb90bd077d4ab659f863b16814a064978fbd06ee249c2a891170fd24a02975c8fd125d398e98c835d1252482c1ac92bf0356398c1ae892925d649f447e892ea5d74bac4974e639cc617d495688fd125d4ab6989867708ea3dbc34781d3204a24bc09192e5260a4ab2731ce6311fa24ba731ce63125d4ab695689269cc724b47a18fe30dd23a7c2a48e630ce94c7e5b28b6ca5eb17d43168e730cf1465e46588c9111d4c6698c835d125624a43bd9299125d4c6698c92bf06b224b424288e5125606ac8c382150c2622cc8cb927125e94ba61df83bb201a4c2297ac359125a0d7449792f5257a3d0c8068fbd13920d0c7fb812b02aa05447b783b9204a4ba2938c5f50cee39cc3165197917e23048cb888ea63324ac1ae892926321dec94c892ea6334c640d59271257e23f4497527188ea0d74494920b06b224bc9388f45011e4c7609581cea63711d4233531992564afc0d588b3230e085430985f50c5a39cc33b88fd125d4c5e428930c9cb72e343498b8e9cc7398c72d915ca62b04ac1df53138cea39b43374ebb915e3aea988d1fb07754c3e7f18e5d20394c363719178a617088411692a6a61347ec7205307925e4b9447e855125754c1614582851d314c0e0d981b51d314c060d381a91d314bfe495914f13923cda971c4ff229d49c6495892f25d60d247de927125c615244d58f64a5fb325c63e8c84a5f72cfc31a8b40a5f333e47d391db19fa342c95552f797de09445f852f5925224bc7a192bd1f7a27241a48ff72416152483952bda57a24ba979d02907b94bc6662920b198d4bbe5f791fb17e14bb62a491171cc619d2953c3e5254d4bae1ac920b1fa54ba66f48e98a5cf00fc89d52e591fa15448528e6d0ce94b8e49792710a924ae2969c67d25a53b6e49486ef1db54b8629b8e9aa5bf3d8c29f913ca5bb2b0c5608109021e3a7296dd12d1d354b5696a8926a5b33a6c2f4912ca5af410c82f52d584524442969c68312754b4664d8caea59f391c71d862ea59b01ec8a052cb9c4e388c71d9056a5930ddc49352c780aa48aa962ce3d1c6a4412961c35d068a09fc13c909ca57f06ac95f52c1925624bc37a91651d12455295fc47508b94af695b92bb9e86445a95cc92b1ea63a7c37a9154a56f24bc4da854925154ad61ac8344a5671bac88e5299a53224aa958c92f222a445c3f4918724ca4a0410c8e0b044a088433789390bf2097c86f83e307b94a0649384fd25024412957ccfd1a154ab61bb83429dbb3b7474e52aba3c23be47d091af1e363efc78452a99162444a953c3e312714a9671d8e4522094a8e37b86e5109245e2950c6811d3d4a7e145828521394a761a4898706894a6e5b68b80a5334a544e4892b0a0222cc79b5297a1ce271488e529592561404459914ea52714dc8864f87925e249c2a891171ebe3e1c8875271a4e24a463408674a51f24a47a98e9f0dd63b6a946c6810a9219d2944c92710724a22945c92f1e863a7c37a9164a513249c2a8850b22114a1e299910ca50b0d641a4528389de3b02940c4fd125238f47218e450c52439c45688b124ff2294776527d8bea19fc33b527b9cea39bc33b5279a21626cc84952779252228c3778e41a24239048ac4fd3925a3d147a1853d1fa549d627985c1206d49ce7a18e9f0dd245a2938cf5f0cea19fc74f526f924e16fc2a3910ea4db06ac935c47908b9428e20b90a2a4d324b437788f52039499e2a6910ca4cb184c10a5263843e0862930c92d11ea43a292fc929083600f489c525d9d36490c760525b837606e49045259915e444a92bc8511d7a3c047605255836e4842929c8ab113e2262928c925006e043c89d524f82f2258c0be524da1a248640bc52039ea61a34901524b91ca11dc0d28460a49306c40d79208a48f15142df85bca48b13c476052438c1a182474d524182a63a6291fc223043948f68ba914f1d02415a91dc031202d48e608f9237826a453291ac60f1166223a892d12512fa449a919c6e522f141ce8398928a463067c10e522f9d8a249287ac39521e9405e80b8924a45b04ac214824d215e26541db522b8062053489b5229824e05ea913c47903621182912c92d08f202148bd5223924a020489e5221925200d490a521f87460e8474c521d885204ac90dc17512d205da90cc18b031a3a7290bc08d22f54856494824d085244e2909c47308cd4846111814b0439483e08f8176a41b15f4886520b86de207c496520985220a4c74c51fd934a249401f91fd101244f4903c08d12594816426884f1d35480e7c586871ea5480642691ff8dee45e28fed1fd101e0dac49651fd902624a28fdc24f0de224a28fcc92d101240728fbc925227e255489d51f59d3a40a409783dca3e7249408491f1811245ca8f7cc81193147b66408c92a3d7316c6385089a11231127ebcc2f1889422e6178c4aa11b4234845519d97262e9a8d2cb9317593c768478b7c9e332da45be4f1f96d22e0a782cf0516b53b5676a8b36a3532c8459b51ab9daa))) (q (q (ReplayFast.packedGroup 6 0x46c277cd0e31df13d8e7b191d8a3af3d8c8eb4ec9a3363b2277dd19b19863bea9facf6319cd4fce7b18ce8a7e315cc2bb8e9aa7df209488f53ed924a0d4c8b951fba3f6094449653eb8ae615dc75e53e9826e45329f3c3ff201a3ea29ebc6b327ad36b60bb8dad02f54f960ae81611d314f8e1ff900d1f514f4e4968e9b27a61b8c80e53e18ada184492253df82ce05a474c53dd8c2642ca9edc89d114224ea9ecc9271c4e13f481f53d78d96183c35653d5a2c627148ae53d38f3e1e8474d53d19be23a7290ec03d24394f3e494803322494f365c68205171d4f2e13c827f1d314f262a48ff6a78f054410a5235922648d29e2c92d06b23eb29e1cac30b8e2b029e0c6cb0c5d4e2e682938b1a0d4efe16e82df12714ef64178804a7773c9c12d911a9d8b47ec18d8ec520394ee6046808f20394cc6998892ea76f249401e8369202d4ce62419338a76b436462493b3985230ca9d8cc5f18c243646148fd6a74f3e848d78fbf274d4ebe23a81ab03a54eb633889c10cdd4eae38587111d354bc632786571db312b48c34eeb9dd644da848c8a311313b4e7de882f1f9d46de77e91b71da6419c5964ed39da642427b1cce3074a339277ecae5025a2b9a871d0e3125622cc69352f7a5ee3bf47b1892509ea3b6297bc9291db2010477e52efa5de4bdc496519b998e33149d4919b25e224a29d4d34d12494e9e6b18f24a4e749cc49653a58afe152c88653a39b7e36f48b953a182aa4dfa9cfc157273b10dc208539b9ea6408c7bb5399924a4e5e018913ca72b00c420b9393825605da9c8c5f50c6a18b29c7c15526ed4e36023802f226d4e2e438886f1d3d48a60c59228a477249491d9300a7133a6c76785830a0a3b029c3cac301fe2b029c2c359069939267248e311d354e0e2bf85831d354e067448e8122cd4aa648692a8a61324a44049308a6ff01449bb537d9222211c46b537b91fa240423253799d123a048b25377806244da9bace391c8644129b9ce311c5e44229b8d10f1c6e44229b7c9ad22d94a462a29290a6db170c2e2893aa6d724a43c2889f22b149d693a8924a6d324b48fd853f20394d9e4d78fe2a6cb249c74f84ff207d4d8e49588b30a163b3c91e5361924e16fc2a2910ea6bf00bc0229136a6bb10e4208532991464ca29adc92922ae456427a900d02ed381e1dd83b91c0e4a9a8c5c54b23154d661148216a6af09149a85355925622cc28591749d0b439c7429120a6a713d40aa9136a5b33a6c76785f125b14d4612e915ea69f3a247408ff6a69b4d34413836b12514d36411892ca69700d489b5349924e15447cc4e6d9cda189a9a3c46908cd4d162e585c912754ace4948f5325663a7a6eecddd1d394d0e4948f531d3e1bac8ac534185d23a7299fc48f08cd4cf604d92cc9cab395472f91049d7723ec75d533ba22a4b048b28e571d3d4c9649788fd0aa24452958cfa71a154afe3709178a6334c6494e8349257e06ac8c3821924ca4ac41129324a673023498e52eb9cb239448825325925622cc493850b0c4a17e47de923d20a63aac8ba892f264a1be42a39117092a4bac1ed52b1925622cc7de92b0a5d700dc81452b1925624bc95888fd25da4baa99bccfb1a114c865c6868f171d41ee2128edf88fa3ae27f7cf5320de3fba785cf0b1dbe41ea992c92b1f7a249c285923d0a8e3ecc99252b19cd6142c493822511fa49c2992d1050b9a44ea988c27f04f24c027b1ced9007e3bf2993cc5f1ba330cc62452e982964a027f2cd0510e2341a99ad1731b5644f2833cb3f031e2d02940ce9d243200dc92752eba47a4b042808e9ea5db4bb44974fc592561dec94c4dd3a02218a298cd3190356123c98d50bd9d423a6296ccebd25b13fa67f4892e9bc70f6c4c083dea60f24ac285892f107248f4998c7eb0a8e445a731ccef19f54c661ae892924160d6449692bf2632398c47488e5090a06ac10a821924ca4cc41ac892d260e0d0c1ac892d11d223942428de31bc20a241b08353217a382c9539329265542f61ac892d260e24bc47e836106a642f415f82c104be374c1ef930b124e4b942a88fc49cc74c647318ea906ba24a49058359125a49dc0d592bf230e499410a92eb25020d0c83388ad1162110c99a844d1fca0f2c12d825f25d23744982932706ba0d644968929241649dc974892f1ec63dbc33a8ff70cfa42b44528e4123f6258c1e04f639d520d74494920b06b224b40a89305228201ec7b18e9d203a049c9885327a04a04a404093271d393f961ae892924160d64496918724ca4bac22684870432382c940892f042a3aa47f2835d1252482c1ac892d24ee0d4c1b0918725d61134243892f0432085475493251ede3d7433a92b10bf21a0c33e83dd20524c2c6de8dbf124e20b449d8905114a447c72086bb23f644fc0b9817107714c961ae892924ca08647058359125a482c9759281125e08547549325264240a27f2cfe51ede3d742fc83dd2052021c9934fe59d520d841a99025264a4c1481492a70246021c7f2533583564c6a999c6931d3d4cc6754812b039e4ba4997c08720514cb649691fb123a094a995c8c511862242994d00d2629378e87081d30102374498250bd86c20d4c85e843f058a0acc6e983db07ce0fa49538de51bc64ca474e8de1225e02f48705329810e07ec8704dd391fa17e46e98f6f0cdd4c1e7de8377260e) (ReplayFast.packedGroup 6 0xd7c494551da6020852a8dcecf0c495466387892aa47f067c91f55178d8e15bc887551592263c04363856f0d59544e4198fbd068d54461bb892f0dee24aa802c50d200a249a9ffd3ff125d543e04681ceaa1b1ebc497550b8dda4d9aa84c35b1271541e4938839269139660e9895903a946ee394872b1f2946fe8df91bb171a2e3c5c2897716f145b68b68e5922e154160d5821caa071214472945eaa0315f42c08ebc9e23048c7cd53f398aa315c86c878d12513bee77d93f2a3af3bec8eb4f219e423c427b1d1b5169d4fce9f98f62a9ff4fcc6794f079f96329c65d4f0f9e1e4bbc7838c3ca9fb3c3c61c53f59e1e30da7e5cfcb27e93b2665f8ec8a9f7240449754f9888622d449554dfa086537aa6ecd8f29b9524670f9490a8db0ebc1d8946ca467387c91953d78ade4f5aa7bc4b102c648fa9abc28505fa4d5aa60c7952981485e4968483242d4f6671293d8a62f1c5498b52c392ea4b0a951c715254549963079264a4ab12b492a52018f564802a4ec6470a6e483291cc1492471430624790c09eab24941ac8f549dc3361c77053e18e364f82a58c04f2961514e1d09452a46f0e7c91b53d5a7aa24b275dc8371d754a5e94b8928a0f70d9c83d5125a24a24a28d4d1b323513df629a854f1ef947c68f88924a9df1c5c49494ef2939515e3209456a9eb1cac3948e9aa9e71bbc4519120a9e33ef44178348a9df109420e8938a9db457c74c54eb89e6455a8f1d1e3070553a609581cc9fc33f8449754e79d423a6aa72ccbd1d91538e817892aa9c3142c31254df9d363b3c2fb863f29a1537690f9350a9b71b1491e54d99256428411488b31d9e535e284923ca9ab17dca6854d3925e1e5447e9116a98b1e54a6254d18bda44b29f0c50527c1533e9df9128a6c724ac9aa86f726c553360288fe6a99723cc88f54c99c8638dc31754c7a1420862a62cebd2981530e0db933ea98323a4a5fc643286952f61cc839b1d31460648088fd071a4602a5dc4ed1d81515e29b9456a9730ddc1a654b7a08641228cdd19b23ad52d6a3090ad0c5a18e43198f42a9671c5c49454b1829a4ddaa57d48f20ba24e2a56cf0d1e0a3fcc8338b2ca933526449790d5125952ae406892ca953249c87989531fa936f66de8dc103a1529e65594a5a7ea32e47e54fc7924e01647e354a39b8e37340e854a19b8637240e8549f8d8e1ab2a4ec9290e5a1c8489493bf1255526e328864f1d355266651832f1949525e6cd8d9915862b0496e8101124a4f0c493549591de447aa49c551125d417662a905d18ad524682186e722f1523e62b8c5505da0bdca46c92b218a24a2a45cc551316315a82ed05d05e224aaa44c7a9125d453e49588350a16453aa43c835290b2034402548382fa25440bd548181fe175c492547f8a921a4ca3ec675137619caa3dc3e90266378aa3cc547125d4a1e320854f250d51de2ba85330c82515aa3ac15102aa3a62a39cecf111d51c6146828112561c4c494546fa54e041c0869028a8db40a4a35c1cf1b8a074aa34cb7921ae2e045cb53fb924a2a649fd5467831a05faa32c82f125d40660f79018a8c70bfc23c8466a8c322b445890aca8bf123c0d29182a8bb4dc49898f86a8b7153c32c8f5ca8b31e8c3d38e9aa8af1e9c2a7910ca8ab2e345c790d30d2a24eaa29c305048209c49a8507f8906092c83f4ed181f603f47688f3ea18f2e748638b79170151468738e85259e3a7a7dbcfb7124d513e89b8e98a89b4c8472d8e9e9f2f4c4c33a8f971fed50a6a148f72a89706540cc8938a1d743448758e9ca8934fcc67854478d6a22a488f54458182073aa21c97b2291510609b8de2a87f14ec74f543d88720f5aa1dc5890b0e3a6a9bcd3791f4950e6046922f23f148de0af9236a86f194ca1ac8fd11ad50ce29a86e71d3550c61258e9ca85f1b1c3374fd180963f42a16c6b30a7e45c2917c08f245d50ae01e8176a8531fb44974feb925a20247f554278246073aa12c8e711ad508e08f81ce9b7f24a41b4925e9dd33ba46df9110a84330fc4958c5f18c243146158fd6a83f24a401e8421227150761ac8303253950668ac8e412831506e49486ef1146456493b94199d123a7a903d20b2276033440e9206a82f44f46e1913aa82b2cfc5a0819303363a7281ec5bf207937560bb8dd502f1504e0e78dd703a150462fc83daa81f03ec07e8938a81b0474097914ca81737dc74e4fc188e63f02a04c249076d501e6e48dc3039950160959403806a409e0aa8176a80350041d49227204d500623c846308ca06bc79452279e52489a9ffc6f904be24aa9fec1c503860ee29fdcf0b1e2a4e1c55653f988ea4cfa9fbc47922f548ce9029232a3ab2064412893aa5f324b44749368a6cf24b49b39162a1c7438c97c52aba1c64aaa843d0e3210d466e8cd91d49d8f438c7634fcba3363f2a8d9cefd23654236977908c9e234bbc78851a19dfa4bdc8d08bac9e1f4bbc78751c3a5de470a78bcefd1e2d3b5697b8efd1da946d677e91b4a1033bf497792f72101422697b8efd25de422278ecefd25ee3c728cfcefd25ee467a864d2f71dfa4bbc8648c70a3574bdc77e91aaa3473bf497b91a2a3b34bdc77e91a1174d3c1677e92f71e093c3677e92f71e193c5677e92f71e293c2e77e92f71e15423e77e92f7211e2e0a8dcd1b72371478687191e09fbb438c7ee51b1a1c6)) (q (ReplayFast.packedGroup 6 0x2a14afc90889e3b2a14afc8f1ca33f2a14afc919ea3572a148d551a3950a57e48d151d9950a57e48ec4f05950a57e47824f0b950a3c2a7f9d5f91fe5423eafc8a85211d46e6afc91b8a36f57e48db8b6316ed3e86b038fa09f7f581c7df5659ac0a31d2b2bd5f916c1594eafc8b5eaca3581463b5655ac7604ac1fd840902ee595440e84f52ca211d420083fb080e102420183b92ca61bbc45180351f464e74495565182560fec2048dad08025942b2ad63b02560fec20481770802101c49480352caa11d4b29565582560fec2048dad08025942b29c3c308b206c40d78e99078e457ab28c475078651ac814564d922659327e4c60f1146244c423870f1f91593e41c9362ac9b183c36286acac97207493456258e425892b24c12b08ea0f0ab23cfed221d5916495883909fe4ae2b21cf5325fd59067528f46ac7f14043aa87572c7b3d0c7f0563b88020fec09584750786100420183c50356118ab1cc043226d58de2b7903d0b5d58d64938377068558ce36585052a3558c61bb8342a99f5424a6752a18cfe4a82b17c0351ecd58b6090914cac5700d4ac65629825611d41dc562790724d52b12c80d122a15ec9de50c9922a15ec356525f92520d7492f5081abf25814542908123d6582486453a7ac0e46c49d356239fe22de2ac8c4fd0c765642abdcb9916ca3c62b10d6212af550ae4518929201a50aab10c8e5011a24b2b0fc50b203e48f2b0ec1fd1271586e28588b30c51586627b9282a34b46947905617807a58560909613885205daabec1232af9377e4518847112137de6fb8ddf1d3958467939124ab17407cac5560f825e046c8a6560d925210a489a560b825655f2b04cc3f29163102b03cd4b29f63532b02cc6b2c0a31ac497879918d95816496830318d9580e5c390c6ac0317e4a7d8de2a59315bc9648fcea12b24a484a8e45139a455aaffc20504023a72afec92d0f2220348ae55fb925a1ba4ae755f996aa06b45ab55f788e60bfc22e55f586ba0d12af9c4a905fe3f02af8ce1912561424a7155c3ab86116aaf7d20b125157b66d88e9cabd70d74aec55e7a89233f27a5cf4b1fc549060ad9240a06b40d4af3519da33a4232af4c24d08e60f02af3d0191d3a022c0ea55e5950a5054a4b94acabc7089410c55e188ea074aaefc39308ea4c52aeec34b13120d22aedc377068d57661bb834aabaf12b495a55d59d3651648bc54e3a9c64bfa9fdc30d06853c365428927155a4f0c7864f15950a3c549fd55d39e8e4a72ae8d3f51899573e496881d0a7e414298ac417262957361ac8348ab971a9c5d155c98e2a1c6c74d55c78256571691781ceab87265c23055c18c8a191c74d4f159e2a3c2c9e18aaeab7f24b44048fe2ab7b120c20b812b2b0643d41df55bba45e02348b155b9912e274444a5433925a4d9ca199020ab6f12b410a4f9ba43e3e6aadac72f0e6245c2ad9c615225956c60af81651e8d56be1b88353068d56b60ad81531e8d56ae0d59096aa130d44a8450278062409aad4c5092b49569e49280f92b0d56962bc9244ab4731548268c56ab433c845cb8baaab3f06ac2568214ab3b529467751a783560e3423a946b20524ca297bc19f0435502609591991b5a05eca358ddb2052502474e52ef82420ee26e3d17b1b8e451aacbc92d0a7e565a77ec137231d3f2e5db8fcb1dfa4bbc97b91a719753c865db8f20a11b2edc8464f23976e3c8a8e0cbb723813b9e5db8ee6a1032edc8405089976e4222864cbb72191566e241812b076e26541dc559988e60e341e05597925a23a480e559591b24db2a43c571290d564e2b888111009564630786cb0c51563e387892905fe0d5482c558d809e44daac5c92b106a48f2ac4c46f1d71561e492803723ed51ce4599472a86b1e94a1a558580aa4d4a96ac92700b24b52ac1c12b260202140e755818ade1acc356557f9c423874285951aa9a3212ca68531f9736431c86b931e9cbb39743dc87b5283155f624181ceaaf7121447381ceaaf30fcc1fa8e9caaef403442c83a5077155d697a89b524e1535e39194d6aae71b14a4d8e9b0bee19e2ab8c92f0dea1f9c7f0556f8a161b2c735556d98aa1e0462b5289a5121b3c493556b88e23ae2ab4d0a10bee3bbaab3cc5518ae3b0c9a055659c4e38ac9395563a6624a2aa1fd43f125955867578e9eaabf021c0664dd99bb20f02aaec54d221150fea1f8f44aa1724b43f3950aaab707cc0f68938aab336446c58f46a9530274a5455578c260852aaac92b2236254c7815553913e22b444d55518c96193474d554f98aa408c62b554d9256110402c9118aa9742843628f58a5334b2c94c54b3a01a10a4a598890aa9353e41fd88969eb711047ad5547924a1764279916ea36b1a0c3394f639ec646d4aa28b34a36b46d45a65545967e2d044b68b2caa8715dc9225541a40a4b6aa9fc4a92a7b0bfc95a553b82ae4402734c5cd0ba63a7a726ce4d1cd23a6aa9cc1a1073e4fa2a9bc96f039954d601f817ca3fb24a488e91fd22b154ce85086c7042d54c637b85071d3554be2a89370aa5b0d341b0835312713cb64928f2d1d313d6e2478f5aaa571c6494155299e5249aaa93c15b26fd54962be85811d35548e29a910ca2ff24bc88a89d322cd36f63ff94710689528674e901901165284a518dbd22fd3b364948355049a3b327edcfdb042d54868ae93d52a3f) (ReplayFast.packedGroup 6 0x229435d93eeaee74f2c9a55771925210a4b96961727955dbe81e9061206d4c8e7d09322a6ab24ac41a9354aaff1b3cabf576dacaa5da26f2cde5227d5dae1d0947504293efe5618103158142464239090ae673fccb998b40a1db3f747638fa121da3c4c7df8f24aed30f044b183baaecb109c2369764aecf08a410e576586c23ae2bb1cf6f1e7e43cabb0c6e90eea455a986c6151e0257249865523aa463a6abafcead2acd5cce58e9732aebb3abc734575b9ede3f9abacd47504295d5e01d960caeab2a5c4928b1d124e2ab49e194ac9b6f36dc89e5713912e5c4cb935753922a5d463909726abf353fc67e5723952e2c74b918ff31d5e57e28b8cc2b125224ac62090d92d99596e62a8c572ada596a7a8cf5122e15d3e139892aa8434dd48ad548bacb2522ca10574d98925c5aba5d72711264034b8e574984425d1e980821cae8b08746f081d4a7db4fb449c57438256109c23f83b8aaf755ec7f88b96ae83244ca7c88470c1e43bab9fc0311d315cf6821970aaaff17dcabf573b8c6a493ab09c03d2c255ce60c38b2cae6f042ca3753a185164e82b9ac20122615cce7f994ad23122cfa997cecf21dd3b4649283e91da24cbab98c42928055cbe6578c8529ca325c77d94a72c0d3fb65d78f229eeb4efc7ba55799a0a55e46835361a6c240f47f6556b893e0d6cab55649871a40a4b2455e182565782b96c929007a5b12b95cf012086225ab94cb492ca544d689a9138ae4f224c4ec888eae4b410c7678896ae472a5c4928b1d1fe652b497d9078ae43054477e571fa60259dab8ec38d2c514fa608f93e8a19b43345a0571b88525922b8cd4df274b14dc9d2571798be5962b8ac03d02f144d61599134ae2751c480696c4ae2306bc0d88e989f9724a413b8fcaae1f00fc01e9120a74b19049d25073903a41cab86cbab1e4230cab85c895137e2262b84cff316dd55deabb8892ae0f5424894570590ce218c80e57038d965382b80c19f23315bfe7f98f18adfb4034449510b8a8a442a991d3232df73b1c8768fbeadf330d462456f7992e37fe62f9659190937f66fe8dff02f55bd662a82e918ad4ec69d89658ad132394b4456f3ad023abca2656f1967e2d04a0a8eab2d055016a0294bcaaf72dbcabd53a7a89234e49d3557b96f251a45c0957aaddf239446b56ed97563c82b75cff316de2e02b74c07d2281430e494803b05c2430a9d3ccfd1a163be49d35129a25224a2893c19f08f607cc8cc54cf925209cca675327a64e5962894d12912a2449ab73d4bd26355b9623a812b085252f41dc51a3a3464232955c4292c514abe8ed9449255e4aaab55c1ab2d5541ce7a99072a1cf13cc873517792563d0c95c8e9f1ea627243749176a65f44ec4928037265e45cab71d63b124a101c92f56e1aa4a3a6c2838ec0ad9f1bbc45196ce9ecf00cc7b356df806644daa95c4f92a555b76404871710095b6e47988ed12755b661a283471e8e0b2c9bb4e5d86ba228c47a926121ba14dcae48e5cadaf12149dc51eb9d3652762a6949ca103121486e5089a11242048f596d5a1b230a2b37c927125659bc28588392ab95b4e1b08938ada311ac23156cf8bde21a2b66cfd723d55b2e7418e7f1fc55b2631f86411d355b1e3f593d4ad8b24a41ae9138aa33546449456c388e224e2b60c92b124e142c4db88392d8215ac9b156c18a8e44128c5cf9523155afe49388390aa2443ab5ec123229944b62fb912caac724bc41c9562ad773ef44198342ad731bbc82853c9925e1fac9e456ad8ca25ab2b5bc9150d8a1ab27a8ce3d1ea15ad60d6865304295ace1b98351068d4c9e620892b125230ac86c9326ad634b2c94a534da69a20341a254d18c1617dca6856afa05e47fab56c54f2a455aae11490b8ad533d0c29d9020ad4f1404b4356358ade15ecb1a56a58a123b02b51c7912579405680a8e9aad43193c328902f2936410cb4d569fa69a20341a3569d843e08728ffc6e7109247fab4dc6e723fd592e29f964aad3313d4b4bc81d0dde4482b4ad55b03a959beb37892aa1c73f7487690e2ad27228c387889aad2306bcb3b568f963a52b29d8cc41125630d462493b0ad1b20f488956258f2258929b2c81d1ea63b6a9b0d36126c95a2e29a918aad131bbc80e5687aa1650fab42c6e720395a0e31a863b1d3d54e608f9538a21738ac714903d221626a49b05681971a57fc5c7567fa07a4f6427e967d9366442ab3dd4f52cf320cc40254bb89f63c04a5d8e9aacdf40bcb375677823e4532b3ac3d122bd59ce72190371c6a38fc3144e439c6e390c314526b85fe49aa839d29709e641cab38d39102f5521e4888721290d39b67398e6cacdf24ac2858839203e4d8ab36c81d27a559ae81b84f502ed59a62449346ac7300bcb1c563bac76100cad556679c6e45bab32c04b1fcd598e340867f24e559862848624acbf141c922565d8c82462ab2dc77f1d3d3f2e4948035226e0af486150e39f423efc99151afa35e3efaaf2c4690912118ab2ac46908da24e2b26ce9b0dee3e92b1dc3fb080258ec095964d2caa3bcc9f589132bca235c47e892eabcb1a94b2a564d890a23941dc5655acaa1accb1d86492c9957e6afc95e4ac0f581ca7f90e2a95b57e454294acac0b5814afc8a851f954aaeb0392aaa3d758148f551a1950a57e48d051cdac0a47327e6d6051f993b565428ed4a113)))) (q (q (q (ReplayFast.packedGroup 6 0x5cf6bd394f9095a06acb9e81ab12525e9c256835d042a09cc894815102aa0ae4861573d92560854309815102aa5c9c7a39064af2b184cbca578184e644a415c82bd069a4e3cbc050c39e8e0d32b68c4872da15e9e49784ad124a5e9c73e94f90356430c0d5973d0c26462ab9ec1ab29f243bcb9383a5109651c49a895c91d4651d48c550c392561c3cb93861304295e9ebd38847218624bc47294369cfb53e473e96ad2e794d864728847286d430ebd394f9125e430c495884711ca23f446b86550cb240bcb9386132b3d430e494892f2f4e239442394bf035609cc861574b924e20e42b796ad2e961b1c2a89571205e4d84b92c84b0c9e17ac2f995b2ab0318f4ac0568da9f21b2cb4696ad0c1e5c9c0d5967b0e52212cb9295491f955e9e49481ab2399541e493850b0d9e541a913c3a5125253e4b55860f2e4e4644913892b2b1e5e9a913c60f2e4e0e8cb8c87290ff21b1491388ff25515a9e0d5926b2d565e9abc1c1ab2f3e3d3c0a89782af4f183cb9387250e3e51c449496ad0d8a5a84817972b20863a942fb95b3085e546c2f588612f4e5a9ab55c14b2d5554a6494827326a258bc84e860f2e4e5c1cba481512e323d1c39487f91f72240436292a92e495c1e49482732ad65f3c9df9706a44f227445083a313360e94307872b101a58bc90f8ea30d8a526ca7a90c90bee1ac4ad990ad10ca21849138fe2ae4b183c39596ad0d8a526ca7a97252086432475285f71142227435895292b6642b4432886126cd5cbe62496572e2e326cb9757e398525f5abf0c48523f1498689f913b23ee48bc930557b96ca2db478f957aafbf1bdc98b57dd993a32babedd43b27795a3647f968cafb32cfc0cb8b40afaf422cb8b9659218a31047eb50ed9a1243b2beac38d08ea517a8eccb65233e4674b1191d8a4b323fc92c4e7d914643bc4498e7d0e365ab4b9555bf901256fcbe9c9b122d15f46b9397130e4a410abe7c48708d6460ab57c6152d5e3c026fcc92906a20d2c6fc9128af9b38a4711943ead5b15ccb56574bae9618548ff8f0127e25ab2b0ec7ed064d41f65c68b8f20fa58728e6c38d2e3611d41e29182a18724a421490c323995f2e1c692aaaf932c748ce91d91cb643368668b3ea7d305449f44f57a8ea3d5abe3c5f72a354736095847528d659229bec8fd26f9450ea298f2f1d313c8659f9683168159ce47a94f9124a14fc787901d0dce2494a68965d1d9e537c83085052ce639acb435719895a58bc1bb94359e8e42d2787c92906be3c3cb4f51bb922246eca1a53d9a9a24e94b3d890d120e15442b888331f324f6488785050b865c6479087e7215a3d0c95086330bea21ac2f791429e1f0ae4894518b895a08529a8c30926a152ee2bb8e172975536670d8e1729b13e7e4068f9ea217442c4934e1f9c3e385c8c54f9b837a36347cd56339c36385cb1955839b1e361cac1565f8e2215b4b2f55b7835656da788c391034e3c428e0d1c11e1d3b9e7738f0ea38747048e14f139dce470a7d0cfa11e253c6e7d08f1aaca359448e657c5aca23222b2bd651190d3d8e7b196569e472ec479156539696594a9f6d3ed124959aeb358924aedf5dbc4925361a6c2249aa6bd4d7125541ce8398928af8720247de881f06914e26a7a9388a5b3554496c53e983424fa2b44d6891259521e3cd9486ad371e4cb4d52c98af64b22b13d627125557c670b95f0ab531c64ad455659c5a5592a9dc4b12a75545ea8b8926a923386ca4854dd9b16537283fcd9b1b2e41fa919ce1b246539361c5814f082e4d72a7bc19f29ed4256a388294a74b1e749d25765893e5d92ab5c42d2ad5534631f94d0acbb14ccb2e564bac9624b2ad2c7192b4938f671e9094aa934034aa45357871e4d5a98bc79f262d3bd68028ef49bef37346fb4e339c6639327e5c1551f955f060d5845b06160c24bac562f82aa58babdfc35924c1573617f95ccaeef06dcbbb53bd90124ef2879c927281e43ca7e8c92701f23f42bdec1b10102073abddc4f925054b7615982b906855d765618ac12eba4b729f6c20703fa503c9f65013903a5594b1b84f30e62404abdcc2ff06b24a72a17c551285d56d6ada9168af6f11d422e57b584b2457ab15c27f2c555ece0429030af631b1c9b852938a9e4a4ab74c0992dd152564109494af5f052c91f508d829a052474c51d9a3b24232af5c27306ba57ac4c895daac570534b1557ad8d8a5eae31e86ac9f3f0d7c7cf969eaf532e5c8d257a792520d7c89c80351e8e4d32bd2c9270d9659babd1d50b2de159fe4938e272cfd39de73b893aaf430bfc7784f218a7e23d437387c722c60bfc9a651a1a3423c82bcfc1b7044a42e2a16d42d12495e768ab89cd22455e6e2429768af3311d4a5e845caf2f20ccb6e5795925242c4214972caf27151c8b55791833e578a81fc639202159f6493903d2cfa40fa98ec47526395e3e25681bd253e3d1c1a1578da97a58a2bc5c7eb22d15e267f98f1eaf0f3c64b788ff2af0b09cc81d578382aa3d1abc0c30b061251d484f50e3844a06dc10c500192221c5c4199000aeff12b4bbf4ec79df23b1c871567b901a15c4b3d577f836e578abbed73d2e4d59666309658ae7b228c30a86172b925cf2bbdc925007a44eabbcd0291bc55db6953976caeef51d487f561782a2585ab5bc60f2d6d5dd686b8b96ac0f3becb0353ef920a) (ReplayFast.packedGroup 6 0x45aabaac8d321495c6624297bcafc306ac58e8f171ec62a5c78a91a9124a12b449794f92e7a5e04bf097191e1a594c5b9975516de2e1c86391b7237e2e8c7f691c11a2244d461493f51e1e56a27bac71b0e2a537aad4c8a3042a184c7d4889527b20e9423a845c9e1f1c3c6208c4d238a418e493870f12561b3c62087150e362224a388551196e2e8c86a8215191e4f641a194dd1f7a0ae4a3a8f9918aa3a8c27e8e9b29be17dcabd96ed18664734469954129a617ac7a151cd9a725cbc63d8fafa4d6266c7d75135895a249449794f92e7a5e04bf09719226a24bc25694f92e7a5e0449297e12e32249c2a8881d28e2222438d87150e1e24ac22091cd11a623948318e9b209617dc27e95410bd65e84b435135924e228c10a86132a0e4f8444a892b074a410c1399134ae3306ac10c881d0dde228cacf861302a24f647b88fa9112a0e94935845d090a40749878535208613c48909719216a3ef4a6c507593361172bf0c9250dde228ca7c87ff03565f8483a8f0f124e228ca7c976b27c224ac4c082732b52462a83ad0752b7224ac8c3976aab7353e44c082150c260544ad495b9260a3a8c82155a98c2656e49ec83a52086457c7519474afc3244437788a329f25f843fd8911043208a41108e0f2142207437788a329f255acacf86132b724f641d28fb908ba49b4b6883d1090a4074987853520865694ad494d7200a09cc1bb8f74afc341d437788a32b3e184cadc93d9074a410c936845d0a6a5f82be4c27329714c868ce9321279a5f245618ac120f2040c7579680af0324a4bc0960704f209fc84e56079252581c214972ca3cb47a48f28382af4b249c495957f251215f4bd25781ae7a5e0448991cd125147fe9158f48af4b249c49597a5205e47fca924e7d90925a6abb3c14b2ecd5e9e78591acaa3b034c06656b186923d3c22d8fbd2aea240495e57819252581c1ae803d29f224bc25697812d6206acb0384ad12520d7401e821504324f640aa951d243e020481280d101995476b0384ad125e5e0449593d904324284832973d2a3a234c472937d263154768e68928ad6306ac49589271072085410c918727b2184c85090652d62142cb138e6b247a1bd47a192eb203e39542a396c122d639a489d5605989a38566319656ae0f0bfcb86c3550689581e0d59606a7b30c241859758ac0f2494b03892f27b2541c4954df99e8e3d3a787c14b2315581eb9e9607122647344945673813e45027d7c2ff1f5d50ce4958501259618942fb94e2ac0f4f6449289292e7a24bca7c84ad2bc6086485082292c0e234c472937d1216241446494332b3d581e8e68928a86724ac309815102aa55d47a390b51f7a4af4b58850128e2563c39290118c4a18a49a685f70c724044a1953d9ae7a4f6448991cd12514f6625693d92c0e5cf4497838d2ce6234c472892708821b3c4948273124a53e410c8f0f2f4255ac10a861302a205547a38df9216a3ef49a484fd2d0e55d410f97c1298559ce69c8c2b163a3c5c7b191b7152e3c548d48441165a46b4b298b73237e581cbaa8b6f170e431c8e1892921b22e8c7f693f5239209cc9ec8925124e24bc68884ad2a0e31043678cb71252436461590d52f42323c63d96732e195f0623590deae1b5cbcabd970ca7b31104b038433087e5cf449794f91a2212b448889150ffe0e34492892727865d545568b2d125209cc54b90d52ed61b3c62093d918562c7478b8f63236e3c548d491ad2ca62dcc8df8b6f170e431c8e1892921b22e8c7f693f52392313463196511a722d94abd97c12ad649acb8396ed091e323c63d8e152fb230cc5bc907d2c09581e494973d095a581ca8e97a707465c62bd3c9132f4d547649484ad2c0e09cc1c6962f2e324d440a8951caf8f1c7c817875d2f8d5e9e219843f12525c640a889292c5e09cc9a897492e0d581e219843f2e7a12b44888915071a08641109706ac0b3124b8b97c523a2321464d8c97195e32ac76496052c0d5daebb58926ae5f31346319651239e5cbabb5d1ff251255fc9c1573dae7a53e4bb597a712561c3c3079726af4f5cf4256892f29f25e9cbb5860f21de5c9c42594710e2e572473e949d0a6e383273ec4ad125e5cf4bb58e7d2f4e53e4307972721de212cae486510a9e53e430797270e2e51c4ad790ef1096572475183a526a22124219843f2e825abc0d595052f9e5b4c4939525232a5b0cb6c8e9906c200c46f24e0d924e5efcaed4de59bca437ab61c1ab023e508cba296c2ae2700f41ae913cada7576c11096d2ae7b53e4bb595b72d5f184c8779727074a212ca38870f2b9224ac89acea326a251d2bb5c92f2ed644d44728847286d44d649794f92f4e24a401e976b226a24acb578e172e7a12b4b50854f2e25507e84e90b8ae27183c494956b06ba00f4a7c97272ea65c4ca3883a5227644f41a3941f245e38349068927281e06acbe75135af4e24a41ae803d085244d29b0c479011a0742b3ac46b281d5e564938e69254213fc882578192520d74bc0576baf4e5dac42397952b6d5dae0d5973d2f4e24a401e84ad06ba56dc911815102aa5daca3a93cb1e8e59d4be0573dae7a24bc9b0973d125e12b4ba597a72e7a24bc256860f125200f41ae9135201a46441d2827322520ae4219843f29f254a41a3968d124d5d2e495974b29f2489cb53574ba9f25d2ab57d6af2fa1)) (q (ReplayFast.packedGroup 6 0x24bca7686c5035a06c40d792ed1d3258cc0ad93770bea401473650f19e120d1440f86ef27724c3c7f19713081243c2bdfc437125e23d4495843b29da1b1431e916d2f7e56b418582ff2d8e3d4cb1f947104fa0fe490492ff241e5a442848501007e17e48bb8f43252e215442f93d52d3614dc96d563f925653b4362892f0c7a45b447a82ff2d8e3d4cb1f870f12555efe362892f0c7a45b4bdf835908f254f41a4937b28e23ef4be1563fac664bfc7de850121ee3f4abe1d28d2c655efe49788f52d8e1b14497863d22da23d44958f532f7e51c4be157bf8d8a24bc31e916d12560d0c1a28fbd2f7e58cc29b963ead8f14f4b6357c3ac664bfcbe195b8ad2b414c97593d4a8334c3ca0c8fe2a5bb1fac29893d4a9bb3a8ca2d94dd24115a8630786c52aea39ac28496a0a02b1dd480a57cf886e1c3c4954e6d9cda19dab99d63b2e795006a9e8293280157167de9632a0275cf4b1d8924acff3894b3f551b8d8a194c90092432ae958fe362892f0e164eac921864f0bee1894aba963e9d9332ac76452f784464bdaac5c92b124e1b2c41a958a9e1f055c7ed50c7a9fa3132bafd75f2a9d3cde2808f36ab6b1bdc92157dbadc65cf42568437125656ac21d97daa1e31b14377843b07f6228c307941b2e1e4e440bc516d8bea19fc8b655a9806244dc06a9260ac6724ac7a992b90a024bfaa76c1572b6d4b6e92192daa8030bfc4cc8faf280249240d881af07a253b2b3ac4712ce95e0e4da8678ab7314047e957db8e1a228c48a860f1136212442597db125d4c862fa8676af1714ecbc5572396f22d945968b1d152e3c548d697231249400e5619003158154e60a99538ae475c8c78c9320a86731044958c352fae312461490d92e2d391e723862aadc75b8cb9e4de5a13a087292fc92904fa497a7bac63d254219aa784c48511ca117278dcf1b1e113ade4368eb6a2db19e44da927ca8d351a4b765741958639a45605781903a5ab489084f11d355f86318863312755cf6b9e97e12f025d0445194f9125e12b435386ab22da4a4c7ba970b0d561a9c9499043285a212c42483a51eea23d43508915137e53e40d5926b1bca50cc35086a7137e53e422095b92aea17d4bc19633124d56e622081ab1d421a844df94f92b7256a4493830906163d1cb19947529b950ce49590632d565e0c49594332aea57c487887351fa545b6b9e97e10d421aac353869b2f025d0448a89bf114624bca7c8d11095a06ac8b6891503563ebc58e8f171ec646dc5b28b71237e1a8435586a70d3626fc37794f928e21c6c38a870f110a24ac620843f088210cc5968b352b6a56bc863871503562074b5695c91d4a17dc78795b32a3618b4493812d0bd638e480995c52d0d431e54c8f15235a594c5b68b87218e5ccca38870f125656bc0d58f0f20764e846c883a302a20d84be7974921bd5cce4938aad2e6655ec79191c125ba123cb4a8309061651d491881df043e04ac0e984712f814b76493855128e2323cad78441086610fc0d58faf18f62d9469c90d516f255d478c92dd06120c2ca3a821d071a5f3cb6c848508e204ac86f9745277256ec87b8f431f7a4dc296ed4712b5e32dcafa92dd1b7a30a462a836127ea472c83e972eab6b1c543778925103a5ab4ae485f72b66546c316812d0bd638e47a1892526ce5714ada516dae160e948b68de5232a06ac1d297cf0dde53e4b5597832aea56e44958fc51e864204184830b28ea42e47078dfd12560e94242885708c645dc480960725d937f686e95bb273245cc7a380fd023e37f4b61508188ba4204b585195924e15448ca81ab074a5f3cb8c93e91e9e517c7a3847102aa0a2c91895af043e437ab8cc55103560e9442495a906120c2ca3a821d08ea0c2c184846307a65a447a393051d425b628cac92b2f4a20e492a945d120211d48c1516d874a1bbc45194f9124a2074b56904309e2550c890874522da40148ca96ab2f0655d4878892b04e60ddc9cd5063924e154441c93732dc153762fc9690a85b249440e84f1285956a623a845cac0f27249e455b9ad5606acbe786ef087e10cc9d095b906120c2c7a394752d2217e41e986250c5a460c71c848508e23d0ca0790dd2c0d56e623a845cac0f56ec8b94de58dde228c40e96ad208613c489091952bd643c44955195a7c2249ab4ac6ef1b7a492c905836102564ee4b4a56d9ab5e5f3c231890107a619bcb4885f71d325b6474d803106c246546f2572fae5e469461955c5890a5712b9cd00505c63ddabf0c1ab163a3c5cbf084ad04325ce459a918721424f6410a861317465e04451973d125e4354a7c8d111ec646dcb0384ad27b208543099781114653e47b88fa9112a0e9423a845cac0f249c5568f0b235a594c5b991bf2c0e249c2a8821921424f6410a8ba3114653e4688881d2a0e4f844958c412b7256a4bdc92dd253a51c4b258c5506ba0d0ca6e8b6518523ef4a3a8b6d1e263e645c390c7239613f47f693f520c63fcc59f92fb02d65c64b43560795325ccc5b78b87218e3fb48e09607124e1544a7c88030ff61ffcbb5910912561414adc5607ac0e32dc10c90a127b208545d194710e361c5438795f5068624ac6208c8f18520ae4a6e93f518aa51d48e48ea3204a3dd474d81e72af617dcb768c332eaa4732b03cfa9112a0e9423a845c9e1f1c3c7b8892b27423d1a89ac53d0a92) (ReplayFast.packedGroup 6 0x20cc1a4580f849a0c9aa8fc81f2a3d6036806817ab01740bcb7055419c3255026e1d7131b865b62c04d47104e6377c494524d924a24a401e941724995dd678a91b3166a5ca45b7908f2eea3fcac03c3592971601623a838d08b94b56493837725a9395e36392e4a6db249c9b695169ca3394472b93d4afb7207c1ac9418a5c317b4970569ba7565a6aa75c77b29d5467e8cf97daafd70204bf558038496486298ac38b20524c52c00c689240546961778eb4a7530d8c9d4543d873a50f27c0c92f10663e02a74c6b30906022ca745623825605daaf6d24f1baa57b2800c8110f4a400276fc4271dbd4686112930304314b2614492c8aaf712ac9364ff39e2a46cc59a9729235a3fccabd8b65233e4684b1191a4afff106c9cf57fd882e4e7abfdcd931b2a365c82257f9924e24bcbf3855126e15fde7de837724dd5246ae494911d354aee497931325755fd635e917cafe74b4c3c28ee4afe303dc79f934104b644aabf7d02904b60f82bf6c12907d20eea9dec70d27795fae09581cea6830bcc9a057e98dee526ab3cc7912cf137666ec83b89bdb37b474c4e038762380c0e94dedae225ba2a0fc229283d3fd67fa8ded22315f9e480892e9bfb3d1c6fe57ab8d8e5eaabf2c83326e14aa6b8989249f973f348e7554986ba3d1ca5c5371a6e23e1a861c25b07b13b0e80c82eb2ab55bd60a79219031149eea938e989ceb39d4bc1927aa8675c5ca1996f51d865a048ce538b8d7a42b27f2cfe52d524e2abe8c8e91fa55a9eb8897b6a44f526ca17559d9956567499b5107a20e26e4882568da7fe45faa94c04d1fe95bdea5296f7195544a67de837728b946461ae834ca8af161ca2b533799f23e9c99b57d39fa63d0cbe9574b87660f829b5d36b25a547ae79d91eaada7080c0ff8e9cad5f0e74b685239835e48e2706c1310311473633889c30ce55d5680280592211409636390989c1f12ac707576b82be06bc09a96bcae3337ac79f54a9924e03dca544deb9bd637bc89556b182620fa46f156c39bd637bcaaa4dfd86ee0d0a707c16304525412ab6c847286d471e61f892b2396471c62a8c572ada31343bf93f5289a42065cb8f22aac31a3cab095fea32b0e944475605a7ea5812aa0c5f30bd655027bace250bde3dd2b97c8a30e1e5c2a83ec6a90d56223aba2d0791e3950b64928577285938c6780884b2086418e49386c720c5393e7278e3120855b6601e835d22755f0635e8676a463154433a55b992265312be1c8d511a2223a940cd952501573e4e995cea503364c6cb9280a5b7318cb2850918e1e4242b1fd1d91e3a58fa8bbd0c5185558fe86b919c9cdb1bbcb14520b882e482aabbd577111d405637787449e6f3cdc49556a1837e0862905c12b02f5463672d97a5a79a4332be7c377216943c61ae8344aa370d4c95354dd925220742788fa2a493428410c51e388ea06ac22e4ef592521c3c83957338dee589a7c0c551222d4986930943ea853183c48992350d664facbd655a99256310486c974cae1b3cc4b8656759e8618e485655b58d8a183c8645113906223fc3689112a6a30a149a852618dd24d9aaaec8991f52184475e4da7a6020852ad6d70f25bd5a564938aaf2e4540c620b812b09060f0aacbc81d2b2d3c962a286789f433e847924e478e2e2454449529592564a542808e46aa7315bca0b4ff7a22e27247fb50c98d664322987c9150b0a5e5a787d09d2ecd4e5e0d6864908b53cde7a98f36a0273a94904504b8d8a18f48b65243924e142c41c92432512412ca92573dae7a10e480954019c6a455a809d73d08025cf4809963b12495b8e47a96c6afb7435c8d25013895a5cf480997db125e5b8c377950328021fac86e93972a0624bc3f590dd086e24ac24786ef24b6518c14987eb1e1e4c3c9ea922f2a723d1c90491932062249c365850b2d294e5ea9e87eb27aa4d9c9179539068a4e5c7a35401ae7a5f6c80984ad280254f4247925b28c55006b9e84372fb6404ca818435086212b4787892f2dc61bbc21d94012b5a101c6d3922f034a54e47a3803126ee55749bb8031034a540c2478435086210dc787843b2c964b7c93095b506a60d8486e89272ab659d4ad480cf281e07ac1e49428aabb5574802922f12561b2c41c8f812e6603a406c90f7227e3f8c2c7858b0f9e16f2b99c92b10723e0437b92430e1e5ccaaaec9272aba035c07e9675068e07441b0955aaabb48bcb1d913ea4871b2c30492432a4a5572adac92b0e1e56d26d3d5ad2a061bbc874901d103a54e47a3803126ee0d1c89d80d71bf6369c77a91e323d156d649588390a165ccca4e95b51f015006b9e8437202612b4b71892b1e1e3f240db8f4eae6724ac36588390a1648f2bdfc5092a85404e80997db2dc65cf425697bf2e7a404cbed94ed0d8a10dc49596e30dde10ec256892f2e660d64a9e82ff011a11e4a00834928e2101492494dd03a24dec3298fbd2a3651fcb195733ae7a5b8cb99843712563f24a765733ae7a5b8cb999013095a43c420397cf08ea56b449794ed0d8a10dc49586ef08760fec451860f25465e947e2918d241643dc7de96a1257a53ec23181af1e8e00c49bb80d7227546367e2892b2e1e483c0bc8f4727223a849bb9005231a4bfc2fb9014a1e35cf420384ad2e7a10ecb7197db202610dc49594ed2e663ee4a7d83d10e1e0d0c8af8fbd21e2))) (q (q (ReplayFast.packedGroup 6 0x1a9434f815722c212c472694712f7a24b4497847304fa0a241488293125224ac8f88d9305fe42748c098791b1a560c946923b0ade249c1148049206222cc82595c4a3e30e2cbde892d082e47c42588e4d051224ac13e892905260a4435597bd125a24bcc3d847325460bfc8c098751bf6211cc3891e5284a3a6cac19012a3e311cc6e584b11c9a0a4c14897bd125a055c17f909d23e215bc49393c530f148ee4928359006e3cb27ecc35924f54f1603f8099228161e6149829130f248226e5d00b2e6d5d1e45588af25a561eec3d97bd125a12c4726815705220a4c18197470962393414982911b32364c49797bd125a055c8b086a50d3e08341148fc1124e42942b784730bf260d487a51f1925a24941ac808923e2372c9e2587b925e5ef449684b11c9a51c40ab91610d4a1a7cc3d85850ade1544492827d05120a44149830306b24a14494892b1fb248ecc1e985f2dea08341158229274643d2b7ac92b0aa24c4c7f7867530be0e2c21c96f520de401407486f521765e54ac3587b924e08a42588e4d02ae0a441499746a06344447b796f49fb353ec4eb8fd8adeb10e4c2f96f51b2e367481857bd925e5ef40ab84b11c9a1aac788950508ea08a449385810afa531414882931e8e61d2c3cc13521e95ef62588e4d02ae3c44095950508ea08a4493856f124a5ef490454b19e1e0a4ca58587784fa57d2c3ad09d20e961ce1ce9462a0df24ac8378fa4b0e30bfc75085810aee249c49295d705223c3a8f2cea30afa15cc49389252ece06f4c214dfb8b0a383c493516189625eba9d1c30b037e24941ac8ee101064a149d1917322c237ec8f250f59d3243d4b16523b924a48ec99c52e392561dec971586fa2c64d9c917913cb0db24bc7ca88fd28b961ae247838d28f54eee9dd8e9cb0d351d410a58678aa24dcab03c92f0a921fac47e87952c0e534ac32c8fd2ddd618e38f8e7ca0eb41d423056ef8f2a211cb775861871a5cde74e90292e6d617e2fc81390cdd617627a82a122ad616e802934a9cdb47ec736554390a23af42839542b0b30bfcc035857882e402a93dc9251e7e49ec74e4ecd925209f47665831925260c48ac5801808224a2910c92905064882bbad35f1d314d760a7935cad6f194cb5b5139aa4247ec89c4dd5806a3752ba0ce2b1c524e1cba089269fe711d40d591989f6f249c2b888331f6d497674d850524b93c5e7b18b1d1e2d5e06bc08928afb70d74bed4f4b9e9624b272ece5d125949169228928b06b60d449257f1afe224aa718c8491c61408e8118928a33f467c7f9554984e65522930c92d103a4982be9d7d3125959ee3c8967aaa2b194ca8a53f9834a4fe2c05cf0130153c167829774b0433c14c105433a86624aa7f2cfe512593cde7128f369eeb38b47ba53d993224f62be3c75b2f8d5e5e3c89796a6fb1e949be56cf91ea5b3aa5dce1b2975611e3249846b07b20bcc1e55439c2e550a74bce97300160261449808a9d753ac4944e759cde39d2701c3af1c054ef63c893bcadb35b644925025a04a249abb5c3a32ed55efe30697beae275c4c49252938f2e4a4abc5d78b12594b7696e892cad8f5b1c4965597ab2e24b2b71d6e3125956d631e95b4ab031b1cac057cd9c565f327e1cfc308b55e0ebc18676a20f441c49352c785164b1aab0c6932ac1549e1479526a7df238c9f7535187424d42b56c7972d5952763cb949c9f3736247cd5193a752464a76ecedd19456156254827d2e0d614e6ce8d992829418e8318e9ab0a300fc89e55bfab7e24b26eec3bf1bba05eac27c28505164c0c142930528ea3bf2c26c847304d4466a3a8dac9b53446c6d49118a15f04ac857584b925200ecc255009a0125fba857c429215d5f8ebf18928afcf06b4bf388cd08b5612e1709124ab2b237caca5849ae2249aa759c7ef105a3acac23c91327ad40b62418245205961161f0896707b9610e904953eb0831b3475d50a38726428a8adc77b22b560fe1ab834f254d60f67de95dcae6f092cbb455378256120ca9b960ab06707c4c19503187163a74814824b20613b7665294991db9411e49385050b02411a6eecdad1bb9485e496824d242d5e5633f9794a8df51bcb9b81052051561eac391f1205160ee7aa930101b60872c1bc4b1306d3ed6493837700b23ba2922c577248a13c47da4f8387164a9c7c1583989463ae2c1ac92d06b2020cc1a91732292372c9e857fd871612c414497fcb06f0a24b185643925622ccb215835925a0d64041917aa51f24a47a9870f21ce4a3ac19c08b039960c64d2911caa871c6c7809542a0473a7c81190e6a61f1e44987582f834a556c0e94e2fa5fe38bc94b582d914600f4494582ba21203fc2de582988365c52741ce831d124542bfbd7f7125d609e4519048aa1f11e40d5950ea82706ac23c9412b04b12bc488845ca883123ca20575792520b84bab5823afce23f422d57efafde3a727b0ce9d04923d82c10d7752dd9607e497882f1fc1529665694a4a84b1924a12581d9d3a3c9c12d95549b9b022c6e681d0b0370b94aad527b811245ca87dd0fb24f54b3604c92cc9d9704847655819810645cac0bc6bf0d9a42b27a5d0ad1e9540b6095902c9dcb0db476f57f3afe61e0c7724dc58c7e44b2a21c92d2886452a6e6c92d1b9a510c6e2581596da2e1c98f4dc59b9a37148a55813a8e21c5c7e758119f7a) (ReplayFast.packedGroup 6 0x5d86bb089289f0b52748178f849d2f1de43bb8e971ff2480a873d0e7125150d6b159434a027404c4954e83925624bc37a8e8322ea3f841869064a0271c3cb1954258aee15cca6f51e592561c3c95c534386ee5e3a794d4fb1e51439e7a990e7268561c648a9204a6ab24ac9aa88b31d02453aa42c791290937ee9e5835d068961be4968fe32a3e61bac3dcd9b1b3a365c2399860ab8b0e34a615031843e089c49c551b86c2546aaf6d13b282e57b27c2c92b10723e148f5586791661c844495389905e1bdc88a4e1b9c36249c36793891066619aba8c8b32ea148ee3678551275961e65c28b9aaa770bfc239935730e95ef61e683bea4e33efcb7952058e2e609aba6c92b187e4314ba64fc3836e3f0a84cc9270d9e4262b26d03d09fa16f2a70c8b329c1488635e86ac9baf375c6ed817aaa9b24ac12e954c9e5317e40f4942ea92b242435b9494a2ab38ec8aa57e5924e1b1c2a897e4aadb244cab655278aa220cc7af5477a8ee3c048644f338b261634810501b8d8e15449894fc1809644aa9ddc9131bbd3f0e2478fc2aa5324ac79384412a524eeabc9c53b2f255a5eb4b8928a1f724ac6209567239549e693c8926ab3304ac6d654058852265cac19404a73b04acb09558b9256142cac54f69903a3da2b2fc6172cbd499e4298ebd1f1e499a90ac92906d200f490a4ecdac16120c095808b1b5a372a765c653285d57f63f495fcaf6b08fcbda57938b7e1facbc950b7a9f623f42314dc58f2a1e64bdb55bd89e253caa33c03b28cd545ea358ddca927249c7de94932a2d3b063958ec0a1273a6c9d597bea03f407c8498e451d3d5d5e494824d2ead3e0e38b8ddeabab214cb3d4e8fa2ea3a3c8a94dd5925200d46ea90eb02f1402e8058dcb1b3649ea858c1231b225c4423a946a9b7f249c41c9024a9ab12acad557e78cf25f9c338512d871a4a9c1df4eb185fe484aa0ec795283a24b289ad2a11e8644d474f503ba8e21c5c387903b12554b26493855110661b1c2c2910e9db306ac76c549f8ca6527a7d2c5f70d8a4a84bc14ee582aa3f6a795c92f0dea45fa7fbcff7125d3b7687e8ea91db960ee85086c5042d61ce4978f430dea1e44c0f562d837a58b282dc4ab20b606dc2479872ab9b3e3ca1b505b8956055c82d84ab02ae3a842c085890aee249c492953d2b9a0a44c1d505ba0b615f42c38573124e2494a9e95cd05220a4cc1d505ba0b60e74255892f1e564584352869f0d523b947d2857b259224acc2a82ff1d6217dc89694d52f0604b40d5847903a6558428088b30c493ac6494892b1d6255ea7d2cee520b60e74255892f0d4a1aa435589251f4a36fc25589252f721614493828930b136fe74d892b0dee36fc49586f70dca4eac8bc9201061a55ea6dfcdbf216224a26dfd53d1b7e1c848fd95d49f4b44b4a6a812d2a1d3cdea7d88fd1f853b961ce84ab1e56055cc2b841708e6372c6cd8ee5073a11cc79584171b963aac82d84ab125e4584352869f0d5215bc2bd92c9124e615449582ff125222cc38795752c663d4c7de8ed3139253c497f829105263cdc1ab834f200a3e9484e8ee9045a08849858f832b7a04b40908dc524123e3c85b4ee5924a3b947658ecd2f724e742c28287051e249c84e927b043a0d94116822126163e0cacc8121061e4b3487d4ecd873a11cc79584171b963aac255892f22c21a9434f86a9125622cc38795752c663b347de95cca0b706ac82d89250aee15cc17f84ab1d7a3f0282dc4ab20b606dc24782ff2035416e1ce84ab125e1a9434f905b09563cac79997b92592549c2c3858920860e74255815730ae105c239939d1b963af41438d9b30ea49ec794830f25dd3cce1ce84ab125e4584352869f0d5224ac799892b11664882799c8b32aea3b34a9e82931e65416e49385850b0215f42a897b92a7a0d6414882ff04fa0a4c4959471213a608ca7889290a1650bc989905b0bee3d4cb264ecd873a11cc79584171b963aac49588b3125e15ec41787212c663b2a910c4ab24421a7c8b086a5125e1aa4495839d095651c47668d871d42362414198431252161c4179205035649c2766c69f22c21a9449786a92aea0e7479985870b12410a910d53d0b0e16248215271aaea58cc7118fc329f649c49104f33a8e212acae6985505220bfc7de8929213a58ccc11928d244351fc9b04ecb88e6105c4948369007a093476592211e65504e04694129e573cac492803706b2405a795c1570ade249c79582932c713cae7958ecd205a105c0ab8e99024236b27d2c4b105fe3e92766c4171d9a12c4964892b116615cc2bb86a90d565a4a758c5730aee3ac2795cf2b28e25ef2758d3ab27e23e3c75851f19ede4eb2795c57b09620c041a18fbd125e363479589291b1e4b244958ea922c21a9434f86a911663e948f8856f2a76249a8f8c8fd0e1e49c423995829f4b42747e05271a4e239c694692b8af7b15ec2588d8f213a24bc1ce8d8d1e5624a418092c9125615dc352869f0d525ef423c933f30ea23547c7912d0bee5e0c7ae8e710a921f443ea8fa4af7b24a475490b69f4b3d4c7d24eb18dee48ca85bc4b1259224ac8b088b3073a0c04c1186a50d3e1aa435584731f82484c99f95831d763f249f5848b24e24a349f788d72aa64ae441594f1216e4b4c1ab834f1d623d049538f6f2f7a5da2b49d0432d255ef618a9140a2c3)) (q (ReplayFast.packedGroup 6 0x6316bc495a12dda630e7f898b6a7a3452499a93d0b183249c55693c3235562fe8339728a5ef052c97b58bd925a23d48b14ec380b21892b3ac7e92fc259d280cce871d124472c0dd81b05de4062c0dd81b1d8562ee497883922fd62e6377880922b1457e495882f22bd62de5bc96feadcb1b143374f7383ee3dcaa05c3bf12fa0eeaaf4d5e91bb2502ac42cb8121015a6eb4d8e9aacdb59b4496558b924e1614ac54f0b9e165ca4b2995452f4d592ea558b352ca62c74bd355cf925a1bbc47a95cf2c9546e68dc9884a26f4d2c89b4ed5a9563b52b2bcc652cad5f1663297c4aca33194b2851c598c65f12a7ed4fd189d4fd69fa91c49e472e6479156ed97325bb278bcf1716e1467e78b8b72a36f3c5c8db4f639ec62dc28a5cf6316e53c7e7b191b6a95b52b478f4f19a95a3c628d4d4ad16dd3c5678a91a8a3673c548d94f0b9e1646a272ec3591cb9496e4c4925aa887510c8a557e5afca24baa3bc63d28ed3bf6a3a8efcace7361cb39589b895a626ac2dc27f30b53e963228fa4a4bb549492e4f059e0a467aaa0c6552a8148de91b892ea967105ca5956b9ad7224b2c55d8ab125d625e1449896b15309ccc5458a1b14224a2b3bc1532ced41be09a906ea7131e8c9c454a19b3252827b4cf691251549ea93892ea9270ddca49544791e2511ab16c39b2c5961ce7169872a83b1e94a0e53f9871a4fe2a19d433264d52ee70c94baa31f05248c755efa8e257bab23d647124d45ae2a4916aad171e84b45536fa6de24926c5cd8b2dc956261b39588a41b152c328920ca163362485857bf8e225efa949c6412525562eac58926a11f249c5579387211d62b6c5684ad2ece3c3c18492c2b16b3cf47e9549f92265404a4f58b38f5a4a1a8a7c92b1166453ac42d1bf31093b9e3879234b10b621477358b19166417ac57c60f2ea162b6019816104fe5632a55cf0b236561e65bc90d730f15e4e34097929d6f3dbc2e38fb69de318f4365856f309212bc9eb5849868e426c49757c1925a0bfc90b4e518f2a24ba7efc6c51fbd459613f9164a41f11ac10381d2a31f04d48c7516586b209e401e8f2cabdf53e42038fa8af670c04bd950a7924a429caf79172a46f1fac7298ff6accf38d4b33525ba4b64cfa717c4172482104299dc35d04fa0d1a8aad15526755e0625697b8a073090c81c58039b1e361cb8897eaaf3b5e7449452ef82420524977980302f539f624f83570691432ea4b8fbf219641e287ad24121e9450603f809b060206d48a051038926440aa54c927044a52a2bd8c9272a4a5ec2b5cc8f52d71497e8fd86ef24bd62ae2a888332229522e0d59182b033606449252218c7a1abc9105155a2aa45d28afc92b0e1a58ca8b5c53d0d021fac8b5574bae96457aad4d5a929165c5a81bc2910526103c81b827d12521bbc144892b07fa103c2058293052221e444584b32e2262ac784892f1e8e0c3473e8ea52f022424c5588eb051224ac13e8929121e222c44088790816244c14882932e2212cc24291831e120c344978e7d1e8e3a947178f8b0eea53ec3d98ff70d7a152491b874922c948de440888d20ae047c91b5781a2425e0401f920eaf035e0449251658e9a4592717c92f29f624a4377892b22b238bc3d98e9b0a9e3fdac55c27d12521bbc1fe840f10f2222cc55827d051224ac148829312265c44259840b110222344458e510d3a5f044978e7d12521dd43bd9711309253ec7788e292d4e3d1cbb5949b0a12415a778cf531e86371477857c188ea460a728c92f05220a4c48997111212243c13e8929051224ac207840b09663944b5384751e8e460c091914d29f617e424797c11d2e1fa475b4e51925e09f4494828912561dec148829312265c44259840b30923d4c7a184751b8a460c72894aab1574a5cc188925007e4e4a778ce511fed52aea7d8ff6a06f4c0481b511b92560b9c88d54898e42522417f94ab100936366c68d871e623bc2b1bc6b30a7e58da7ebc47909520e742335659ae2e5964b048fd6b1530d74a5c5217925a0da490b58a7925a1e5497c58a58d9e17dc85258a3924a020495456e59b1e090cb72568b8cb25a2ac50c81d29d5455e4739074a29745248a593a923f6455ac4fcffb125d5f0674b97c11f1560e624083573071627613e84a9082159de1d496769dfb4c0c77e8e98a06f12c410a536fa6de40dac4dc37705fe0d32b39d3032ce56266186879508b961f620b987cadab310449591c523965b549fa5897a8e209ccc138928b12b4c146d4589384923a72c48c2e73035623e0a59358a9e753cc494588d81f200dc06653159d564c528d0cee52341480e2859202a46323f4918588b86ba09ccaed4f6d82963db2c44c84720d1553649583772a99557e07b955eb10f055c7ed535592561c849aa5885b02a3fb298fd31f170a5a668808b78a26f24a49bb91372d322492c41d3a925394e2ebc186c927156206110821cb0ff10c421a8938b0fb0e4c736585da3f661726ebc1251bae074aa50cd931b365282ac3cea52b915a3eb478f18af2b1ac435b893aa1770c4c18881cea0df17e43628624ab1312842169588a44b24b41839224a4730e8c91c573583160494b9a51c988ea0e3423151c5a38a4724b048c4ca74717dc91351ad9e2a46b2923c92b0a161b3c923923cadeb1544901c8390b793fe67a08fb89eeb1acc29f88f51ee9) (q (ReplayFast.packedGroup 6 0x45e641c856f1f6219243598e5711fa15443639515251a5bd43d588510dee1c7c74f87e31d0e45e275dc6c91d754d2e25694771d4e63a2b15d453095a0bfc4978355302215bcc74814b2c5609fc9a5900520493c9ea4e89151e4e59eab7ac4ff0b825bd2915c1bd231d62165bc90d7310964ae49588b325fd3cb620f91a49f7f525c7df98609e5f3c64bd45147a10258127ecd1fb077548ce9198e9aac0b30a4494892b187e4314b0250738d8e15bc7ba910b20e55d36619974ca1a33dd483957c58dda4142b04d4fb2b85403e424900ea38b4714b0497c4ac1b2494494803d08525834139835d21a136666cd8d991b263f64492589f9586176c56058a192522074c508f50ac1f0e8cb0758078c1e22ccb934fab8c1e3eaab62c2792d8948466c798e89c6f30fc49590c71c6d5b1601e842904865b12c88c4ad32215dd69829774b227183cbd6560d924a0d7401e84292bd9628e5c7868f171936766ce8d9b2acd54a67118e252a9d486e7158e2d2a9d36566c98d952acd64164968f43324938de70a917731a9500672888fd257562e6c5c89289c7738eca004f5b83563d6a71ace3b1c6a448a8ffc6f31d3e511e73a96ceb197242448797f2b113244cc444e71a03639c2792c6811e494abea728d39255d4056451880920293d6e8028f5b3196511c4948925247224ac13991feb1972494a23892931963d6c71b803d06ba401449799051d4a47fc91193ca9c6f5d9c4934f5b9eb638dc497976725913d6e7ad9767124d3d6e49798cb293a2494a238929007a24547ad87210a0e6414b2d904331e2403490d81c92e253d6e49598cb288e24a47ad814b1256249401e835d258e09cca9498a3243d54a6c118f47067a583ca944f5b8aa21b1c31e88330f2262ac95d93ff071a3d6aa94d4172a5154bea978926a42b24a401e8369049a48544c1960cb197632cbb38926b197632c4969447125213fc4959913319613fc27b9447200a24bc49492111256601c49658cbb1965d9c49358cba88e2494496892f12520934239838d06d200f490a918f2c1a260c49589a9319618f43638551216e4a4480d8e9f0dea3d7c8b38303313e451ab2dc439073a596ac03c2ff124a09ccc03858528a60da431e92c7007a3cbc7968f371d4a406ca2c97e4b1c738ecc715447925e24941c69447271657dcc95922b10962124c95892f288e463c7a38ea123d65d9c493522b861a5b8c1c69005231e3d1c963922b12565cbc71c94f92d9e21c48608e6eb25724bca2398052717244c42394c0a88f0e3431e892f124a24b417f95f706b24df494e8fc9125539be737886d10d619fc37788f50c7a39d435e86c920e23f8ca23938ab24b14dc3cb93d4afeb50ec9de4e3991461c3c7a9970b115622bc3af87631fc21f943f48f431c6e38e471a9015103641c496986af2fe96416c319904acb7053cb2d522b852648aa797c925007a0e8c0a58f2f324d56c61c695b1324964a679e85491e81649ebb9921eb24b10e420a989cb2472454b3d58a1b142648637193f0b23f3d1c9fc5911871a6442c8ec8e90f2a1f1ac8dc8113105511e4849446acb3596464258bf966a62fac8cc1ad0c9257dac8bd2d32f0557a60db95e8b18f24a413982e1318d645635186a7111d644e13984ad2f4157a6111821c9e4f191430a90c8a1470a2425490a29bb324b42398429049a0d548a3990b04e6376479395e900760ac26ddc92706ee36ec98253bb8e1e4eeac88c2ff08e6530a6c7cd911b1e4f2cb864dbb9b764442be8c92d0f2a5f42c87c8a3208622426e3cdc71b955ac6b5897eeb21b48e47a3537d91ce4df2c85c24d08e6371ac84c92d06d2020c8bd5907a18e4ed2c6acc3331a9641628391eab207632c7a4559d992e5672c80d7092f116356a7e98d4a28f24b41268473228d45ee496824d08e645eac7fc6b5299548063859200a8cb5194a445395874a184c206888e9ef310a48068f791251490674c92412729603e241980eb1df53e421b98eeb1fb403420b9048aa8b592caa25189ac964622c7dce5111ad46265968aad124a2a5c9e191ab2311595e17f83552f914ed670a93b52cad63e67f895a0b1ef2d94c6258f58f223f4ac79c48b090e24e2ad4d5a92fc54fde04693f6afa35f444965415ac965c24aa29497282963c630a8890b1df183c44758edb0f22d94c0a58eb890a41d2761d0051d8563a6b888faea14f48bc2d090a6b1a712b4c6958e7a41238bac72d1fb22b14ac699b92b11d8d422e61a908ab1c738d488e5155925645544975629882e58a2c70c3d913360f72c6fc92710661614a97c6c72a5d6376b6687f32ebd636e78c96ff292e43328abc48522ad63660d496e8a4031b94900548d903a5a22ad1c4171b5943c613e90f0a3135c245a08b3f124e2ab48c49544acb7106cc4e554faa9e596c49490d91255559eab395a32919594696d96092ca1635e58e8f14b18f0d74c63564b965a592ac6ace152cae5826b048c489e073c0c4c3912a9fa3249c1bb8fd0a99b53344935545963a46a28e6c6750c364732b29cebd246955364958d911b1e4c14aa6580189ea600278acf152e52594caa291acb17724bc2a898bab1a708a410958d1839644f291fd3e5247d3d868038f60b19f5bfcbd458cd924e44f4066856f0b8e591ac65c4ad04fe3d1c9fc5155905e4552c64c489091a4efac63c0392249) (ReplayFast.packedGroup 6 0x24b41c682ff24d93b5676a9728abb312b4aec91571eea24bc9c588f52e1e51c4c66892906ba516449795d92e1e6334494915712564344b12958f0ade62b4b2358cda8e2573c38b953cae1f57648ab8f75125e4e2c47a970f12520d74c66827328b16336b878929007a0d74aec9157125e24acb1290d10d8e15442b798ad2c8e0234c665459a8b2249c363962b1e4e4a741a387992926542c81e50d1a2ae24bcaec892b2c4a24a4c568926ae1f57648ab892f2b9e5c3cae782ff11464e2cb1290d1256a09fc13c98e8ae1f24acada97b8abb3495425695d9125e5c3c2a8977d1252455c987949d286a18f437788a3315e110496388f51eb64edcb71871b2b92410c75285ed2b663d1c43485f92c020d0c1f58fbd2d1a6382b71c929261e0d64b7193a90aa21b1ca4e863d0dde228c47a94f324ee4564bed89d30f264fec8288fbd21364dcc7248e4f25c25c948368868afb7154436386ef11465f6c80d86ef11464374bed87cb0f9a5c949b99490abb312b4aec970f2efa24a44979157261e5274a1a98af258e3d6ca9e83452b0e15443638929261e527431e88a3068e0d14b7198491f7a1e647a38581220e3a948f590431c8a47fca485587ab0e3d1ab87c927095a4edaaecc92f276e2644c57943522ae5df449486ef114657643c888090e2e5c3c80b53b7b15e50d49db98af22ae5df4494892f29624b1c48a97f52a9a3c3a9dbc377258e0d0c91c8f46a86b455c497863d2efa24a437788a3315e23d4a3894350c2a185c79d93b7293a4c3c3639043288e5f6c25692c7253a48e47a353b7895a249cc578285258e3c3a80bc9290dde23d480b92df203950d6497977d286a455cc5793b7125251c437788a311ea4ea41ac8339066e49dc8ac98d10cfe4a84bed8f431d161e4c828865f0cc621a442598cb2f5563462a886c70c7a5e0cb008674a76f50d4bbe8929125e455c98798af258e12b494e92391e8d58061c69601076a4deaa1ac4ad124e62bc14292c71e1d5df6bbe94350b0a1b1c497855110665b64c1584ad1eb550d625698af04e64b1c91c8f48aefb62bc49384ad28b309cc1ae92c729720c2478758afb15e455c49794b11256618c47a9459293a1b1c2a888391e025df4a2c9157125e24acc31835d007a5c4cb6c9435276e63440e084ad125e20e48ab938b30c63d6cb239075220e54943cc85cd0ba65c94ab88e9eaefb24a445186ef0e1e5df4448990f115e22ac42585810a0e5eacc05922130561ad401f913f23ee42b489d922f27524142a1ac6c72db224bc41c855101fe037c2568f5b0b7a1614a928ea528695166b558926afeb618cbfa945710965162c57c92f125662bc41c85510d8e455ca4e863d096a3d6c4df986311ea397c497892b315e20e425a863d1eb624248ab986311ea0d7401e9025122a62b2812d025220e1a5ca9285ed2e4a44ec96f8e690baa5d1c3354e5f9252228c3878e5f096a5d9a72fd025220e418c34b8e450bda397c8a95747ae8e3a0ac57c4b5124e5d9e0d59766a2af455cada98af22ae3aec2c2892f10665ae4963814b095a3d6c84c954d283d62be8ab94b1122a62ba75dd6b9258e249c75d954d095a3c3a75dd15729622454c5756b9a962455c48a98af125551663908915114663c4a2c9068a777142c6df5157a2ae24b425697b8a2af12b492a9157125224ac49794b1125a0bfc1ac863d06924ad47de827904fe4eecb5c9157315a24a2b5cc9270d8e1544b5c956d11fa3aec8bc87ad0f5619d47ad8f010d0619f488398892ef617549ed56b9925224b417f92b504fe09e4c7453bb925a0bfc24288e730e9455e8ab94b1125624bc49693bb1bf706ac7d753bba77655b430a86171f1d455e49682ff0356455a883c9270aa2441a8a8c717321d5eaea9297aaa2a724ac41c884b2e4a3a7c37686f510d23a2c8a989cf22a15d364948c292e99642649682ff321237ea95cd2e32571397e493853d0a8e19ac72f9106a2a724ac41c9152a96353dc25490a329615b8e3f5853d2dc65ae43cc9882a96324bc49594b11c1e5aac4938839293a1b1c2a888f50c7a497cb2d892911461c3c8398f5b220a391479289270d8e18f449785ef1cea38c44344f259eca4a442e48f2529f623fc47c85f9287a4ffc8a98e8f1f1641c4c7f4e0f925e24b47079859124e1b1c2a882890c7a5ee441985852cf65d547ad937d271e4d2ac2cc28930b155eea38870d0689383e707892b125a0e74b2d89290e1e228c82d82ff125e249c41c86c70c7a36fca9796bf1eb616fc2ca92b31cae55eaa58d0a3122a12cc497892b2962249cb1b891309662454a9f8293052263a2b1bc92d2c8e15bc7ad963706ba09f425995b1068958de9c5892912561c3c1ce892d1252249c36384b30c7a24bc45196371cea221cb6756379256249c41c85510d8e24b48838e45125218f494894fb1eca5b8c3cc8fb89c8b3914b1b52919252249c2a8892b10724a447f78f652c6f4b1494b5647925a23d449386c7125e154441c8dbf2a5e591c7ad858f0b2a16647ba96371e865f12b70c927125636fc2be88390aa2441c363863d25223fbc7b29153258a174c37b96e122e63a940419842a96312cca5890371c9952c62598915125a54fc14894b0a1a34344b4b859522d5645e31e9916a8b3185ca2c52a383565d9aa2cd45925463a6a8dac8f9236959ee49385852049)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x51d41c68ddca23324b4241892b1252560c38788b3205a06b4bac8215048a184c9f1959aaaef12c481681ad212d5016a0290aeac1b06ac496848305fe41d28f2c27d2f4140b6816892d090648b2793c2ff27f140b68168f27125a0e2c20b819f02ae3b32769d5832eb140b6793902d12593a5e74b9782a05b24a4241838b082e41fc816812b02ae05dc7668ddd26023aac0458da1039a0814258983b125e24ac38788b31f8a3b4cbc185f523c93c9e793892b12521c3c459892d0906249409595832c1a183cbdf86c5122648d48ca88931ef255dcb2993eb2652401c12286ad223251d4b1197371d9a59c4c008eab011653a4a03820d26023d4c6fb8dc11b3e6174a218fd50b3e5434906560d925624a449684832b061c3c45984ad2f19585625699089e4f24b417f84ad321146365bc8b812b424634c62578d83563e34bac861302aa4f8c122978c9f6b249c1148fb4a017585c9e558dd807e5a5aa4ccfb127c23af295cc92b10724ae2881c375094e440aa42c575290947c62bc9484a31f463c30f862123e24b528c7c61f247543b69c197969f3734447cd54ffabce342c77c91d1294e466c67794ff19f643b28bec6c322f94e9e67691d11d92475c9d34eed9dda3a7aa10cd111df14a9695292c51c7638f4a10574b84ba5d2a709ce1306e254b28d8d1b1231d4b8e67c8c8f320e4b44a728efb190a325c971559dab3a3b1a971d4a72bf23e9c9715323a3c2529c99154a586520cac49c57e3985224a4bf18c85192e46f4a728efb23b6478478d91af1df2342cafc94a7294a3294a4c98dd23d94b8e8ed8f9aa64757e49915257a4ae3b6292cc6c924b1495e92a925725c624bc805930f12520d7441985850c7a1b1c2a8814b1e4e10a401e96152c1a5b6492695ed125660ac1a0833f27963abc27f8db7071a4a84c11947ca74f33b467c8fa7274d402e4938229029606ac85c4f6188523d8292bc38d25c624b492b900b125e54ec3d283590c92110447e86c70aa24a0417f985f31563e049ff8fad25e554ee496900b258e12b4a9d528182964a02805c92b201624b4971892f24ae20cc2c28915291211cc3638551271251da805d00b24a2569c4965251925e4b8c496835924a14e268c09388a4a34944964500b9256402c49695d930ae24b41ac95d930f649ec9dd500b9256402c9ddd2e324ae16149dd892ea01724ac496847325c624b41ac95d9122a402c806860f30cd383690c8e0d1d39495e4938229029606ac85c5729a35e3e828c7d1af1e353b568338ed49f5b24b4044832f1f594abe8e792d123364aba7cdd1e12647342c9918f1aa74f51249d353239df246ba70dccef1c3545de61f892b239645dc9fa51dd9ebe3a7a992c6f726493c1e6558f06a9ff53fc8ee523fa9fe33faa24d44923b9386ea248cfea37b327465851d39936474a78fcf1f237946de8db91bca37f3c7c8df581ba36e46fa8f0cd3923c146c669c91b0a35f34e48d7510da45e4432c50d8a112495006a00892eae3f3624b8f57739b0e5dcaa32c57b28c959d63f29674a2cb4594492590bb21624b2c92d9251259405638b9014a6fb190c9be4f79882e3de29fbd3f712595236a46892cb1236244c0d4e199c2e386470d55419c4255028c4d189124d52b68d494acb0731064c1c5677835e59da9c4d389125d58b60a8962cb0e7389cc3954bb8e4a52ea6dec4b51b79641ec838e36a3533c548d452e3895a4b8c184830b247e4c8a971d3f9264712b499192c725c64c8c9638f9b08a2463c7a34f9b9f3624bc31e94fb20364c8cbdc921d12525ca4c4192571e554b8e971922b1e8d4b8ebdc921d12523e6cb94892f31064b8c1c68fb8a5c718f472b9257a93a244cadc94c12fa2160427b84ef0e36495a795c1ab30094c8e90e8929125e3e6cb94892b26464874494892b0e1e24bc7cd88390aa21b1c31e972929f63d0480d917f1e564b8c34192a1115e22ac3af92a325214c8e991870f10721544363863d293a56e4a0086170b02141c9415291925224ac38788390aa24a4493f9104a64706ac8e456f58d8e15bcb7a4fdd9a163be46778fdd266e4c8a908c27f24213e6e25692a3124d5ac622096b0a6bb105c904935cb21306acc025729ae5224a4256990902463e6ab94d7292f0224b2b94c4ad2e514b8e9718e70ae534954496835905fe5ca41a48fbd071a11cc497937b323224ac38797670ade1b1c80d96f5251a39c43118f64aecf5d9c4935729abb20e34496991930f624ac387847305fe0d64497937b2e52393492d983d2cb6103cc2b92ef124e1b1c80d928d2dc2220c6fd56e1924e1b1c946901b0aa20d6449582ff307a105c38796e109fe5914af68e9f10ea1d7c01f901922cd5ca692a97289bf74b8c8f252ef882e0d646cc8f3f25de60649045729abb20e344968473125e0bfc9bd991930f624ac38797290c2a185c6fd8f8f2e1e1b1c41c85510cea1a148c2915730da1bdc88a5729abb20e344968473125e0bfc9bd991930f624ac387972906b24e2cb8786c70aa219d43429185293e455c34c92e923e65afaa4fc92d30f60e3423982ff06b2527c0a5922b20d24a048068dc72bda0914c1a973eb0db24bc2a886c70c2e18547c7952530d937ee6fd892cae1f5d9c493538b925a11cc17f81ab20e9455e497892b10721b1c946901b06b249ec7548e710c463d92b94c913096a) (ReplayFast.packedGroup 6 0x30ac8e18b6d1702471c7e6956b196e344486a8c3f1866312471b91d1035630fc971971708ea04ac8e4919918aa315ca47905d28d641340fc98f2a15f2d9454b98d716da2e048d98f63302a24948408f2324e25a3a96bc60f11665efc96b5761af1a5f52923c60f125622cc2b788392afe491ac73c927155a4f0cb475147af1a451c254839308ea577c0d5846320ea0f141e68309061659dcc735147925e5e34816892b152e24946889625196e451c256978d124a24ac497902d2c4a5d84a835147925220743878fc5095a0e346478cf916ca635c5b697d516f22e047d391b31ec660548df8c29238630fc4958929218a472c86a8ced03563ebc6e2931d18f648bc7e69565255e51348a357619b160e3423a990929160c2c1c68475025655aca0583cd28ea58b4a8293cb2d664c2ac61d08131863c8abc6c92512565e34bb0902d0c1e22cc28086c50c5218ec7548913215e04ac7bc817b02ae0844744812b08ea3b9ca358929071a3d82bb0d78d205a42bc492978d205a3a24bb050af9226194cc32892e9d1324ac307891311664fac7bc812b0ca61b14356885310a20e9449796072d5a11d475e9093205e0ee428496a52be224a48fd85a30b36415c74490af20a9361ea3a9402aec324944959761124a5e3436289130c1e24ac459902d1b0e5a2cabf90b302563de40ab81772b46602a6c3c9252f1a194c36289130c1e24ac459902d1b0e24bcb0387952d5a23f4c2095751d3e4a2c46b8f430dea3ce446d88e11fee3dbca71871f257d538e495882b0d8a183c45994e3200a14243ab91111d36226c2fb95691d2639dcbc154e38d8a183c49588b30c4a18a42fb94e327e23a54bca86acaec3541c497580bb002602aad1c1772b460e2c753847528060ee4bb089289b0f0e3423a84ad29865564c8fc38d095a4fa4c8f8d872eed5e36bc68f9527ba12d4492902d120a242c8d594c70c2606ac10a54c79256140471288b311ca531ca3887251de624bc0d5821921424f6480854c7925622cc49781ab298e4a627cacf95124e40b4492968b2c9d3e569ee84b5124a24ac8169791116646ac472978d125e1e54a8598630356085410c86132142581c74f95751f2a39aa9b2d3651251425e4938e9f0a8e531c7cc53dda35640b449594d5108e24bcc3284ad0cb219549ee96b4a35712b48d551f18e4247c28d5c925205a46acb45964ea7fb0e349f4991eac9f24ac459957f205e1b3c49796072c9d46ae5d18b65152e635c5b68b2d124a249c557979116f22e048d593fd124e5e445578cb7212e34446768a9723662d947b198d7174646e4c0a8fed22ee5e3463d8fcd205a30fc71b9723186a3124ad48c85125e323c86a91d3192e5f748cd8ec92b3946ae8d5918ca7fb24ac84b88b3205a24943cd880d0e4206acacf931d071a3fcc30993e727fa3afc4628ec4a3e320bc7be91f11d79500ea019301281146ae8d595a124e3627c938559d99da3e9ca248cf92bce342c647959ca12f0e2c258902d125624940ab9097082e04acc1d81a9034e56640bb9209082258ecbb0892904865cc46d35761a3f6600409584171166207438782a122425d84a75887b2ce211d498a8e9ea4c33d0c930578da05a24ac49294d52f1a55dc49789110e4220bcc319751290a3b3a6c6d2fb2a9d55deabb84ad12565354bc68847205a22cc4928d8d1252417c40e8613042e3f6c10a90a1035a4eaaabbc92b124a541c497578d895a24ac241922d12521c3cac188b32f1940b6816892b2aee22ccb06860f2ea624b4976926d095a48469089706a4db24ac459860f05fe24a4387838d2e4e12bc9365577925a4bb425581ab08f20bfc83a52eda05a4bb4b06892d1256244cc038fc928e2183c459975323ca24a2901c56f0d96480a8f2c4ad2e0d5dce54b89252ee65bfa976c9252c1a4bb48f24f2fa1024f3484852ed8ca61b140ab892b125e20bc3d2950711fa12a488087210c1e22cc97692992aea4b0474f520196ca2a5cc6b8b6d170224949008e291c56396c797520196ca635c5b68b81165a46b486698db24013cbe83c8f2ea4033c1493897a8a12342047918e5b219a5bfa8f2c4b123c9480e2a385bf24055dce97d8f1931b638ac83c57a596ca2cb4bd497a51e094796b06902d125a24ac8f28fc912515836b06892d035612b47d7560dac1a40b449587211166211c48894d5111e184cacf5311b1e63f5ab06c92f12562494b069507125a12b46c6cd8d262209e410c975921ca0c0407190b49b1b0d541a38d8d068a0bf4bac930128ea069cbb980e5042d587e495961f124d491e81792469f2b14247ca560d925240b4495960d1166228c38790911f5212d43098fdb2c1a40b4492892b12521c3c45188b31f52184c84884b5042a06b4c1d9201134a4eaa900c92b125222cc84884b50e1e228c7d48613307608540d68929125622cc38788a31f521844305892f1f2e4804abb892b12521c3c45192b31f8a24ba9d5c9290e1e228c4598fa90c22182c4978f9724024a3cabbcecf0bea516a7cbce2b1c4624bc47e8f8f0a924bb44e48f96ac1b12c4ad5502da05a12b4b06502d925a40b4241922ca05b249481695770cba24a449597bf0cb64eacb2981ad125a0e2c20b81571d9955de4968483245a40b40d6892d090624ac494957711661c3c095958328d6446425a86592aba4034acd82450496)) (q (ReplayFast.packedGroup 6 0x40143175675acea18a2b35c925103a14ec2df966aa94304ac0cf848326ae42bcac194a11cb2613c77e81ed31224e3481a902904b6092c1db9133083e5292857c48326ae42bac83d907319e3852857d58328e9480e0d58fae9f9f0ddc7e755c7869e0d32a8bc371068d577e1c996292bbe37cc20b812b08ea06ac0ab9516a7fb400449751298ade194c8948342a8135024bfe978ca81350249fe81ab300a0c2c1849758a8134ff4a0482ff32115026492892f28121b149fe84751a2233b45b28a9731ae2db48d98f63302a46fc4968c7b21aa2074ae38925281224b449790d518f64ff423a8d112f1a2a5c8d98b651ec6635cc0a91bf2faa323c5bc9203261e24540d59625155e41d48e48c41215e0c2418591c12daa3f3477b81ab28e53bde614838d18f611d4bb9812b31aa30cc0e7946b25a2312477b93a7012e325c76b8c852e2e3674ab3932d2fd9480e9fe94092f1a32dc0d591c928e630a490155c7924e541c2b7930f18823e9cbea838d2cfe32dc6478b791702639c67c8f2323825b547e692af320e5ea4c51944d03563d0c3748dc52b8e45a2901ca9723662d947b198d7302a46fc8e193fd071a24bc4968dc516da2494a0497d516f22e046478fa719f2207486a8c7b0c1e34446768b2d163a46b479793f51f9a4abcc6a9773319e3854ae8931d188248bc45992032dea55bc939547384e60e341bb847502564aaca05829d07960f1416c804b28d63d82a04d4092f194ff6497978d124a4ff4a3989271bce451c4969357071a06ac241984b27c23e3c095958330f64c74a3594751bba48bc8068e1f1d7a572482489132315451e49793fd28e6249cc2589251bce4f847c790010aa21b3cbc6881d2d16451c74d95c91d4e1b8c23a81ab071a4c7491792a50256361cbbc8db925394a9695282ff06324a72952d01d22d2231c3e492a52801379ea04978cb0971954c525409925209cc1c681ab08ea04ac7f984292ad6491ca059731281200ecc2583e302a205d41a890bf1bce63caa39c92528e624b49fe9749125e5014bc6935712220e340d584751fe6560cbac94750c1e194c36296b71d9a1a5485e94b2a8e7323ca02838d035611d4bc6931d28e604ac1c6847504e64eccbbc94b8a8e730a4a3995831d620c6418d989b2ed24c141e6962ca8e724944979749280a51cc62093fd20025dcc6198c4921aa5e3454b91b316ca3d8cc6b9815237e2de455790af23825b548639651239e06ac98e922f25ae2c7467c8fa71a2233b463d98d525a2475c8ed95fd2d6e2e8cb4a9433290232148f791ed1d923c1caf38fdcabfb236cafe54739efa1c5c48897df23e251ca923c38d035611d40959246a80b24a44979749071a24940d58475280a04ac214892d28d650247b086131d7e5feaba4d78d06ee0e340d5847502564c74ba48a9723662d947b198d7302a46fc5b693fd16f22e045968b1d235a3cbc8e089252f1a3d3461493f503564c74917812b08ea51ac7f99559191e32dc4978d1119da43543ca957d103a31ecab28fcd239e466cbc3881d0f2a06ac45997df0e1e5a04acf861302a24f9c9ec971d2c623b1498288c3118a3a8c997578798825744bc38b65152e46cc7b198d7302a2db49fe8b7917022cb458e91ad1e5e574467691bf23824fd47e691cf2336249449788fd1a225e34329947f2ebe433470a96ff25a25394ace8c852e2e312461997732f5215bc93a944caf0f2e8c8c693b518664b4462494e52b3a5e1c6425749925a0bfc7e78eb126ae560c94e828b091651d41a783152e92381ab40c70f2d5a5efcb294f4d86ee4ecc85a5559af1a0ddc23a8929216a55641858d86a76711d4aac830b1b0f04ac2148d86ad6f1c5c40887a5122215ecb5b93b31e9a201285ec3a528ea23f4bc186750bf2153cb8f90bd1d79520659694809e9b1ac435b8f4c9d7f2444459872123e23afa9dace15276a36746ca96812b4155f6095837709063f3cac1935705164c14980957d21760c6494e508989063f3cac1935705164c04bac53fda7fa5e32bbcc29f05460ee2c73ca9731ce249296bcb2d152e2c748d692d6a7fb067c0958475071a4ff47f9848f28d60a2c0aa9505271a0764bbc58c1952e6304492522d890648b29d9c60f113e22b4723518d96ca635c5b68b2d163a46b48c65787ae2e50cc6ce9786aca34b6cb2890d92765633e5b28d9d1b2a486cb4096f1319d5206b668d9d1b2a486cb78968129024222923d46b1ec152065618ac1292e5204baf577396ca2abc5bc8b2d152e2c748d692d7124e635c5b68b81124a5ea4bb98e5b313e5e928a3d3e1262e3a6abc6c4ad2f195aa6b548e9eaf1b40b4bc681ab32120c241859758a05b2494495902d228e491cbc6892f2faa5a4eb5686c512522074bdf88b30c1e618c76d96932936424c484890f0bee3a5abb9cb65163a2cb454b91ad2ee6635c5b68b812f524f349005247af1a2494495892f205a5894ab5924704fa106c1ce84a92a0e06acb5781572d666204c3f989ca48f12b4492892f205a5ab49238aaf2ec2484454b8b79165a471c58e91aca38f24ac0d58b65152e635c5b68b81124a541c23a812b28d64b5cbd48e5b219a2c745b28b2d152e2494782989f24014b5e58e9772a4235e34492892f1256541c8a3902d2c4a5d84b569247155e2de4857921118f62a5c8d98b651ec6635cc0a91bf25ae) (ReplayFast.packedGroup 6 0x211c17f8929114661c430798270d8a625c7e796353236604c49386ad125e3ef4a4985511cae164447e938120793f5eb3e8faf0ca60bfc4949409114624947eb94fb125e44a4495870f221659f4492892922525aac816510b924e442c2b7855110725bd4363901b2566443c2c9928ea2530a241ce892f05fe3f5ca7d8faf0d8a4e7c209912902ae60e417f98812b8e4c42894c9270aa24f84800984b1f1e44a2774c92d0fd63ba2bc4cb652f12310461498f728664ed46198c8523a6325c8de932319465f8c87e98a32339396ebd48e5b2f494cce3479332a91b24b4728948c9e2b2cb454b91b316ca62447b18b1d1e2a60548e18c411256323c557892516f249c4bb993f5186663547e68c4923a64b8cb8b8d9d2a52486c9f996f120064ec2b3ed67d27b26422adec929103a21244258e9b2b9256f2b3ec92928122494b3e8f8d029642bcbc6567d925a3944a46922f263938d67138e352cf93b56492892727862ab454b8b6d1daa4622937c927106649bab79d6f3125d4e0649486eb2702448a774c53b20a14c8ea7291d11df6476c9915261a4c224b2a04d4091dd2362c214812b08ea052ca015893825611d4a3598932555519648a94649b2b3654b6994ae9b1f24bc0ae8161090609346c78f3106aa4f9487280852c394c9649788390f564c92872c92f06aa3cc487294f11ede534a774cee928122494a18988f230e57a449789292cbe5f541c681ab2fd157a6c47892d05fe5852bf4c5512dea20e43638475095a371485b91152fd24aea8c3c1ab095a461abd7c4ad2f5d623ea04988f029612b4af4588f92523ba4c47943120fe24942b794090ca65a2c095814b2cbe550c9869245201a59ac77a8e57125d4c36492856f1252194c0a5812b082e59ac77a8e57125d491648989290e1e63c48348899248a3a6c98686e30e8e60c283fc92f124a3ba44949431311e24b483f91dd2cbe1c3ca9b922f1c3e594a8eec92f071a50c4c4786c70ca648c42a889251dd25bd472b8839281224a40a58913125a41fcb2f870f0256120c8ee8e1d1c42214cc789515201a4ca46d683e72bfe53a491451dd91fa3e3c7cb91dca0ff623ca049431125a0e2c0a7841720fe4d7c095892d09061b1c3298ddd011607341029231125d623e256892f28122494774988f2a0d50c6a0496ab124d4916494881d12261e843cf8f0120d2491475e5229829648a4acc94312b354916494870f248a3ea2726d60b31e55daebb5838b095239349ae829105260c2cb534ef5925220743878ef51ea660349ad818f0dd21cdc7e38e9ea21715bc8854fc78b82456a9afc4b12f5d442e363910aa2b713fc8ad4df3883e0ee41df8df307ee3a72ae3c3732b8d519ea4b94ac9dd35024774812b0852052ca339246a45b3a6ca4d85f72f053ba649594091e223ba4916961506163d1c982816126bd48b64978925281224ac494814b1dd20634095980d245a3f1cbfe84ad02965ebca99968b0aa25ad47ae984b0c32187cae48fa89f8f50244958ee9124e0ddc7e38db11b5604ac78c4ee9925e3ba41c6847528123c44492922d1252207449597d52916585425694fb06163d1c9828ea102c2561409596ab1f1a469c493856f1ed2154493a949b23993ba6a04814b125e5024774892925aa48b4a04892b071a11d47da812b033e5c04a3581e12d613ed649286c70aa223f4329856f103a19d493ac1ab1fe649d4ab052d5825624ac7888441124e4b547da805906ee08a47068ff5260a36ec6da8475039d3ba6497922d1dd2249486d8929289a2c74256892b2ffa3444a04935925ed3ba6a048f11124e08a4495892706ee016477484411eda38346dd8ff4a1b7502425a891121b6560c6888b1d125e4bdea0492f720ce32dc5d1892b1e1a31ec241935703563b4a786cced12562a5c8d98b65312230a47898f6328122ab4492892727863b54c0a8fed2daa3104ae88b6d1e1a6314b288c33295a2de4b7f9433238a48b486a91d123363214bee94e52b39560ebfe892aa45b5024495922d125a4d5c2418f11215e560cbba4f19829605f2916c92d245a3c62b79c7a511fa3e0278cc92d1e325bcab05c41f22595bce1c681ab095a57da78ccf19125a120cb79808b0256582cc1981cd035a0814497855111fa51f2b79c92d12564d5cb7994091e2224a478c8483088224948149583260a3a64ac28055125e617c11197af22061294a50585f92561104329855111fa1b1c72b91cd30be5cd474e8df51d5e40f4a4956f3925a5bcc0d584ad1f5d5bcea04892d1256249478c96f312524bdc857892f200212b42a890892d6a54cc7de8f5d0c3a3e62b79d409045224ac02c892d09060ddcb79808b0256501c0e68dc101e95bcea04892b125a01641bb82292de5636618098d89beb24b44958e9d04b63fd4781947105164c149a08df51e620214a21581db03a24aa78cd409124e08a449694091256249c1bb80591f6a5bce78884831256110485795831c1a4c147fa52759dc649d270fc7ad1c3d4ec65b2971727623654b7991a29dc748bc98e544d8ae25e5a7b4c9290e2a3da2a19cc412dda3744a195419a3f65062869cb8d171e434ca2686951dc549c65b28aaf1e162db45bc8b81152e46cc7b19815124e24948408f2324e23c62c61cb652f12630a86dc4b526b1624ec49812921b6502aa04c4ad281162467b191be9cb3))) (q (q (ReplayFast.packedGroup 6 0x3dfc849c92d0a7e2074ab2904b1f4a5ab4be986e32125625ec4b967d1d9e3f5cae78929124a24bc40e9911314e4d44c23991f124d3b3ebea95ceb12f24bc7eb967d312e573c492977f124e24a47d893e12989625ebea95cf924a24a47eb967d2b9e625ca16892f2d5a56e2c4bd67d2b9e190c49289291fae207429f892f298223f442884ad249245b494698971efa531476785792a563d0cc8e8e9eb12f59f47eb95cf125e53044928929312e5374a4c8927095a08641168221155e23f43219249251a45b47288fa72ffa33e467683a5174632dc64798ed08e60bfcc42929cb1db2de454b91b321ae3c7c6148f1331ae452cc768fed27ea2cb468890d5124a24a440e853f18f655947e690791e425514a348c3331aa4b44a7294ff192e3214beb8b1d2c7d6476374991cb10b0c5cc1f9768a9bb12b40a58214b12f190cc3255cfab9e2494b3e95b52b01573ebfe84ad2cfa2494ae798972b01573e7eb967d2b02249449795cf071a323c7d38cf90ade2abc362904b29ba18f46888cb719da6214ac089250ade5aac493588598522de454b91b32cfa435c78f98d7229663b48e18b2d18f643544928929103a14fc58e91ad2e122e04c4293f51f9a4abcc6a97a908ea371485b9565251a3c84ba25581a7b25852b84ca9731ae2494aa2970915862b04a4b85d72199625e3599912ab9f2494494967d125e573c17f8473095a41d2c04d03104393f5ebfe892f125a644463e8fd7174630a454b91b33012635c8a591bf1e2663b47f693f51f9a625c47e967d0c862de459684ad125a0bfcac0847319da3444494924922da4a34aa79551071a3e9c9ab8cf9191e62944938aaf1ee263f4494967d312e3f5c25692492aa2629449382190442249449682ff32363dc41bb86432b0211cc1c68467090e122c9ab88fd251a45b49f788d51dba51d475193c51d7a13c473e85792a563b049b788051d3e401441488311d0a403444f8dcb25a6040cbad947c9dbb3f5cacf58fda1de63f4459900718822c7476e8fbf2ba2473caa28e1528d24b4461991d71892476cb8b8c85192e3b24af38d0b1d8e4cdc6778f0723da5b34b1f90cd31b25d6273ec377071a12b417f8473253a39f41a7983f21be24e420f8dcb03324692c52c643124a4fbc7d8949927c2629491895c921de3e3c341867d2aa622c4a5f91d525a619843329546aaa33f5c2569556aa8f3accaa392a0b0133f5c0a584ad1f19625e256892d05fe11cc83a5581acfa5604494892d095a625c8078f831bbe602438d8fcf2aa224b4c8889292cfa24944938fb1314a5722c4bd5812cfa239c42394bf0f561eb47675581895a3ebc4964fd7925e24b4c88892d124a24a4b3e8fd72b02625c3079847124e61ec7d3838d08e633b454b91b331ae452c8df8aaf19f219243598b2d05fe344463e8c2916f2412cc7690d711fa1b14ada97ad238612b49468cb70aee15cc9f58f71253a119caa79653112263f46478b1d0916310480391ad23963efc76e94151f9a62145c095d11c2a4b44a7294ff192e3214b8b8c4918665ea478e97d9307e4ca28c7c1212259625ec2389270c1e3e0cc0484ad1f9d5606b3e8fd7125a183cc8888fd124a24a44969581124e0bfc2568f71312e4fac8c7907cb12f249435997acab03560449254dd895a0e34afb4fd7925a12b47d7567d895a59f2793c6170e362242b3ed67d091e2494a048f27239224a4a46922f26393c9e793967da81259f44928fd729ba24bc49294092cfa3f5cc4b8929125a207437788a32d5a56f4c02830d2f164d947eb8925125224b4a04967d312e49dcc02830d06120c2c4518ed524723d1c846930500aa38d489b4ed5988249dc493967d12523f5c496930f196e2494a0490d518522a5c8d98b6531223d8c76a960323862de45c086c70ade4f0c5569897103a1bbc63d8b2d31ce59fcc608f2327ea5744c838fcd23a26014186830b06125e2c58e8e5b18663124971839d086e0a2471752e39a224b8cb8b8d8d27615376495892f125a24a445186ef29ba1c3c40e96ad30c63a6cb9290e72f163ba4186879531d54d969b294dd2e4a5a6a71ac929125a2074377978b124e1b1c2b796ad11465724b928e3524e648bc98e5277924a5024b3e8fd724ee24bcb49892ca4ef2494a04967d1fae625c93b954d1bfa24ba93bc92f18522a5c8d98b6531223d8cc6b981523862de45b68b812cfa2cb4620892528123f5cc4b8929125a20743778c7b11465ab486a95bd24ee2494a048fd7125a59f4b5683771252207437794710e2e572475297252c624fec7a3978b00a24d4c9cd5277a4ee5a5cc188b1d235a3cbc9fa95d11f9a61c41ce84370512601418583091c5d61c66889871304e5c2c65b8909121e33e44569805061a323cbc58fe508ea0e3485b90ad11d63c542a8934f1e423a7cb7f901b2b965e22856c92d21aa31eca0489252d0e3f8c80e87e50fd242b42cd858d2fc23ffc8be8f149bfb48e44968929114637f4b4b980530020c2c7a39305211a56326fec92d2d5a01641bb8929103a1bbca3887172b9237f49fd9725029a5634bc5980127374e6cbce5897925a244c3299865125d3f5e4949409114659f44928faf108e244c7eb989712561c3cc44972f24a663c430b88af2b9a625cb3e96ab2059573649789270d8e15bcae695952d7d625e7d78925281259f47eb86531226) (ReplayFast.packedGroup 6 0x5ab4b12860f0d8a50947ba97c729be3a84a5d85092d4a3ccc1869075216a5f3c0e58fbd22ea536c3e98ff9238a0e84b39921ea97f4f64c02542d83562494496892f29aa50b4492892d29aa55ac0d58e510c8623a4a5f986523e20e946c584750256502c9f582192eb24c2c1858373216950b6b989863285a4f64c024f33925a3d0c47a950b1e6644d2b98c1ab1b160e3423a91c9300a04ac185940b2e6251d474c83cd2e3d4fae35993eb32255eceb178f472c61463e21497852a2e58bc1ad918f1e8d49664879258aa473cec9f8d3f12a455ffe1ce97fea09f0924b2457d9967e2d04bec904e9e0b3c146e8570dae1a5ecc9e5551784e60d44a8b5139a272458aa16c6b3284a644abe3c71f0e4a1b14a6f97c72f195ca613a97fea4b320dc92c54d58356535277cc92b0e1e1de445592fe9ff31a042a48ff8af3747ecbcd51f1922247c477c50cba19652b28d8d7e11ddd3be6474891111fa63ea9cfc41707164e7a6cad5f923be365477c5205908e481277cd1e11df246c425797289b2b3e9c6854d9d9b3a3652b3ed1a9170148164889204a9ab5354b3e942d1d9e0e34497904b095e244c7bf542da85a535476789132fa9573e496853f103a5594ae792a1226a3d147298f411e7950b6a6a8ecf122612bca16838d2bed50b676794d50d421aac49289292cfa24b440e86b30a7e3d44a1690f9061a24bc94396632fa61b8c91650f99d9e535435086ab124a24a4b3e84af122624b440e90f90d6614fc7a88f35090a41d2ae7c92d1e86207429f92731d3e573cc4c4f35925a207429f863d1e6a4a8474f8e611ca6457433a830d2c113cd6496881d0a7e3cd4afd89d3125d5356a6a9911316a2494494967d1d9e12bcac094d52bc6249c468892d2b2e1b8c9f092d91f6224bac5ac9292cfa560476788d1125e535425795e3124e62d4461890b3222052c309892527de24b4c69853f103a13cc27e93d51f12086435c90a128c259d2c5acecf095e3e32a6ad4d52b023b3c4888d111192234c4688ba3095e59f44948925316a08648508221045a49f4acf815127b20e347b8892f238a523476f84732426121cc8d90fd1c4e13cc7e2929d1f9e0d3cc1f88a331e6437c8119121083e3ad48fd816b078543f6497967d1d9e560446984af122262d410c90a1119208a493e90fd238a3a7cacf8ba311a234440a893d9291a323caa789291ee230a486b8a9723662de478f8f1331ae452cc3c8fed27ea2cb41168221196e242c4928b1d235a5c2449493ef24623acc743936aae132abcb849469186653f496d91cf323a31f4c6a92d129ca3becba68e85316624a44518e851c964d3aba6d0fd071a484c2438c8f1f4e32dc6888ced1f9e5124ba68c85192e529c677923f25613f3e7e79305278a39f2a46c9291f4e30a486b8a9723662de478f8f130452635c8a598791fda4fd45968cb7124a24b463d948d2b2e634c29f881d21aa3f3467686e90dc6627c27992ad19f2323c8e7919b23b65514c25976eaa8b2abcaa294691866635496894e52bce342c763933719de529c64b8c852fae2c74b1f591bb236464c49588b320253a1649488a329a21bac742983109e23a04919565d913e4a5ac5ad67d1d9e56044698927095e62d4924892512524f84468965d118624bcc2592311d361a14753847528ea04ac33381d7010a59b2c8ec53f1e866472c5acecf095e3e32743ce871cfe3fa29a7c9290dd64d3cc1850ab925a0e3424790ab31693b7e1ab8ede9d9f3b3cb3e8f97124a625c4958929325624bc8258fc9091e0e34bdf84a91d6224b440e8e5125f258a2c95c92f1d9e59f47cb8925312e24a41c6992b09523f5c2478eb12ccd3f5e495992b0c921b1447e928d1ea622cc38792ff0a023f5cc6957bfaf7e19243598ee727de1c3c30788c51d7a4fac7d586ad3222649444f9817125964ae495870f2851599e49589290e1e2494359892d31a614fc40e877b2cce64aa7cbcf971d9e24a4c4b967d124a5dfc493984d125e3ec4495870f27c2589c37b92d8b09b625c4958f972efe24a4492892f0e1e12b4c264e239c46425ac26c927125620e428596431f8a425e71590969f2f3e5cc2651c58a921a04a3e4f97895a055c10a58d3925a2074be8584dacfa3b3c25692490c8661348b6892eb09b24a4767989712561c3cc268fa7071a30a4b3e8ba331a62cb454b8b1d235a249425692491f2e2abcb849469186630fc8d998d7229661e47f695d12e9a47144938219045a088467688b31a2243145bc90d71e3e3c4c8e592db0c8633e4a1f82ff08e6484ca7d892f191e3f1487e928d2c664b448af94f1196e60fca72976929fe0c5c97e543f925624a43878925125a14fc40e8e5111d224bc7e28f449f2f24ac38788b30c86142cabf93e11f2e24bc8b69642b1a7625c49589250296634ca83892ea91b24b429f948c9d9f12b4c4b892b12521c3cac0967d125e3b3c7dd904a9d9f3b3c4979897287e24a4ac0967d1d9e57cc496942d124a207429f8393125e1accc4b892b0d8a424cbb58ecea127424c27998a122de1824c8f543f924a24a4af9892d103a59f429f83931256123c8558f3d2aca50fc3bd850111664bfac8fc5f72991424e4968f4321263cecc4c8fa52b9f1214afd4fd78d66416cc894ecf925e2494b3e9581312e24ac494870f11663f1430791952bee24a44959805061a)) (q (ReplayFast.packedGroup 6 0x24aca83892eac0712b4b018dd7073a5ca4a6a4fc3924e20cc239838d1f8606ac49386cf0aa241d479b8303247617d49b84dd79bae12b49014dd79bae12b4b9894d49baf24b449790d52c0612b46eb8c8f18f62a5c8d98925285a249c9e18aad31ae452c58e91a9237e15bc5d18fed2382541cb6a8fcb0ae232dca6a95170ada15ac620827321b233e4ab58f8d0356052c9ec8b2d06864d3483a837508d65f64c1094fd23b2534429f94df1e765a126ebc925285a249c367892f2cfe24b4b0a830d1bae23d4bc981ab2a163a7c7ba93d89baf5854184830b29aa06aca3a842908ea04ac6eb8dad28d6413c74e4e2b925a38a471597f72d3e5aa28efd1df1f3553f6a7e8e1525a2539477d96f91bfe325ca5395f923be4784aa08f1ab21710a4c859756aa8346bc7d39420ac0724aca1689252a0e24ba881c43f044e440ac5fd64b295662faa10cd0b284153f661a94fcadf73444b7d51e19a224782843cd11210d46a68d49602b0a361444924e59a142061472c59278746649a89cd3d52271447e483911eab5712acad552498d8a4922847d08f124e2abc9c391a8a22724348894edf894a3b7ab90c1b32e413c0e781892aad8b5b144944e1d9c3a5502babc24d2eae5922a16c4ad285a5354b2b96ab285a0bfc25694d5216a0dcc8f2978d2e0e51c4c2a892b2ffe2494ac49359285a5aac17f84ad29aa0d54495892f29e24794bff978d0c8623f4b83947130aa249445994d128524924871821924fa4a3411494d91f1e4b0474f955725314d66239824d071a5da4985942904315e36bff96ab125e5354256942d2e0e09e41aa82ff12565024bc693592e0e09fc13c971108f223f41aa82ff0ca6364491c8dcd2b3e5c340429077244a42d40e88f6f01c2034c123829b0532486489795ff28f94d669ac93e5010a363c8bd56ab895a5ffc49787a5285a5aac32188fd08e64df4492892b05fe47c4a6a83552b8a0e34c85882f0e423d8475488b32b6a47140d59249258249f474f56abad565e32a77ce0529dd444e4589112ab3f4f2cb8356c9925e24ac41792c122aa3a7c37b96c9238947960de81bf2796479288fc8151142447abffc4ad285a06ac7d7542d925a50b4495892f2ffe567c9f594d5124a58bc32188e91ca214fc256837704e65dfcb4f98a726a24274924821922da08841168f452eb23df4b18844f231d3df67be8911298a15e43088ec0aeb35354139962f213a4df4b18830b2eb14fae49288e91ca2244c9f59436ab3f5354a1684ad2b3e5ffc492892d095a24bca6a942d125618f4be4837704e61b14be7969f27f60c24185962f2f66509477e962d0bf25e0ca6a89252f9619a49b45425924a1acc496853f11ea3dd4b429687284a3d42b42c92d11ea5a12be4d7ff2b6a2492bffc4ad125e50b4495892d29aa5024bff97c91b2224440d58377216a0c241859758af935f24a6a942d125609ccbfd84ad2ad606acbd9951707460544b6898812c1e437c858981caf935354a1697ff095a2454acfc1ab125609ccab5959f043258bc0a88221045a3d1cbe4907506a211ac9df950921be5554210825d04b65d64b74904507de064475a57ff924a24b4a16892f095a535449581ab28120ddc139969f2ffe5e147288d91108e2394c3296b52aae0544bd991bb11223b8cb825785a9aa55aca16892b04e60ddc25696ab03565e14a6a84ad285a24acb1781ab300a2c74c91892d125e1e44a6a84ad285a24ac13997ff06ee2494b4f97fb2d5658bc0d59409191e31ecb56860f22a246b464b8c85264e5dcc24790ff044a05447a38df920ea492c1d0921f2ce65ba404f81c51d8a07acb9e8133303946b6496892f21aa323c63d94d5285a24ac86c940906ee09cc25697ff124a5ab430791511856310454b96ab31ae648c59691ad24e2574470a92d123662d947b198153122470c8e58fcd239e2abc3c8962f03563b24a7c972729ea3a94ad24ec9a9aa50b449582732ffe3444bfd962f28122d94496892f21aa323c63d8cf9152e24947648efb1b2a3c1c8f691712b4a0e8c9f4811f02a22de4b07981d1b36525c9e6946b23461214bd15805ab3e05447a39804af0b58c4bd997852a2e0c2418583a302a25d6430796d131021b1485c971f21be08b42fc9509277e10847bb9555200a0f3c317819d1d6949c65578a9723662d947b1981516da249493898c31fe2614c97d90cb210156967a39804a2a3454449594d5124a13c4ad297392029648e49694d5285a24ac1398377124a12b4b4f956b2c5e06aca04892f32460864acf8221045a039c0a88f771e8e4efc2359074b24715442b886cf106624b43c896ad32463a94b928f4720ea1214a85964d2d0d3b0627684f91d815d463b28624ad535aa449655ab873a5ca2ab6c86310b622526c8ce51108e23944899436a85b12b4496892f285a36440d5956d27b258526c8c92d2812618ca6a89252d5a589478096ab2f1a22cc13997b31d4a36441d181511d365c7c284906eaadb5024a6a8e5111ca55b4b5595ab2b3e5e34309815104e65ecc4889750ad4f0e34b538fb9048641ac1e5971aa85b12b4a1681ab125e5354b5594bf2d5622cc0d58925125a24bc29f94d51ca2190c47488fd1226244448589052f22555c924916d27b242d47de8377257a4a642808dbd0c5240fca9054bfae6252fc4969863116606ac49294d50c7a) (ReplayFast.packedGroup 6 0x589e307892b116606dcbcf821d124e428428597031072589ca4e93632c3e4bac37b8e550d4a1a64a92848f1cca3cf4335547d925e562caeb892d1256419492b94410c1e22cc0ab815102aa083c108863d0d8a4a64a3e95c324ae51044959065125e562c0ab81551166183c36292992bae24b41ae94f12f865a9aae1c9292c66570ca7d9075238a12147a996432572404caf890051f7a464c8888fd31ede3f7c79d5733925622cc493973324855f0e49788fd2f864af2a3ec92b20ca5104aeb9903125258cc24795c2ac6724ac459923510a258caaebc92b20ca495ca2088b306b253c4aeb947d2f3e18f49019257288224ac832835929e2575ca3e9285007a4b0c85c80db011a0332901c9292026471447e9202a8fb183c49588b3124e51f4b81962720b6160483e857d1cce3e4aaebc92b06b253c494295d7288222cc0a88211322218f4a6b8359007a45949e595071dc2020ca8e54d79252404c8e294fb11fa570aac5c92f1256419492b94410c1e22ccac5882f122a535c49696250f223ac449794d7125a1e44a208915125620bc83292570c1e22cc1089395252a608c95e4eb1af3e4a54c398f43226a3e94c0f80ff0dee5b64a1d93bd1251535ea20892f125620bc92b860f20ca22ccac5835929ae2454497892b105e183c459815704224e5475895f708e653ec324958f2986471494a8e9ea9af5e7c31e86c5252a11cc8c094d70f4a06ac83a5441a8820c2c18481ab30d13a5649588b30c5224b4497929925fe3d0c89a8e9f1d2a3a3489c8e79246e23fcb6d557f925622cc493957f0a164d548a788351cd648f480f905325d64e0c3fe8feaa8830e34a2091e2a9bf24b449588b30dde23d4a6f95f10a121dd47a98629226a4a348288e7911fe23e440d8f8aa9af24bc8b6892b105e4714a6b5441a882184c8cf5441a4ae24ac459976320ca51048cb93cf0c86533c93e97c3125e4a649468e9f0dea45541c69318a99f42847ac544182ae467abb1c45927b14f3e0db8ee5278e4f3c49581b7278e3b947a3906524ae438c49391df24ca621c45997c3232e5d8a9e7cf47091e570abb1c92b124e142c4978839247a151c8298ff6a8fb249c365961eac8724ac38788b31cd6590a716c6430cfe3ab48b68e2d11fa4284493947d06ee5d8aaf2d4f91d8542ae0db90aa9f871ff47e15183891e0e348c195e5125209cc1ae93bf279e37e4a2083e3075e0ecca6752e7b0e60d74afa8347061a3ef4ab853799f7a20bc99d558f925e24ac45982ff2b1e53c4be19378aaf75b1c95c4e2d91fa190c2a88e2cac8324b449596c71ea64bfc2808f431fa6429c9ea5633925a3944474892b2d8e3d4cb1992ff0a021424be899051d3659048c95051925a14f43f59050abbb24ac4948f5302ae12c4aee834529e255ec14882932c66379443a80db25ce4a5ab4cc03f1e8661bac94c92d0d0264a4b63508fa11e249cbd496991e3963d6c7a98832fa145563d291549ddb0aeca2750eba82e43aa9a2d3451dd96146917859d30a14de649586f526f1535ea6b96c8a8a7514c493803d06d205440aa94752286020c7708eb701995686ad094673202568294ac92b11664a644dd9294a95b020c77080d101995a8e41796a2ae8315243385901b2025d04a564f57a82e3752c7ad8f512595a86b508f569e3b249c55793871e395d463b397509d236034a9a9296a8f751ecbf7591783f224e2ba0d741219959f65578b1d2cf9636e59697a72d1e5d04c6d55f9a5a23744b7bd6f72bf14eb649393ad322e3dbc7f38ec31d223962716ce2d1c523894367934cb1f323f4a9358f5901263d2bcdd1692f364f528cfc1ab0429606e78b981ab17f62fc8cf5901b20263e27a5c6c11e9563e6c7c98b72dd946ee47291baabf35394afc8efa9f0b3e14495565984fe0d12845d08b2cb13cf61c68f3cadf732dca728c8f2df5477e85086cb0431388e7148e229df73bec8ef54d5a9aa5a2c254839d285a249449795072e5224aab45c38d29aa5a2ca048f3705fe3764a6a8f372d1612b417f8355253a580cb4594091e6e0bfca6a8355240a642ab45c925285a24aca83892e9baf51d4b0754099e6e0bfca6a83552c0650b44938925281223a42568dd7125e4a74b4589112baa46ea6ebd42d124a24aca83892ea813580c492942d124e3cdca6a940911ca211c2568dd704e624bc8dd97a09e6f24944968f372812580c4748643071a50b44938e5129aa12b4367936704e624bc2a888fd2f263a1c9a685c109fa44147de969f25f24aaa743c92d0fce3a1a70cc9111c3253129b3d42d124a24aca83892e9d0f3a1c9b356fbabce325ca1094a7210e398c78d8d092df53cdea1689270d9e3cdc496960311ca3944a6a892504e6426c321853f29a224bc2a888fd2a165e4c9a4934da5423a7c7c6c5f50cf5426e497909b124a50b449389b7125a580c6c888e5108e3cdca6a8273095a46ec728950b0aa206ac3678f8d02a2184c0aa8f4706864d347de97cd220a13f474f8e1d20c21b9c80e922f2639426e4978925125a580c4728e512a163cdc256942d124e1b3ca6a82732cfe38ac74f8847237636440d5968b1f1a054430981551e8e38749a690b52136141474d86e71dc640729a4c4fd2cfe4d248308fbd1f3e5a129b8d0872df63c6a8ddc9110ae220348dd96789e6f2494a16892b2a0e24ba6ebc925285a)))) (q (q (q (ReplayFast.packedGroup 6 0x51044968fdb213d4716bb1892f2882471449794412ec606dc8718ee5310e08649318927044e3f6c49688e9283a63d475496dd268e4a72a0ed4411fb624b447481b70432089c931941d2ec624a41ae803d04e64b7cbb296c5318e449421493bf30d20b6cc64972d227211a4b34933d1d3a1fb41d58f72a38b190c47e91c5213e23a49d2892926fa5ee4c7a838d03565d8c9d289290c865104a0e925724ca492498c94711ee20d0c4938fbd0aa213f48828e4310fe21f4a60544b9d5a5d8ca2081b721c63b94c438fdb0432498c4938227289657140db926511d2510448888092dba5e5c01b85830afe4b6475e838d1c424c5c87793d327fe53e496f951b30895716ae2929ca8975b14b08933d30d157161a99765268e5714a8d84692caa437ca258f2ca6fb5d8c9d2892926fa23a4a20941d24ae2444889871729820e94428885321da249c9d096a131ea4c2cbb19441274a24a4474937d122253041d2885110a643b449396a131ea3aa4404871724ae4a7c1429265249261a475192cd298a40a427784f928a217e46f1844d2ed247ec9659308a61752e41a9930b213a4d448fd93092b7e21dc44f88a50fd23d2c71d530baec651049d2892911d250749be891129820e94428885321da249cb5098f51d521c5c92b91132eca499410c9249045a08849858e3b26a25da4bb69869089a10cc20f92cd201138ee494880923f64c24adf8e3b113e22944398dd2a8a318944399450ad434e84bb1835908e64d5cb5053a5a8820d74c54929d124e4e9470c537da88250749be929d06ba5344494509f925e510449697b926fa11cc1ac976326ae0e3484f892f288224b4bdc937d071a61ec321941d11fa11cc1ac91c52ec61b3c91d855131f25bcc91885f9269a3eb43428ea920523a746e58de3024e44c422a816f0429427e49393a12d435a8484f909d28ea52b49e2803702e6372a9a3c3532eca06dc247838d2a364d1c86f947b07c24cf412e8efcadbb06dc932941d122220ccb6e85830afe3af424795c5071a43bca7c947b267a613cba58efc9fb75074bdc89111fb61c5cb904fdbaf723f6c87181b728a624a2b08c92906ba00f41399610a59721cc965979ca9a3534472e4edf90a2183ca8097bb23d55c869ab97212ffa440c76f892f06b23f6c77291a10c2651d47989303124e45048f3808304326044ac981e503b645cc99a81e3227a51bc0b8816d1bc644c48ca8e9d29f2430aa20d441125e589c82592572882589c362958b06120c2ca3a82ff125a24bc186860f125622ccb9994710e1e4104390871f0e4a0d1c4948fbd25ce4adc28086250c5217dc31d902f29065ab40e49712a56f495c49788b3248618f495b8fa5226a4fc407f96d8ae67495c596962721ae2de48db94410d8a18f4ac582ff125a24bc86a8309061651d463d8c8f0c1e24ac4598c3f2e664a64a328cb726765dc486294df2af633e46768aaf1f4e592cc5f931f2396495c49588b32882183cbb896270d8a562c497838d253218f4b99946506120c2ca3a835d20165b1c1a384852541472e61491c323963f2c8cd91db2c0a495c59697712af62abcc5f958b06120c2ca3a94412c4e24bcb99964b263e24ac459860f0d8a0bfc1c69387253218f486b8b79061a42040d5967d2b9e2a62b02d60525a25394af39421210e3c6c8d7923511d258ccbef8853320a539abb8c92b2882562cb139257125e5ccc45986c50c1e4a64a328309061651d417f892d061a24a41ae803d25be5dc4242842920160d1c9738e951f7a4014c2d92bd213a649c85b5771925224b401e8f4330de47ecbb8533ba4ae24ac45994410d8a183cac5892f25320bfc496830d267624a490493a930fa5f4a904d2572882183cac582ff125622ccb1386c5125e4a6431e933b1252537c20b839d2e665194184830b28ea24b4b63848525420d1c1499209213a43d409097bd1e794a8649782ff125a3d0c184830d125622cc7de833b2ae24af47f09013254253ec85b93ff1d565e0c84e94112c7240a2b63c92f05fe24b47a18309061651d4186892b11664984b63964127aa3a7c07b80f9245e3abc9cc8e9d1e8e4274b07557b9256562c497944124b2495c36282ff125a0c3430788b30a164c1cabd883925723a0c77c88f911e64d148b5533b92565104ac5962724ae24bcb9988b30d8a183c94c946505fe24b47a1863d061a0d7401e827d26764de4973841b25be4adc7f08fa5226a3a54a8880ff0a124fc4b6c5465925e0bfc4968f43061a2454a32981f30e61bdc7d29135287603fc9de96d91251589eac58309061651d417f892d125e495ca20860f125622cc0db97772c4e087449394710e1e4104390871f0e4a42842859703107224a4ae08f85007a3a94733990320d21c9438f95c10e1e24a449394711116106c9eb94171ba941a683486ab0aa24422834c60f20d24f5c8068f56abaf569c6cc84731b95562ea20892f2b164fe4825558b925e24ac83292572882183c459958b2bae1b1494c947d12524b0c92b94410c1e24bcac595d71256419436288b3253251f4b999615125224b4497892b2c0e5f44c6993a92bb94b0eb0a892d125e5f448c997c2a9bf24b4495986311ea6414a6f547da4ae24ac45990652882183c497958b2bae24b4a3e86c525325ccc1ae803d25865964c3b95f5216a09e4a7890b92f86036c06681cb30e9) (ReplayFast.packedGroup 6 0x495c307951b139a5724949854f324a1aac34c96e5299623fca5a551bb22224bcbb1977720964494186992929a24b7c4938309061651d4a2093a1213a62046f2822d2a364ea4b07921f05fe638ac94d91106120c2ca3a925725be249cbbb960f28824e847a3962d0bf25d8c3078fd132525324967892f0c7a5e0c09082ff224a3a94496903b26b662fc65b866924ae5d8c3078fd132220bfc496912528824b7c49393a11e8e58b42fc99292c1e40ec88e8309061651d4bbb9765125e412c186921f1bca08b440495b51da2638ac5fccf91f4e495cbb1860f1fa2644417f892d224a510496f892727423d1cb1685f93252583c81d911d19da24bc86a8c8f18f630a4184830b28ea2cb455798bf2c964c7cbbb90d716f246dc8e192ad259e2c74bd396eb21024fd47e5919b23b65ff4bb2921f1bca08b454c908f31aa4b44a7295e72842421c78d91af1226113ca60945b1d7a13bc7689329252d4d6e359881d0a7e13cc9ad99210b5d638e23a9768a23b4b3c45186ef223a638c71f862eac1f6444a2092df124e4e847a381210612427418594752c1e487c892892f2ec65ddc82582ff125a57ac21491f92b6a42a479f96d8b2536444a2092df124e4e847a3962d0bf20484bfe8309213a0c2ca3a960f061a0bfc4978fd1224a5d8cbbb863d243e64a46f28377209624b43078f431d3e3abc3748f3f2fa6429c9d4881b102e4d0cc5e903b090a3cf485b83cd275a0efc48788b12df94d0e4968f431d3e4f547578f3f214d4b7e89297632eee18f4c8882ff125a24bc7e89441261e4b7c9d093431e8e58b42fc8f29214a472296fd2df1fa25d8cbbb863d322224bc92b8309061651d430792612476644449792572ec64494a208fd106160bfc496830928ea603477893a9293a17e42fb962d2b923d1c75091eb0dc639040958fd2a477429491d961929f600c484e91c8ac3358648674fd3a01a409ac06c60f28e24c14b1681210bf2433c967863b1c7e603494b4ef1a4ae13f4c8882ff125a4494bb1892f261e15447e8860f28820d1c7788fbd26ea441c86785d30bf244ecb1680311e8d49861c6991105fe24b48929763125e4c3cbbb8551293a18f4825830d1fa2510493093a9066a3f4cbe989b10dc649ccb3199292ae63a84bc75261a5be3f44bb197770c7a64444979125071a510417f892d261e1544185830d24c2121494f892f1f7a4aec0d590b6a53f0d1c94f93051e7a3ca4b165261b22224bcbb1977720960bfc4968f430aa25274892863d061a3f4493093d51fa648bcc28881b27323d1c752962d2b9217e4bc1923b236a19f447f90712fe6597296fc38d32220bfc49691252ec624bc987977720960c241859475061a3f44a20835d007a09ccaf592df068e3bacc88892f2ec65ddc8259125061a534417f892d11ea5104ad592689dd73ef477584fd1de256b48834eeb925e154431e892d1e864aec9ea94fb090a3cf484e938d1dd654e47b05125a88224a4139803d06ba644449797632eee412c184830b28ea0bfc49698c7224a5cb47a1988b2882637c9d096172a91637ea2082db071a09cc01e835d32220c241859475125e5d8c27e98df068e3bc415d82b70572505c8fa944eb117249c9d0954931164274b0795b51b855cb6a20892904e610a4b9691fb071a0d74c8882ff125a00f496f830d2ec662f4c379169090a401c6e18f9f0b32524ac35d6d91cd2441abbbd91106120c2ca3a81b7043a089cbbb89272d3a0bfc496892f1fa2495cbb1860f2882123cc35930f2eca0e34c278efd2b5e00c49bb92a7200a378c2fc8625278253e4c2282c921ee5864b9d90aaac3318ec927525d925a1bbc307884b1092410cae4952524ba5864b4c5269b2220bfc49686ef11465d8c4978927293a0c347e8803d25be61bc9348f430e664e5c3558581296d61aec888309061651d40db821d044e5ddc493969d2ec65104bb2986b2306611c6e15397924e13f4b3f95ad24f164464979911125a4e5c7289614a72f5854a209397253a0d7449493f92ec6412ca689911125a620c48988e929825f4442888531d524b241a19471253e0a2c1428edf124e0e3498d84752ed240a41e6962d1bd95da6494976926525062964cfbd06ee249c2a897b0a72f644449693970f2224ba9cbc92f32225104bb193972b6a4b248259615125a515c40487170c1e56e4be885892f754b264948dc306ba00f413998a92db23ab41a69125125e4b24bf2837106ea0b7c088965523014e5ec88892d091e5d8c7e8860f288261ac1c693972192370cbcf930f125d5e7e0db8927044a5e7a6e1c9291b865842c88c92f322251049ab84732f721e94c3a93a11f856446a209357071a5ff4239976532224854bb197b92b6a0d64a5c929f20ea119c902892f29f6122c243904b2fca3664ad395d730c2107ca0798191bae4c12bf2c9270b0a5f92a5cc47332225104bdc83591fa25d8c9c294b9125e3ef449398df209646042c28f86a42b4854a204fd18d8a5d8abcfd765124e4e84bcf81511e8e0ddc7e894a930d6123c881838d2fde3a74b34843321e6027cbbb984f2f695d8e0d59762a32324a4b62835d007a4644a3a8eed22495d8ebb193d92c2956b62e996d8a3f3228c37788f50f22202438b91f929a256b2bb1c92f28825d8c8e28fdb2896190c716919f22da0554924909d253e115cbda4fdb925e)) (q (ReplayFast.packedGroup 6 0xcdca38830b1b12487ca0690a11d86502c4958273095a541411481ab24ca0a24adb91011ece51c41858d89243e428449782ff125a0c3418497270d4e55d449481ab2d7a55b42fc911d1e8555b66c4912508ea55b409193012b7650ac42e970a9d8711d485881232d7a47242fc83cd07aa0f4c761932907763c0c8fd8deb26823cfc8fa98311b5e44ea94bd297306200fc89d5851b0a21cd4810540b895a06acadb950504523d9ca38830b1b12487c85082ff125a0c34a058289058e0b0c13992652ea222cc89284531f520f8480690b12b3240a2ba8c929116624bc23a81232d7a472485b85f920de0f3477797510ec21d4c994957127924a5cb419534a81756dc30782ff125a502c256830d2b6e3d9c1858d89243e51c419b980704fa24a4a828229214224bc7f185010ef64bfc43a9677252e17e471f8eee9fc70c2c7b38d89243e12b417f892d28160c34adb9471066e601c13e88b3125a24a43778d89243e06aca068ea52a0a08a488090a1125e3f8cc318e9b925e3a6ca4d854f25ea3fda7f1c50920de5a427fbc92d125e3d0c2a78ff7216e12147f192dd2685601e89281ab1d4a54141149101214224bcc03926511664a64c3186a70d56516cb4885f91b9e41bcbc185091d36548c88693352ac20752a2dcea50a9e3a6c284906f2d21502ea38830b1ece362490f84ad224a54141149101214256dc497830905fe06ac23a81232d7a074c2fc940b28e212b48929505214256dc49781ab28b6577cb29926511665982a05d1c9079a502c1dd83bf201a425489295dea12b42547d5926511664a6414b86a7210a5e0c9968eaf266555966c49125035611d4091930103a648bcab2927326665d027b3cf671e8e12b4892950504524284497830b061a0bfc0d59639260a4f2c19d8da11b4624ac49488b324ca3f14b039391249d581e4958929071a24bc4968f432c0e4ae474f8f531d5e1ba4c378485216e3fdc7b78fe71e7e04947488ddb2bc1581e497892d2c0e15247fb94fb239158e625691252a0a08a40d592651e8e58e47b390a1125e0bfc496830d26fe4ddc018892b200a035407288b31cd64a647a19247125a44940d592072c860e34a36922f0a7644fa923c929248e4b9cb6c8f9f2d513d9e2569505125e4284adb8f471ece24a4184830b289e08b40d5847521c20e3485b50e1a73a4384a8c544f9ede1544a38870f207624ac19a8051289e53327b3d47106ba3d9cb6f892b01ca1c841a3544f8176513a870d4712c723a84892910106ee01447b3944f12521c3c38a903b1eee526c1b080bd018619d487093ed05ce57faac8c92f29aa44940d5892d28e2249cac8815502a23d1c832892b23225354ac8815502a23d1c832892b224a06ac4968f092f6a3d1ca6a81ab124e477c497892d28e20d747a498110fee200499893971d3e3d0cb658fe8af6b24a438b86ef31064ee498e519188ea578498e812b2fd65d9498d922f010e51d48c88e012f6a1c5cad7988306863ef41ba933124e63aa46f999171d395646a6a91250356249c8ef892f24ca24b4adb959128e2535489295b724de54140d5892723be24bc49698291d52624ca6a912503560d74494871b0e2a4c741ae892906c20d4c496951f124e13f489295b72a0a06ac8ef922f010e11d47138f9d0dde43a471e92792a4a1a942fb9503285d3e7649384fd1d5206acaf0812b1be6509ca4589131f3a5404c7d87b71c7a49e4a92984b044e60ba713cea928d9624ec49892709fa389cadb81ab23be51c473495b70356249c8ef926528e24c3c38d8715068e3ef423a8e432a4a1a9435596ef1c55390e72197f910fe522c7ce96ee9cd324a49cb96d9100239a41a38fbd220d624ec4984752bc24c740959765125237840438df3261e1c6c38a95af068e509c1ba948b2ab624e47ce920f246160a6a3894d5224a54140d5892723be24bc4968f433052249c496892f1e863fa4a6a94711f0e39fc89281ab125a547c8b4922f26393e1e7c38801068e3ef42a891169f0f535489281ab263a249c496892f1e863fa473f9471245e45a43fb83471f7a3e1ac14ce9f26623ef43fc95af068e547c1ae8361125260a4917916927aa11d48108e6d2f36107c4b181d31c06509c818948b118e51fac14d12503564c72ac8c92b11661c94387871f2ac6390cac889291d5215f435598292e2a624c806972a9c57517c2fb9226a8db24b48b490211cda51b4bcd526fa24a06ac49391df125e24b42b7967f1e86558c7f4892b24de24b44939563125624bc7a18fe91c563a7c74386ed1d021214472948b2ff2549c7de969f068e40841ae979ca4df4c7491780c124de3a7c73f9169103a24a4c639892a4df49bcbfb8346af3b1674bce54279bc238047058938a6034c04a138e98a8835fac825d47527393c1654c8f049e3300dc0c68f18aeef021c07b9172aec7105c9c955a1963a5682c88c8fd125d377e3098ddeb00711d4c01526791fa24ba9fbc92d06b24fda7d0c0370336493a88dc25b2235390e49384fd1c8649e278dcf1b096a3e82892c4ad22495406a809266a24b4494c88892f2ec65ddc8258309061651d417f892d061a510496f8927274242747a38de5310208b4bb2812132520d4ca6893a9090a393479e53a9b2524ea4bbb9911125e5d8c31e8fd128824b7c49393a11e8e58b42fc97830cfa3a9489282ff125a) (ReplayFast.packedGroup 6 0x18942fc96bd24815ff61c98475242e249ca7b850b2ffa364c0d584ad2f6e4c6c72894fb267e24bcab1855125124b942fa93252fce38cc739862ea9ef53dc90b8927073a24bc41c85511db25ff46c981ab095a11d46e290b7257662ec35286510c9e54c46df57fd925e485cbfe8ed9124e4584a978839214624aabfec1ab095a4994bfe815712563d9c31d920a9ecf485c493961b1b27485c49384ad29d95d8ea6a91250356055cbb180bf263953b685086cb1eb1485ea6a91250356485c043931ca42f485ca7681ab08ea585c4978d93095a06ac90b83932f6e3d9c89281ab2bbe04acb104f679b2612b40d5921707265edc3298f671b2612b489281ab242e0e4cbdb99112a964ce420b95e1263a24b4736947f1ca250e4add93b921e260dc999951f103a3894aee52179ece364c89281ab095a58544979911242e194c9ce8f712672578498e892d245e3944aa58fc5224a06ac2569265242e3d9c4978d932c2a4ce44968d91263a578409584752fd64e747b889130ca60e3498d98a906ee4f5499588c5201a4ca48d3923531de36b41e5815131294f56aa59265125a3944917812b32220e3423a93d52666389475490292ed23e0cc414fc592563f147739333118a4f52999c7e726664c847a1539d835611d4b0bc929224a585c9ce97eb02aa5b1474c5217a24a24bc6c9961508ea06ac25695b71db23d648509265242e4494c019125035612b49328f59044256dc6c9838d2636121c245961508ea4ce4a3a812b263a24b49178e511f5253e4459892b06ee0a1412e90f72a5a36a4b448df29f535d940958f71071a11d47d493e311464ca4b8e912d07c637a41b9952ca42f24a490b835d315224ac82c88b329e24a649f397c31d5a40e4a204f83b04a3e0c7ec94389ecf364c25693f8a07309e41cc90389b270c2418594751b26585c7b34d939ece44944948d931b12047c8d34d89a24a0bfc4968f670616362490f89291b2647ec25695050452502c6f788b31fc24284adb892f061a06ac720951f103a43dc40d88171f7a036c8b993af090a071cadd914d0fd61fa42fc926524b246c480953af9ece047c89281ab095a0c2c7b38d89243e24bc85b82ff125a24a46c991fb2a0a37bc45995b7061a45349d7860f281a3a941149101214224bc496906f0a121404c318e9aa75f12b417f892d125244947b3830b1b12487c6c991fb2a0a08a46f788b3035650347529101214256dc186860f20de14242808e9b275e1c2c35395df1f5547ee8fd86ef08ea42c4091902a9c8312b4a8282291ece37bc4598929214256dc387860f1c8245647d1830b1b12487cadb82ff125a0c344979691023e17e483795351dde1d343a486352c793f866f78d931252502c1858f671b12487c25691252a0a08a485082ff125a0c340d5837724ca22cc38790f71fc23b6c23a90b1024640a41dd91a731c93f8649787750e9e1d2c3a98fe10fd6415a6f7c475224a0c2c7b38d89243e56dca0584ad125624bc17f892d035654148508d9306ee49946f78d912916088449488a32da2391c37790f7281a08b4aaa9341010e508a9a0ce9d26820b9c172915912720d8481d5555aaaa0f54b484e47a9f210dc72395af2bb60d8486f4def9256503423a90b102465af48148e9d0bf20eec6f796c32bca3dda6c9c929281606ac7b3830b1b12487ca0684ad2a0a08b411082ff125a364c6d996d11d7206ac7b3830b1b12487c256950504524284adb96bd0bf2183c7d08eee9d7324ac1bb804b1eee4d0417582ef127211c41b08eb9068e40ec80691fd317247ecba14db39d5256dcc888653275e502c7b3892b06ee012c7bb8db31b5e048c0be53afa8160c2c7b38d89243e449425691012a0a428449782ff125a0c3418481ab02465af49d785f92f061a3c99996a32aca1bd479c951f068d502e89281ab1ece0c2c6c4921f281a12b4a8291012b6e24bc19d940b125609cc93289293036499c22990b102465af42fc8f6b1d9657bc07c9664abdf44948d395eeb037502c4958273185224a425691252a0a08a40d5926505123104adb91011ece33e419f8cb706760cdca38830b1b12487ca068b6530363c5c5bc892f05fe24b486a8c8f18f60c349c38ec329f222b445897190dde228caaf95671e7e365c757825b2af24a5c06e80d52fe22abcc1891592c962a6440d8817302a4a6cb47945523863c8cbd490fb31aa37447e592d12ded4a5e49689291146557cab386ef18523104495981b1e2e435463d9387252e4d0489580e7155e592cc0a91c321f63f2cb4b803f30a21cd489d87eb28361fa43f294950bea5f8472c5697ac964a6c78b981512521bbc614969722422a6440d968f21a63c8cbd498d52bf13cfe17f892d28e20cdca05892b04e65c6449488a32abe1bbc76194f9067606ac7b3830b1b12487ca068f3f252e3a747e084ad281624ac13989292e320bfc49686ef03560cdc1858f671b12487c1869691006e62341ea92072dae118aaf7d5ef2fdd557eaaf98dd2eed3f0649593411f823a72b8ccec329f2502c4958273125212b4892950503563d9c19d833728e20c2c6c4921f281a088423a90b102465af48e483cd07aa0efc99483bb2e3247ec495830b1b12487c17f892d252e4d04895804b23ea37c48a2841f084e63cab8cc0d52e313b0ea05892b04e624a425691252a0a06ac9328f670676))) (q (q (ReplayFast.packedGroup 6 0x24bc90b8927261e62c449597b929da11d41c691c9249e3fccac894fb0d1e1544a4d8f8cac2b12b4a6a9413125e4284bb19217124e4c3c0d592652c2e62c449589132c2a0c241859475243e0a2c01895af095a53548929505035647247f997652726107ca13521f895a06ac49790a1242e249c489961506160c24a3a86a71e8e487cb488f292391564672881ab242e12b423194fb2b213946a098e51061a58526fcd3e928ea37e498293769c2f428470b949a9c4338849d1574f86ba5d3ab0bd4d5224a11d449790a1282606ac90b8927095a585cbf5812b2eca5784987946b2f5e24ac753814b1e324b1ca8294bd1be63c4498290bf2b5e509a753d7af1256535489281ab08ea04aca359413125e428490b89272c2e4c3caf097652fd612b4753950521aa449c0ec962d260a56bcc04841f2b32409ca5e8df2a1ab0e34a09892f21425d8c90b892729aa44940d584752c2e4c3c65b8c8f21aa2de45b28aad29563d8c58e8f0b302a04aca35929b165a5e9c848933918f65ebc6208ea72c2630a4ae8990725a2539467691bf23865b547e5919b2892535489281ab095a11d449790b72826371464790d516f22d9490b8aad29563d8c58e8f0b302a04aca35929b165a5e9c848933918f65ebc6208ea72c2630a4ae8990725a233b48509763124e585c9878cb7237e470cb6a8fcb23361544a76892b2bc25fac76592e50ca633e42fc867528fe3e9c8ed962d04024334baf93052eba5bec9378f051bfd51267d3944923c23c6c8d7942119f2579a927c4ad29aa44940a595052f5e24ac9639413125e428490b8927035611d4b0b930f263a06040c1924f2c5a02f4ae94ea7895a485c49394d5224a53b4bd7892b035611d4bf5892f2142504ca3a815102aa3a9c1cc8309050a371485f96bb29f64fe4bdb97f90afa489abd7d4d5224a06ac23a97eb125e428490b97af1166586ca3a8ea72485586ea6a81ab095a5ebc9329217124e53b4b0d84752c2e04ac7d09217124e142cbb194d5224a06ac2569265125e20e485090990d56469c7bd57afa42e249c497883929aa44940d584752c2e1c3c98e922f02564284a0984ad2f5e48740a58f192a6615441c691a71b8a42dc88a920d0dee3c0483192f1257639149ba92c522b54286a6a84750356585c85094d5224a388c23a964b2a1e06ac2568ed924ca3d64adb9217278e0554bf5812b2bc24f6498296e7288a38041a250a1ac9606ac2568ed924ca3d64850921712565b04a6a906506120c2c8255065a9aa485c4938ed91256142c459964b035612b49328f592142419485a8f9928f248f2b60c9290e1e24bc49588b3124e20e4b60961e9c47388c49750b59f7a20d485a4e23a9aa44940d584ad27b2485c76c964b1eb242844938e232a3e59fc2b8929d01824c72a8fc4ad242e53540d594131db23d64850964b27b2547ca879265124e464c3c891bb074a211c784845b1e9e5a1ca7d8f810aa217d47db86710b2e170c739911f28c23ff28ddd1932826485cb258927237606ac9ec9614a327535489284ad1eb206ac9ec92171db24284b258e23253a030498e4e23924e24ac41c8e22aa3f547c4069193253a388e9328927125622cc28590651c4648f2ba7c8392e9e544ab25d64b061212b40d5830b30d1592e54c950f18f62e8ca6a912516ca485c55694ab1ec63b64b2598151fda46e40d584ad24ca3d648509413124e4aa44948c2927ea481467684752c2a39441c6931b1c164f1c7f997eb02565d946f081dd1b3a2de458e918d31b663547008cb7294e2e8c6ff908b1ba246746208b8f20ca53843369318a94f543c63d9763095a504c7d3892f191e43547e592d123365394a248c97294e386ca1093711a1233e47314e019c023784bb28e0b21421c5cabf93051c26582ca13518d965a2c74bd3964b16ca46347f895a0a40b4aa4b0a941312521bbc47294d5224a39442569763240a06ac9328847316224acc4193b92639488e01e922328e94aa6a6a835d2b6e5d8c0d584ad08ea4aa40409471068a61a40aa83992d8a362cbcc98250e2e377aa38c1ab095a3b649328f59214256dca099217124e51c41398da512565b9cbcc88b329f63944983550fa9aa4494adb950f06b2023489e94d5224a12b47ac81ab26c23784046835905fe504c90b89272a7a15c49fe880d12523ebc4889487125609cc49793852cf238441b8824d301e41eca77513d82e244f29fed53d0356485c49384ad27fa3ebaa9ed4d506b20bfc0d584ad1db249947ac90a1242e249ca9e97b9069251c44958fbd1f6622cc28594792479504ea6a9125035624b417f847906b20234a0993f72292528c6f88e9d1c0a3aa44974e05806e0332754d4d5224a24b417f93f72a1e0eb4a6a9125125a504c0d5847905fe0d64046914929464fdc6f88e9d0216043475493611c0a485c25694631c1224b4a6a9125035612b493582ff242e249c1ac941308f202348a494a327ee37c474e933520025f044944e09af720d2470491e907023bfc84183311ff61a3c2478208aec7535489281ab2ec65ff449682ff08f20d649b0808d28263d549fb8dc927a1489e4938551244e411c7c85227924e15448239226affb12b4bfe892b05124e7a972c65325c95ede23a97b726364cfca7d865320355ff6a6a97fd06120c2c9ef95b7242e249c1c994f70a16364c0d588b30c1e) (ReplayFast.packedGroup 3 0x123ca2e5125ac2e24bc85094d5224a06ac90b8927095a3944b0a83a5108e212442595252da24a24495847508ba4b1c1d290b7124e21242a8926529da49ac80d85f5293619c42828e73278149ae4938847074a49ac42d931d24ba48bc90652c7a58e6432b68d217124e4284b0b96151092212ca9294d5224a06ac1d284ad108e5b447289413125e4c3ca76925528be3d3c9f4966f08e20c241858f47260a51d46fc8ea100624e34ad7969d3012401482190df24f2153470b910d2a464424819913f1f7a20e4084911b1d395856a09892f2142585c6c897632c2e228ca6a9125035612b4932961511224284793900f2826)) (q (ReplayFast.packedGroup 2 0x5ec4c318e7b125609cc7af86a70d4a645444897f9116222b4806982d11423ab49b6922321d65c527afc927125e15447af945d25764c4c2b784fd30d55ec6493892f0aa25ec4a4d92bab133428490b84ad124e5354497912512525d3c2a890472826585c6c894ed03560e94424884b3132522c85b949b2a4a) (q (ReplayFast.packedGroup 1 0x36447dd838d095a5d8c8509413125e585c6c894d5035641d418683093132485c493912512525d3c2a8904706ba4994a76948b216e388488b917f0fd2) (ReplayFast.packedGroup 0 0x475095a4284a09892f2c2e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x840000000000080900000000000000800a0084000001820200004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x840000000000080900000000000000800a0084000001820200004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x840000000000080900000000000000800a0084000001820200004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 45, 53, 59, 60, 86, 91, 101, 103, 115, 172, 175, 183, 230, 235] 0x840000000000080900000000000000800a0084000001820200004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
