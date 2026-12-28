import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1aa34c4a855)) (.fork (leaf 0x108175) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x16e2d459833) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1de39c71867)) (.fork (leaf 0x17e27c4b81f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xb6d66234)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b632c4d85b)) (.fork (leaf 0x14224447889) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xda19426845)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1762bc558a3) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xd5da4346)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x18628c41803) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x102145) (leaf 0x18620c21803)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xc758723e)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e639c728e3)) (.fork (leaf 0x13225c4a889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1de2bc5382f) (leaf 0x145e84506))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xe2dbe37a)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 1 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 10 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 6 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 14 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x102a03) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x4f01e)) (.fork (leaf 0x1722d4598a5) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d239c728c9)) (.fork (leaf 0x1822844f821) (leaf 0x126645488))) (.fork (.fork (leaf 0xda19422825) (leaf 0xbfd782ee)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16a2644a893) (leaf 0x10e615266))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1762cc4d83b) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1622bc5388f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xdcdb224a)) (leaf 0x1de33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19a2444688b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xda14426845) (leaf 0xbe16c0f81b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1de39c5786f)) (.fork (leaf 0x1622a453889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xced96242)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ca38c52865)) (.fork (leaf 0x1b62ec4d893) (leaf 0x118629450))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1f63cc6d8d3)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023e4748b9)) (.fork (leaf 0x1622bc54831) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe7dc8250)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 4 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 12 6 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 8 6 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 15 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ea3646a855)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12c828))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x2023e460881)) (.fork (leaf 0x1762dc598a3) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13a844))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xbbd702de)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1a22c448889) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe615429813) (leaf 0xea1cc32863)) (.fork (leaf 0x17e2ec5589b) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xd9dac248)) (leaf 0x1de3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x13623445883) (leaf 0x130830))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e2dc4b837) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1da3345686d)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xcad8e240)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b22844c889) (leaf 0x13683c))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1be35c678c7)) (.fork (leaf 0x1822fc5b8af) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x1288a0)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 3 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 11 7 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 7 5 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 95 [96, 91, 87] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ee3646b897)) (.fork (leaf 0x1021fc3783f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x610a212422843084)) (.fork (leaf 0x1ea2e45a895) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d239c54869)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc357f2fc)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1de2bc558a7) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xdfdb824c)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x19e27c4888f) (leaf 0x106605262))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1822e45a899) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1d22e454889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xd259d338)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x17e2844f81f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xce19431843) (leaf 0xb2d5e2ba)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1622b454831) (leaf 0x14685c))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0xeb5cf252)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 5 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 13 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(prev h 9 6 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 0 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 16 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfe1dc39867) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2023fc7e881)) (.fork (leaf 0x1762d459833) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ce38c53867)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xb8d6a236)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x16224446889) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xba16c2a853)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f63cc59873)) (.fork (leaf 0x1da2b4558a5) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xd7da8248)) (leaf 0x1a233c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15226444809) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xce12423843) (leaf 0x19222424809)) (.fork (leaf 0x1722dc53837) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1da394668ad)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x120810)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1e6394718c3)) (.fork (leaf 0x1422644a889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x17a2d45683d) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe3dc037e)) (leaf 0x1e234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 2 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 11 3 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 14 6 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021f43685d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x72064)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1c629451883) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11e80c)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1aa2d44a815) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1be35c4f897)) (.fork (leaf 0x1f62ec5583b) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1de2fc588af) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x10616d) (leaf 0x12689c)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1f23646a899)) (.fork (leaf 0x13e2444788b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x15a29416825)) (.fork (leaf 0x1722dc5a899) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x2023c4748b1)) (.fork (leaf 0x1722a452889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xd0d9a244)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x11519b) (leaf 0x1378be))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xb0d5a2b2)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1622bc48831) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe95cb252)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(bitC h 53 0 2 (by decide)),(pinD h 13 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 9 3 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 0 2 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 16 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1aa3144a855)) (.fork (leaf 0x1021e43b875) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x85)) (.fork (leaf 0x1e62dc59893) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x14227c4c821) (leaf 0x125643484))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xbdd742e6)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x13625c49883) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x2023e440879)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xdbdb024a)) (leaf 0x1be33c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b235c64859)) (.fork (leaf 0x19626c45883) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xa212422809) (leaf 0x4207c0e81b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x133e604be))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x121892)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d239471865)) (.fork (leaf 0x1b627c4d893) (leaf 0x11762744c))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1e22c4578ad) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0xe6dc6250)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 3 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 12 4 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 15 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x14622c41803) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xca15426845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f23a4728c9)) (.fork (leaf 0x16a2b4528a3) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x11f80e)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ea3945a875)) (.fork (leaf 0x1de2bc5582f) (leaf 0x144e82502))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x12781e)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b634c6585b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x132834))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1f22e45a899) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ea3cc59873)) (.fork (leaf 0x15e2b45588b) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xd45a1246)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1d239c71867)) (.fork (leaf 0x13e26c4b81f) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xb4d62234)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xf21d432855) (leaf 0xed5d3254)) (leaf 0x1e635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 10 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 1 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 17 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ba3646a895)) (.fork (leaf 0xf21dc39837) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762d459893) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ce38c638a7)) (.fork (leaf 0x17e27c4781f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xb7d68236)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a224447889) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xde19c27847)) (.fork (leaf 0x17a2ec5583b) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f63cc71873)) (.fork (leaf 0x1762bc5582b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x124818)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x15224444809) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x107145) (leaf 0x1322240c809)) (.fork (leaf 0x17e2e45b897) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xc7d8830e)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ce394718a3)) (.fork (leaf 0x1722644b889) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1822f45a8ad) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17e2bc4782f) (leaf 0x146685508))) (.fork (.fork (leaf 0x1021c43786d) (leaf 0xe35bf37c)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 2 2 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 6 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(prev h 14 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021f43a86d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x5b036)) (.fork (leaf 0x17a2d459895) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d239c72869)) (.fork (leaf 0x14e29451883) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xc0d7a2f2)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x134838))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1de33c5788f)) (.fork (leaf 0x1f62ec5589b) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1622bc5382f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xdd5b324a)) (leaf 0x1de37c6784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f23646a8c9)) (.fork (leaf 0x19a2b44888d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x14227c1081f)) (.fork (leaf 0x1822e45b8b5) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1de33c5786f)) (.fork (leaf 0x1d22a453889) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x122814)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x1ea3cc728e3)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822c457831) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x129822)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 4 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 12 7 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba3544a855)) (.fork (leaf 0x1ee1dc33837) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x20238460881)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1822844f899) (leaf 0x124e42274))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xbcd722e2)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x12e25449883) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xee1cc33863)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x12589a)) (leaf 0x1de33c658c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c23646b859)) (.fork (leaf 0x13623c45883) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xa212423809) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ee2dc53837) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xcbd9031e)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d2394718c5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1822c4578ad) (leaf 0x14968b288))) (.fork (.fork (leaf 0xee1cc29833) (leaf 0xe65c5250)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 3 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 103 [101, 99, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 7 7 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(inc h 15 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x640a813024043084)) (.fork (leaf 0x1ea2d452895) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13c848))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xc4581300)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16e27c4b893) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1de2fc578ab) (leaf 0x144681286))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xe05b9370)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f637c6d85b)) (.fork (leaf 0x15e27c4788b) (leaf 0x107607262))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1622b41882d)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x123816)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d239c718c7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x138840))) (.fork (.fork (leaf 0xd619431843) (leaf 0x11a804)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x1e22c456891) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x12a8a4)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 5 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 13 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b235462855)) (.fork (leaf 0xee1cc33837) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023fc70881)) (.fork (leaf 0x16a2cc51833) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1ee39c53867)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xb9d6c236)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x16228448889) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x20238440861)) (.fork (leaf 0x17e2ec5989b) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e634c59873)) (.fork (leaf 0x17a2c4568a5) (leaf 0x141852))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd8daa248)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b235c6a899)) (.fork (leaf 0x1922a444809) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xba1340e80d)) (.fork (leaf 0x1ee2e45b837) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1da3945686d)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc9d8c240)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1e639471863)) (.fork (leaf 0x1b22644a889) (leaf 0x11562326a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1da394668c5)) (.fork (leaf 0x1822fc5d8af) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x148689288))) (.fork (.fork (leaf 0xea1cc29833) (leaf 0xe45c1380)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 2 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 11 5 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 7 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(prev h 14 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1021fc3b85f) (leaf 0x12e82c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x79072)) (.fork (leaf 0x1722d452895) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1c629c51883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc2d7e23c)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ae2644b893) (leaf 0x110619430))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1622bc4782f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xdf5b724c)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1be3746d85b)) (.fork (leaf 0x19e2444788b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xee19c1b827)) (.fork (leaf 0x1722dc5a839) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1722c454889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xd1d9c244)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x14227c4d81f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xb1d5c2b6)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1822c4568a9) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xf21d439865) (leaf 0xea5cd252)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 5 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 13 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 9 5 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 0 4 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 16 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021e43a839) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xa611421803) (leaf 0x87)) (.fork (leaf 0x1e62ec59893) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1c22844f891) (leaf 0x125e44486))) (.fork (.fork (leaf 0xea1b432825) (leaf 0x11d88a)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1a626c49883) (leaf 0x10de14266))) (.fork (.fork (leaf 0x103153) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762cc5583b) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xdc5b124a)) (leaf 0x1de33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1f23646b859)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd214424809) (leaf 0xba16c0e81b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1de39c678af)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xcdd94242)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da39471865)) (.fork (leaf 0x1b627c4d88b) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1fe2fc5d8af) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1822c4578a9) (leaf 0x1458da))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0xe75c7250)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 12 5 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 8 4 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 95 [93, 87, 127] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 15 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x14624c41803) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x12620c09803)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1d239464869)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xc658523e)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023846c8a1)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1822f45d8ad) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1de2fc578a7) (leaf 0x145683504))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0xe25bd24e)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b634c4d85b)) (.fork (leaf 0x19e2bc4780f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1f22e45a839) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f63dc79873)) (.fork (leaf 0x1762b4558a3) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xd55a3246)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1ee3a473867)) (.fork (leaf 0x17e27c4d81f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe619431823) (leaf 0xb5d64234)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023f47d8bd)) (.fork (leaf 0x16e2d459893) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0xee5d5254)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 6 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 14 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 10 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 1 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 17 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xf21dc39867) (leaf 0x12b826))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1762d4598a3) (leaf 0x150e9a532)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ee39c71867)) (.fork (leaf 0x1be27c4b81f) (leaf 0x139842))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x11b806)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f636c4d85b)) (.fork (leaf 0x16224447889) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xea1942a845)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1762bc5588b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xd65a5348)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x13224444809) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x105145) (leaf 0x12222408809)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13d84a))) (.fork (.fork (leaf 0xde19c23827) (leaf 0xc758730c)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ce394718c3)) (.fork (leaf 0x1422644b889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1de2fc5788f) (leaf 0x146685286))) (.fork (.fork (leaf 0x108a0f) (leaf 0xe35bf24e)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 10 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(prev h 6 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 14 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x104a07) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x5a034)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d239c728a9)) (.fork (leaf 0x1c22844f821) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xc05792f0)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1aa2644a893) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1f62ec5983b) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1de2c4578a7) (leaf 0x14167b284))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0xdcdb2362)) (leaf 0x19e31c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1c23646a899)) (.fork (leaf 0x19a2b44688b) (leaf 0x103e00260))) (.fork (.fork (leaf 0xda17426845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1722a453889) (leaf 0x13f84e))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xcf597242)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ea39462865)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1d239c728e3)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1822c457891) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe7dc838e)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 4 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 12 6 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 8 7 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 15 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b23544a855)) (.fork (leaf 0xfe1dc33837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023c460881)) (.fork (leaf 0x1762dc59893) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xbc5712e0)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x340580a012223846010) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xde1ac33863)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13de74282))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x12581a)) (leaf 0x1a233c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1c23646b899)) (.fork (leaf 0x19623445883) (leaf 0x1308b0))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xba1540e815)) (.fork (leaf 0x16e29c4b837) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e23bc738cf)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xcb58f240)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1b22e44c889) (leaf 0x1368bc))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1de39c678c7)) (.fork (leaf 0x1822fc5789f) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1622bc568a9) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0xe5dc4250)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 3 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 7 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 95 [96, 87, 79] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 15 3 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1be35c69897)) (.fork (leaf 0x1021fc2f83f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2402803004003004)) (.fork (leaf 0x17a2d452895) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e23a4728c9)) (.fork (leaf 0x15a2a4528a3) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc3d802fe)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be35c6785f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1da394568a5)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17e2bc5588f) (leaf 0x143856))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xe05b924c)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x19e2bc4888f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xde1ac1782b)) (.fork (leaf 0x1822e45a839) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f63d479873)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xd2d9e33a)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1be2844f81f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xb355f2bc)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1822c456891) (leaf 0x1468dc))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x12a824)) (leaf 0x1b635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 5 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 13 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 9 7 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 0 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b235462895)) (.fork (leaf 0xfe1dc39837) (leaf 0xf15db256))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023fc78881)) (.fork (leaf 0x1e62d4598a3) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ee39c63867)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xb956b236)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1a224446889) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xb615429813) (leaf 0xea1cc2a853)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e638c59873)) (.fork (leaf 0x1da2f4568ab) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xd85a9248)) (leaf 0x1a233c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19226444809) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722dc4b837) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1da3946686d)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x120890)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e6394718a3)) (.fork (leaf 0x1722644a889) (leaf 0x114e22442))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1ba354668c5)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0xe45c124e)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 2 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 11 4 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(inc h 14 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1be3646b897)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x73066)) (.fork (leaf 0x17a2e45a895) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15629c51883) (leaf 0x128649276))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11e88c)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1be36c6789f)) (.fork (leaf 0x13e2644b893) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x17e2c45782f) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xdedb624c)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b23544c859)) (.fork (leaf 0x15e2444788b) (leaf 0x105603262))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xde19c17827)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x2023c4688b1)) (.fork (leaf 0x1d22a452889) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xd159b244)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x14227c4d897) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xb155b2b4)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1e22c457831) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe9dcc252)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 13 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 9 4 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 0 3 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 16 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021e43a869) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x7)) (.fork (leaf 0x1e62ec598a3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1822844f891) (leaf 0x125e44274))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x11d80a)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x16625c49883) (leaf 0x10d613424))) (.fork (.fork (leaf 0x101153) (leaf 0x2023f44087d)) (.fork (leaf 0x1f62ec598ab) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0xdbdb035e)) (leaf 0x1be33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1f23646b899)) (.fork (leaf 0x1962ac45883) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd212422809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x16e2bc53827) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xcd593242)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1da394718a5)) (.fork (leaf 0x17627c4d88b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x17e2ec5789f) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1622bc56831) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0xe6dc638a)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(prev h 12 4 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 8 3 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(prev h 15 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x18622c41803) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x11620c05803)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x11f88e)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x116a2b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13583a))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1622bc568ab)) (.fork (leaf 0x1822f45d8b5) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3545a875)) (.fork (leaf 0x17e2bc5388f) (leaf 0x145683286))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x12789e)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f636c6985b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xee1cc1b833)) (.fork (leaf 0x1722d44c839) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f63dc798e3)) (.fork (leaf 0x15e2b45582b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xd4da2246)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1be27c4d88f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe619431843) (leaf 0xb5563234)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023f47d8dd)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0xeddd4254)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 10 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 1 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 17 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ba3646a855)) (.fork (leaf 0xf21dc33837) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ce38c63867)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xb8569236)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x14224446889) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1a233c2884f)) (.fork (leaf 0x1f62f45d89b) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f63cc69873)) (.fork (leaf 0x15a2ac5288d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x124898)) (leaf 0x1de344678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19224444809) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x15222414809)) (.fork (leaf 0x17e2e45b837) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16a2b452825) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xc8589310)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ce39471863)) (.fork (leaf 0x1b22644b889) (leaf 0x114621440))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x144858))) (.fork (.fork (leaf 0x1021c436869) (leaf 0xe3dc024e)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 2 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(prev h 6 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(inc h 14 6 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021f43a83d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x5d03a)) (.fork (leaf 0x16a2cc52895) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16629451883) (leaf 0x13b846))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xc157b2f4)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1ea3545a895)) (.fork (leaf 0x1762ac4d83b) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17e2c45788f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xdd5b3364)) (leaf 0x1be33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b235464859)) (.fork (leaf 0x19a2b44680d) (leaf 0x131832))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xda19416825)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x2023c4778e9)) (.fork (leaf 0x1622a452889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x122894)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3343685d09e13826c4901a) (leaf 0x13783e))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1ee3cc738e3)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1e22c457891) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1298a2)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 4 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 12 7 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 77 [78, 79, 73, 93, 109, 13] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ea35462855)) (.fork (leaf 0x106a0b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x5)) (.fork (leaf 0x1e62dc598a3) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1c22844f899) (leaf 0x125643274))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xbd5732e4)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ba3546685d)) (.fork (leaf 0x13625449883) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x2023c440871)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x13e675282))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xdb5af24a)) (leaf 0x19e32c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f23646b8c9)) (.fork (leaf 0x15626c45883) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xd212423809) (leaf 0x13e25c0f817)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x121812)) (leaf 0x1ba3346588d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d2394718a5)) (.fork (leaf 0x17627c4d893) (leaf 0x11762726c))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1a233c668cb)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1622bc56891) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0xe65c5388)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 3 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 12 3 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(prev h 15 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ee35c63897)) (.fork (leaf 0x12622c41803) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e23a472869)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xc4d82302)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1de39c578a7)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15e2ac4782f) (leaf 0x144e82286))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xe0dba24c)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be36c4d85b)) (.fork (leaf 0x19e27c4788b) (leaf 0x10760740c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1722d454839) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1762bc568ab) (leaf 0x140850))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x123896)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1d239c718a7)) (.fork (leaf 0x1be27c4d897) (leaf 0x1388c0))) (.fork (.fork (leaf 0xd619431823) (leaf 0xb4561234)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1161fb)) (.fork (leaf 0x1622b448831) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0xecdd2254)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(prev h 5 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 13 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 1 2 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 17 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ea3646a895)) (.fork (leaf 0x1ee1dc39867) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023fc60881)) (.fork (leaf 0x1e62d459893) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xba56d236)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1a228448889) (leaf 0x133836))) (.fork (.fork (leaf 0xe615429843) (leaf 0xda1ac32863)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1418d2))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xd95ab248)) (leaf 0x1be3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b235c6a859)) (.fork (leaf 0x11e23445883) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2dc59897) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13e84c))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xca58d240)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e639c718c3)) (.fork (leaf 0x1722844c889) (leaf 0x115623444))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1822fc5d89f) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x148689510))) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x128820)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 2 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 11 6 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 7 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1b235c63897)) (.fork (leaf 0x1021fc3785f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2102202402803004)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d239c64869)) (.fork (leaf 0x1c62cc51883) (leaf 0x12964b276))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xc357f23c)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x16e27c4c897) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1f636c5d89b)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1de2c45782f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xdf5b736c)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f63746d85b)) (.fork (leaf 0x15e27c4888f) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xda1ac1682b)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee3d479873)) (.fork (leaf 0x1d22c454889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xd1d9c336)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x17e2844f897) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xb255d2b8)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14d693524))) (.fork (.fork (leaf 0xf21d439855) (leaf 0xeadce252)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 5 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(prev h 13 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 9 5 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 0 5 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 16 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12d82a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x4e01c)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1f23a4738e5)) (.fork (leaf 0x14227c48821) (leaf 0x126645274))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xbf57723a)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10de14426))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1da3345688d)) (.fork (leaf 0x1f62ec5989b) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17e2c4578a7) (leaf 0x142854))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xdc5b1360)) (leaf 0x19e32c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1b235c4c859)) (.fork (leaf 0x15a2444688b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xba14426845) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1de39c6786f)) (.fork (leaf 0x15229c52889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xce595242)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ca38c62865)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1ee3cc6b8d3)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023e4748d9)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0xe75c738c)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 4 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 12 5 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 8 5 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(prev h 15 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x18624c41803) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x14620c11803)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1d239454869)) (.fork (leaf 0x16a2b4548a5) (leaf 0x12d653278))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0xc6d8623e)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x17e2ec578ab)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15e29c4782f) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0xe2dbe24e)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f636c6585b)) (.fork (leaf 0x12223c46889) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x20230440841)) (.fork (leaf 0x17e2f45d89b) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1762b45588b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xde1b43582b) (leaf 0xd5da4246)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1de39c718c7)) (.fork (leaf 0x1be27c4d81f) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xb6565234)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x150699530))) (.fork (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xee5d53a8)) (leaf 0x1aa34c62895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(inc h 6 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 14 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(inc h 10 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 1 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 45 6 (by decide))⟩⟩,⟨⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(prev h 17 6 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x329a14dc7ab15ae1ea214cc715134a239a147ca2b04ae0692146c7fb02850a160ad841e80e301c425f8a248507052c12a871f0f6101a64d4806884f711942eb859a84eb20e4088883e84e328944e7865684df054430585390a6109ae4d4899084d315542e342678e5220e2132c84115aa20fa131c9cb0fba20e2130c9e71346253c4ff425f8cde095212ec6c50d8e28e212dc7ad15a61ec212cca2d132e2b844c94257919e23440a142558f7a1edc0a5425388ca1ef43bf424f85fe091620683e0848710444ed8a248477212411d4241911a221c51c423f859a0adc11ec293052a04f2109c213104208ee426814a8447172c10f8a2b05fe0ed41c5406980d218e2110c55511a214c210fc5d1156e172a10ec40d081e197210dc0dd01be052210cc9bb13520f9a10bc7db0fbe050a0ddca25037629b40db403d807a0b3450f421585ca21244214213903a0454410421185160a1c09e420d85220a3c09e420b9d9a3b720b7c16f1a1d081e0b78d0c840b05bc68541fd82de34220fdc16f1a0d032e0658c1c83f3032c60d41f7819630620f9c0cb182d07be0658c1482c7058c60741ed82c630320f1c163181507860b18c0883bf058c603416582ca2fc20eec16517dd07660b28bec83af05945f541d582ca2fa20e5c179171d070e0bc8b8c837f05e45c541b582f22e220d9c05316d905c60b88b5c835b05c45ad417382e62d3a0bec1731699059e59f817d02ce2cc20d4c17d165900f6254803c834b28ac4e5872d121d068616382b6833f174455285ce807b287c01e80b283330ec41de8a2b032f153c2e741958ba614fc2cc41818a36147451c417f94521c4449088ea82f7053c25287e7093d05d60698a2082df340c0008d0482db2fcc2a38bf482d3199433386690cd6052c3e987d5147105965f2815117cd058e6018c05023f156c2ae8a25023e28aa0b0cbf314d22fd20afc57b1841032e6088155182503065dc80c11775002e0058bcb17722eec0af800b02d605e45e580cb16fe2e3c5d0800b179a2ea45d9415f9726298c5ca40cb97762ee45ba8a5716ed002e0bf80cb02f22e440b58b8302ea2dcc0b88b6302c605840b2816902da057c0058edb1db22bca005c00b1601057e0af8b0e82db05b458c416982d22c9a0b2c165166d05860b08b4682c705bc5aa40cb82f205ac029817102e62e945d38b93172a2e3c5bf8b8116ea2ddc5b78b5d169e032c0b38163165e2cc45958b1f00aa2c72065cb3f16722cec065817a82ff2ea45db417d82fa2c6c0a68b1c82fb058c58f417b89ea28820bccb8502a62e1a0b5c05302ea2dc2029c17902f605ac0b3816316822d0c59d8b2f16622cac58f8053163905ee0b98b5082f305c45af417582ea05cc0b78b5282eb05c45b041739692000c5a5417196ae053c5ac416f82c205ac5a2416182ca058459a416582d20594592416982da05a458b416d82da05bc76c8ed715e105be0058afe82db057c586416b82c2059c599416182ca0584591416582d2059458a416982d205ac76b8ed515dd05ae0058afc82d3057c585416782c2058c590416182ca0584589416582ca059c76a8ed315d9059e0058afa82cb057c584416382c22c440b181651da23b3c574416580162bda0b1c15f160905860b081631da63b44575416380162be20b0cb0702bf286c581400b942e2bd2004c009153a002a0aec0091536002a0adc0091532002a0acc009152e002a0abc009151a002a003c00914fe002a002c0051492001a0aac005148e001a0a9c005148a001a001c0051486001a000c0011482000a0a8c001147e000a0a7c001147a000a0a6c0011476000a0a5ca1d143228d20a4ca1b142e28ca0a1ca19143a28c209eca17143628ba09cc00b142a0022099c00b14260022097c00b14220022096c00b141e0022095ca01001504a64fe800a824f27ec005412593f2002a091c9e3001504864b4800a823b22f4005411b8e82001a08cc73d000d045e39d8006822b1ce400341138e6e001a088c735000d043e3998006821b1cc4003410b8e02000a084c6ff0005041e37b8002820b1bbc00541038dd6002a080c571000d03fe2b7800681fb15b400340fb8ad6001a07cc569000d03de2b2800681d3158c00340e78ac2001a06dc55f000d03462698006819b134400340c9899e001a063c4cd000d031626580068173132400340af898e001a055c4c5000d02a62618006814f130400340a38936000a050c4990005021e24b80028107125400140818922001a03fc48f000d01f6246800680f7122c00340798912001a03bc487000d01d6242800680e7120c00340638902001a030c47f000d017e22d800280bb1164001405b88ae000a02cc4550005015e229800280ab11440014053889e000a028c007089a0012027c00708960012026c00708920012025c007088e0012024c007088a0012023c00708860012021c00308820002020c003087e000201fc003087a000201dc0030876000201bc0030872000201ac003086e0002019c433001100c62128008805f1064004402d85d20022015c21b000100a61098008804f0484002402581fe0002011c07b0009008603b8004803f0154002401d809e001200dc02500010066002801d000d005e002801b000d005600080170005004e00080150005004600080130005003e000801100050036000800d0005) (ReplayFast.packedGroup 6 0x10ae0ae842a816f02dc50f415382a61352257c0010449124e001849282af055c45f432b865628a2255c1550ae5128e0a78064817702ec50f40b38166287a05ac0b5143d0cce1998a2886530ca4514432f865e28a21a9c35314550d461a88a2a869f0d3c515449f82a214c20dbc1b7144906e60dc8a24893b23b4514449b91de28a224cc15d13fd125e4c98a2c892b265c51644918012281a247c98f1459123631c8a22891723945144489933228b2243c995145912164c88a2c819f033c51043e387c628b2241c50d144112060a7849e88ff141c51044718a122882226c50b144110d6004843483b3054430681870a62154c51241bf8bb225142cb4173945225241e383b2811b07640468bd917b62f445e78ba9143e03945dc8bbf175a05cc5c98099172902360df8bb9089a287c5d48bad02e62e4c0468b948713371c1c48dc8813b027404d813c88bb0b4444582b884c71cb4131445b93e60ad222ccc510bb6314a14cc2991451115e45587470f611156004843481ab03545104453829a1d2423c845c832f174c0cb4451843e039c2eb814a887310e459e41bf837e2f0a1c9c3931d41113e1c98e9e889b06fc5e2442d885a2da2210c42116f1112e38a8897103911261688715104909f66bb827d1af1111e652866d194d11166e3884f1b91110e36d846f0ba111060028148887f33a40b58ce6887b32cc65a8ca5194e326453e8c90887735dc3df8d788833195c51243b5856a297415e40b1943e02cc52c80b0869b27444e58a2b05c309341a9428192be0ed45154271847a0faa122c2550832052a104c84b108e28e2101c7dd0fc2070e1228a2c836712a450f80bb149a02da0c7ca25097609c20bcc4630ef505ae1018209144a1b9451041658322063c09e416385be0b8451084bb0a0d05862ac85c6819728a41798397065503061a68a2a817f053422e40a5944a1544333865a80a735dc1408d788017058421d80cb02c605c46008165038606cc005805302d605e45f08bcf17c62e4c5d480bf17262f3c5b280a5143d02fe5b68b8101822e545c98bd1179e2dd45bb80bf09d62882060cb8f16fa2e345d18bb301822f1a0d9c1b3173a2ea45d841c39752070c5d98bc900162f8a21dc15f1855058661e8c3b08760584616443b82e22ff40f681f903bb057c614417183ba10ec0df8bc902e2070c5da443b97be06fc5e18bb917762f745e88a65179d06fe0b88ba9176105ce0b38b9882e3059c0d98b9e82cf06fc21d843d02e205cc21c8166887b10b45b5443b88422dea21ccb3908fa2cea21bccf5000e33da219cd35000a34da218c431144238141728e068863381445b8e06879b0f345148e73129639c21e6ce71073639ca1c9c3931d3a0f3474d4393872628b2217cebd02ba3afa0e5cec500123b1a0e1c1b31746072c210816b16fd06ce0e1842f085a06ca217c42116f910b65b28a2309522d9a214cd270e5e34a2213c1b11449109651189a70847151431c442196ea01c45bb441f9ae236146c38d771af235ac5438d62883b153c2e6441b9452044c08688e488331c3c3c144178efa1e0c232810d0295103e1e6896f07d11006334866704a90ffe000822f04490ff651185451446269c364863e87ef18fc51143f38a8a18fa1f7c7c702950f9616482d10fd6129438b881c87bb047c038865303610f6e51180e901b618ea040c5cb01ce02040a543d7944202bc066850887ab0f4c33882a881cf171c07385ca87a719d433c825487a30ec41c543cd87ee0f1c51443c987ca28b21e3c9b914450f1604f82df057100e610d803901690e761c8839d146d0f0e3968842817b086c0a4803901790d760458a20861b0d6c1ae81488127023c049813c86170c34185813c878322dc51043bd8fa21f5c0a543bb8e2a222c3f289a510390ee6510850b0152141a1d9c8e714510a7e421829f10710ea672b89251cb10e9e433886b02950e962f18a38839332940e48ca6874317d42f98a38851b1ff4146439f8e96050a1c9ce9b13563a721c6c5cf154217321c4c85f10b2052a1c3c54111e10c9e4568326870b315c63643838aea09a21c0c70f02950dfe394837990862aa441e40d781ae28821bbc72d12ba0a6a1bac84315562102193c6e7064d06661dd819886e7029c05c850c86e33a140ac8e8681b328840ff80d8853f02bc14f436f9cae3964497893102950c6639689cb06310db606c8a2086d7052c387882486d3229c132436785de28a2069ca2114aa034a1b2c993159226621b1c2b915120ad2038c071097a28821b0cd9b1b5d0d5670981571c290cc6753833086972a2c1f343398cc2289219bc2f307c5056e0ad8eb08663056c757432d8aea1554137432793da281a192c91514550c862868aa10a1d064e51281931446199c330431d94562444573891485d3272c174431b8a82052a18cc2ad10710c4e38f88408623180c298430f8f760a92181c5770d9a0c062ea85ce85ef17542ec8a3885eb395c1af8e5885d71ecc55287b085d31cb441c42e78ef62b5c3bc415b9d56056c75642d38ab2243a165c61d0c36050a156c7f705590b0e3dd89450ef90ace51287ef04e2273c13a865d01d2052a157c55302850ab63fa81428557171c55d85c885531ee43dd8a38854f164c55d8590854b26fc4e38a3885471c943d442a190822b7c41d429f8236052a14ecca50382)) (q (ReplayFast.packedGroup 6 0x17b44ed840f043a15340c9421d847608722f6ca25107e17b4266417382e60e3c1f68a36843b084c4128373070100b6167802d145a087416f8a21030e289423d8162843b288c1f183e1005e025c16f8a2105ba17cc516824305be2884459824f144a12ec0b1821d107e11bc2f645f39456179c2f78a3702e60eb41c7838a82e728a438a854502e517be0f281f103b517b6333823a8bd715340c945e9829608ec25388228bcf28942ac84bb13ae10622f2ca21013e07fc06740c5891a03141fb4095936e112a048c091012a04f21f7c3ef0cee19ec2f243ef8ce619ec33e867707de28e22f2c7c90295178e0a18583017d177e2a884d48bbb1afc2edc5770d71160e2c1858102851716098813c8b87255c2ec85ca81031ea43d6810f010117062bf857d028516fe23180be8b7b12944db871507a116ee0a582550e421eca08bc49d022e0eca2dcc543099d16de46188c5028516d638584c68b672484491814a8b5f0be417682ff1452269c24245ad94e60e2a116c22d095d16ae0c6818b02790c2611884ae860f0c24183813c8b530fd41f545a7872e28a22d2c4d70901167e46488cb02851646464858f8e4a131a1e8c88b103909861cb82ed07a10576447815d0d8e098205dca1f0176294c05a406b80d602da29ece351c9108167138df7040914ae6e68de08a4f10b46de45239b4636f2290cda31b6d144e6be8d9283c7078c6b345119aa6359a21bcd531ad910ce21b84328a1f32ac660450d9956331a285c15f192913e663f8c9489ef31fc64d408f811e31b200cc019189113ce6188c4889d330c462144498872148c6f14439885e14846e7442f885a144c6dc442d885a14446d2442d8852143c6ca442983f614346bf41fb83c6142c6b441e3885206d40f181fb1a3110a62148d54836b0c440da84f919b10c460f784f7198507be0ef84f31959077e0af8449192d057e0af84391901057e047842f18dd023e01c81ef18b100e600c81df188900660ea815f1865005e00c8017143e022c01c4065829e023c033818500c905462c088c502a2155429e8310879b1b1c0ae8895129e26d44ff41a9917613a20b3c167177e06a42168bd683ab059c0ea83cd17810e4e293839286e30dc4295458d8a4e14aa2c5ce531cc9162672a8e628b0f394c73145739c5e390a2b8ce2f1c8115be6f685248adb370c6ed456b9b8a37622b4cdc31bb1159e6cd8db08acb35cc6c445639aea36222b0cd751b15157e0fe8d5e8a1314246af416f999a05ba2aecccf02dd13fe66784fe8ab7328c65b4537994232da298cca3197114be63a8c8a83f331dc646400b801631920f6c00b18c5059e0f68167173507b65cb8bae83973acc0e541dd9d663ae2046c08d189906b60468c4a801702340058c4e82e306b461a408d8a5e07740fc81ed011a05c45ff452f835a30e2296c1ad186d072e75b81ca82b73aa40ad43939d320e4a295ce970725113e74a844e8a533a4c22743719cde0dc2293ce6d06e110867358420883b39a420e45259c020c12218cdfd040d0d566fd8355086238321aac3551c35148e6e585219b6a144e6d085119b22143e6bd850d9aca142e2148d5083fb348c0fe45099a4a07f20fbcd2103ed141e68f81f683e734740f945039a3607ca219cd1703c510a60fd8503086634542148d2a886710cc69c45039a8635120b7cce302dd13fe672816e83c333840f044fb99be07820ebccdd03ad10fe66d81d6886f335c0da41fb89f207ec21b8cd5087e33aa21bc43719f113e665f84f7995213ce649844998fa10e6635842f98aa07be62081df82be30ba0eacbd50351057e216815f03de077c5fb8bd303a9057e0af8c22885b2ef41e6cb97175505f6595817c84172ca40be41cb8416072c2178ec28397072c765420b84160f342178ec0879b072c764437186e23a0c1e68e7886e30dc4746442188423a041e68e7688430dc4745441d883a39fc1e68e74883b0dc47444305860a10c4708430586aa387a103c2070862383a103c3551c39081610284311c1508161aa8e1883fb07f410284291a6508162198d4083fb350c6a641f783ee07f42148d3083fb10cc69f41f79a86352a0f9c1f303ee10a469741f7886634f20f9cd431a91078e0f181f3085234b20f9c4331a75078e6a18d4682df05bc0f1843f19e5078e21b8d0083c3081c0f0843f19e1078621b8cfe83af08140eb843f19dd075e21b8cfc836b07f40da843f19d906d621b8cfa835b06b40fb808d17f6078a0d6c15f184d06a60d481f303c2075c5fc41a982be30920bec1b5084210b40d6817d035210e217cc30514560be44638a28882339ec1408e7c874b212c42383a504750f062068411078628aa1a3c0010e9e1c9c38143418592269422443278ba61072172c32705ca0f02193c86d057502160a7808500de0192112c001045e0bc4112400980120c9a0c9c187032506c65128341068e06c2110c1510441093e1278a2c89df1384302817a89db288c3208aa70c7d0fa6373800912c622e450340d787d228b2069c0d301ad0dce1b98a20865b234419643e787ce28b21f0c3e1145913961f48a2c86930d2451544d58cbe2892269c65b1449134631e8a22899f18ec51144cd8cba2892265c6591449132600386f2898f0004381415982b225b2262c8e91451130e4888a2a898300143a144bf921e28aa25ec9171455) (q (ReplayFast.packedGroup 6 0x28821ebc3d71041139e2e985d10af5107e51286670bbd0fce0f583f3144504a61ed84a50285040e0818129147103d651181eb0a7e0fda077cbd1179e03bc07a81488353127c0a1416381f60fda017c14b04761c7c422402d812e00b445982b4805b025c01682b7059a225c0b1802f027e0ed423285d705be2884237857b0b96087c140838b145625440e1877d144a12ec31e41278cd628e2091cdbf1ba904166ea8de8805b025c01682cd056d00b604b802d11660ad2016c02f0f7a28b40b183e1048600b409f82eb08e61cb43d68a2b0256255c0e189f508ca175c51289f7092606a408287bd08e6175c1758725097612e420f85b10c661742082c83f099a0474091810514720494093877c883f025c2734207912e105a0b1c02f145a025c0c38a25040e058c15b8897076a22cc16f8a21097618f403087810efa1c5451485e7073601dc5154163805e025c0b182b7112e105a03bc3b10715018603b806108e1081e04b82cd056d058e04b88b3056900be511813f083e0f841f1802f145a090c04b8207056e0b3444b82c9059e0b144dd836b0bee17bc2058a37075a0ed41c5817302c622cc2e4441f812e0adc44b82c9145a18445114207812e081c45982b4840f04fc1038a2307c228b42fa8623083e28b41f082430bee174c0e18a2b0a9e25742e7857a883f0a0c55281f8860b1c7c42181190f6507ce0f982c3847620fa103ca2d012e288c1da82b711660b242f541f984aa052c0fbc71f0f6507ce55584b30c31078616482b683af1c443bf402d812e00b416682b6805b00b451140798b2601e42cc402d812e00b415b88970c9a184c1da813f05be28842eb846f0af6087c51581c3144a12ec32041b595621652016c64d07c60f84309802d012e38846ee82c3036a22cc15a41b58f7a10ec6b18a2d04863a946a78db31d222e4c6348d8f197a399c2088135185a05b4232817102fa0234005813f187e11cc175863508b2175c623825b092620bc5148e3318be316c5158e4709d637241e083f518e631c417a8a2117762ea45128c8f1b3e31e40fc8c87190603942238c9d19322f3c29b8cb3195e0c446648cc503ae13fc0f081f7040e06d40f942078a12356c6ab8565083e35ac1b08d991b0215a46d58d971b7e369c6ea8dbb1bd237441038ded1c060c12103cde50ae2190c6ff82068587184c3de864d07c626ec51683e10486025c32888b3113e22bc56882bb107a225c4258465079a0b0c3c083a11472202c36284d1020a11cc24946518f7a28b41f08243107220fc3968a2b03862894266866b0cca119423985d70f5a124c4b18957023a0f3451c46438b0e38b43218e3d1c9e397a326c613145a061c512864d0976288432580970ca222cc15a4651812e0adc44b84168c9b28b40c38613012e193415b8897076a0b7c320464d812e193445982b48c9b025c15b8897082d192e16f83b48c871634210815b0a52077419881ca8c8322cc510863d08de179c2388a2b00ee0ec43be863f92a20e2a1abc357146d18f603a807f08e118ee13b83b48c27025c30982c9056d18e638f82ea8c6f19a40a546138c6e025c30988b30569184e5168097079a184c04b86390c21184e1f085f5048601c431186190bee174c0e183c1145620bc42583770a9e2574175847d08f6124426182a914420364080863a8bdb07fc51045eb830e18445128acb0bda061c51285eb0976276c1b9840f0c2517b62f68a208c771b1407284c88c73225c15b4637812e0adc164802d027e025c2e488b3056917265168097076a0adc16f82d905ba225c1678a210c220f841f18243005e26ec2f5836b038617bc2e98a2b146e153c1d68a2d071615ec0b985cf043e23fc27a8838805b00b42e48097076a0adc4598897082d18d609a8465129215142eb85970af518ce2ba8579028500b604b83b5056e0b6444b82c9059e04fc0b1802c8c63320c64c44178f7a011c02482eb08e61eb44b2838b12a2105a317c77d15961dfa2d8c7bd08e6154c3d681430b621182316c4a50901172604b85c905920ada2e4c0970b92225c15b462982362102313c47b06ed188e05784b3078228922faca2d07c2090c41c83c70e5a17d21e3ca25078e19a42664621894e209a2f6c5ed13b62aac20783730c2708ec40f8841094e1c7c0a545c98c260f8c4dd836b027e28b41f08243012e17dc0e18a2b0a9e257439684c3020203fc07d85c908f613b451081eb03fe076a308c187144a18840c38611144918862fb836b04762a9c411870f029619a425984cc8c1b2884458860c8c3b00040a146198476052c38f88428c2728b41da88b3030e289430685ed0c23276c555840f06e60daa2f6c8b3144a17b42fb84b302961c7c10a460d944212ec23d847e8c130ecc07d849a88c3118405f45f7944a153433384d48beb070c51545f38e2a01ee3bd807b0f050dae109823b094e0daa2f5ca25097617b2241c23b02961c3c41143c7944a09d4266866702950dce0c385eb14490c6e38a89b71039087625b848082c708741f083e3005e28b412182df05ba22cc04b857b06360b7c51088b30976058c241883f1072018c11d85d30a9a10642e7824f11fe28aa18dca25049e17bc5158a37075a0e2c4a8838f14522b8c38a83c7103a20943c1877b09160dcc424807b0635087616f8a21116628b40c38a23144a12ec0b1848300c6) (ReplayFast.packedGroup 6 0x364a188c16d02fa0c4235bc17d02da07bc660408f82da05f4047403982da05f401c41d582da05f40ea416782da05f40b3415f82da05f40af8c9a8a5f002c297452782da0d640be85268b1b10442c6437188220dc2210c411084115ce32d85728ae3196c2b844318c2210c2292c6111bde149235ac65b1c550b8e32d8e2c841f104c1d782e3041e10d2359c2ed14551ac60a28147027919ee21e8c79190519de33d867702951abe39381828d5b207c56588208d4f1fa43f581428d472734073c9a501cd1a86510808b01a91a7e2cd8ab30b291a7623d895d0f5109461288842895312a4511469b896620f2349c8c10b661272348c14b0e360a7a314c59f0c52050a347ce570a863962345c1ff0112076a344c17d02da00e422c83848d0b228c442446988d2117c05f468389962b0420c468191660af233ec7450e92050a300c601144519e635f8a228c5328a44d2870d076507b645988a306c5002e0b681ed0cf230fc0bb8629001519e60d6800a82ef05dc616465b9c420be4711416d82da288a314c171011912d626c84b5090117ae26e84750b7d0d261d883488b7307ac105848c821f043c08c88408a8724fc49e814a81cb2f440728bce8a2f0b2415f4515810e01540a1450989b213740a14115822a043442144ff8232043c421407380e601f423844b1822618a21fbca230cce16e21edca230cce150c1fb43d78e5a246a1cdc94b07350a9e4a48545054d0e6e1cd8a28846308c41a040f9891a03e42684341849a12ba13fc3ed07d5084e28b85151471081e32d83d683af174c2a685d0825709540eb814a8253174c2a6819e81d3095428440e79182125a016c097005a0ad2064c4ff0f0500ce14087ac805b025c0948135005a04ac2f7813f00660adc16f82d905ba0b3416482cf1442225c0738a23135203240748a2303d619c42bd40e98bd603a42bd40e7805a039c4d48a2281cf04a404b857b03b600cc16f82dd05b204ac09f85ef116600b404b82b7059a0b2444b8a2301922884167863b08f60e2c27380e70bd609541ed418f8f7a0f6a0a9c4bb0cc503d613f814881d3175c23785d10b96087c08f828114560e2c1ab838f0182101c51b40e78ba6087c07340c9945225242a2871508960a643bd84a508c6167a019c097025204ac09f85ef116600b415b82cd05920b141678207112e063c0198a23135217ac07a85d301d2067c2bd4033827e22cc0ed857b006607fc510847b06ee170c07382830476084c32d80c90962268441f81530a2e0d02109c2830cb6084a339c40d07d5019603780648ce3174c29f8195153e166a273c65b01920f1a1a0c5150549039e515835703fe288423d80e706822594203863d07150d0607384e712ca0d0231ec38f146d0d0608f8350831f28a41a08949134a1c5411d85d30a82122c07b8670825722cc04b802d144a04ac15b82df059a288425d85e7031e28ac31e83b107b60e2a095c02d012e0adc45982cd040e04ac5114671833e15ea064c0ab019211c2330c5d302950c1641c8305108602bc0a5465f939e12ec41c465d8e0a131a32dc0b9014e11c232cca230cd2129c1e344cf94461b1433284ec878f288c2678ab109a1059e5d4816681cf039c23d8a2103fe28944e783c68caf119c059420b8a8a288a0bec20b08ce05f232ac2550c5d194e6ab8d6a8be331442f88c52803f02dc00f80b282ef31440bb8c5281a30344512465184760de413287230962052a326c4b70285190e3628208818328ac0608a8506a118fe51181eb01ea14fc07e85988c6b2134258883e8a6f38e4725418f91660b7c0c78a2089ab05842ac853687cb31ec64143c7944a153426a80fd0b9d0e9e252859e869b371c1d38dc8862b02bc05388208587288c29f86c507ed066641280c71039060e38484c6825728944e789a90bee17aa094c097078e0adc1668897025204ac0c18185076a0b7c510813f08de051c09e85d70af6087c2e58a2b050209341c584af12a218d2095c097056e0b3451283b511660b7c51085e7097628ac31e83b107b60e2a094c097078e0adc01683b5027e22cc16f8a21031e061c0c18185144626a42f581291352272c51583b1071604d40a3813d12a214fc2e9857b00020934257834d0b2e0f9438b831508c6050c51488cb076504a624381350a7e174c2bd8199071625440ca85970d8e1b14231812902560b0a31ac71700f50b0e3d089570412210a0c7ca25031e273c25d82c2878f025c1e382cd056d0f1e1e3863f0c6919060c18185027918fe04b88b3056918d604b8207056d16c63d68ad10f5d0f6e23289510c5d0f1e0168097027e0f1c0c1818514460adc4d485eb026a051c09e85d30a7e15ec000819f0a920f6c252814308f2118c07382810c7e165a1e3c02d078e26a451143c7805a28944e78097078e28944e785f714450f1e5118a250bd60aec45983c70b6212cc5528282863b03a4080831c8c47288c33380f48bc331442f08c528c27272c20a8a2a8c2337c444b8df286b3344438b8d128253288c0a3813d0ba600042e7854902510346259883f01a213321abc35906ad17d642180af107117ae164889706d5177e38a88f08b93329433b8ca683cb07a40f28a368a6714cc24f418f939e12ec0c780e9099916c651283c7096607e229bc0730b9d049e33281268a13052c122870f09ff2a7c3c044eb88f6)))) (q (q (ReplayFast.packedGroup 6 0x19b40e38a24905f319c0c48c688cf728946488c9d0cf520b604b82cd056d20a65168289066d1fce51687f307c1206637b8e4e902f1d3c3a881428b8b09044124137826e1712287c50f0865205665281c5194d204e08d8378901f0b7c04582b88073200c5108bbb01ca00e2406c1430dfa131a405c2970569201e0ea8803972602645ca47c7990a32643e3480188f622c43da47ff8d2635ba3fec3f505e60cdc53d84e48ff70b2404582ba8fe72a441e446038c0618140a147e385720ad444b87f910491f5e445882484171d3410545e7872e0bcc1c544bd864a2b5425e44398276050411e435985b20b1415c4131826e04c411e4355944a1b842f3417d887e32bc662416d8ae60d540b6835902fa10e46f3443f8ae610fa102c573040910ce2b9843289f715cc27d455d8ae615720b7c57302dd07ee2b981fa83c715cc0f144298ae610a23eac9a9103900ce1d88032810322ac04047d3945a26a43ee849684d728b43f2826a8fa328b44f987ef091d0f96659843d088e0f92122c255048a119431741bb88e606ea33bc67714451f2e38f884906e917262e48a228f9335dc3e58d788f8f32c463c84f88c1b18343708a208dd71d4423c87a8897f28ac25f8ae30985005600a800f047903d672b8e5912621baa029cd771af2014c07a47a7934a1b3a3d2c07714dd1e8e20b80e88f43166c54f85988a8f151c511479f8096013c241479d94461294307848c8c6b18d430c46bd8d7a1b0c51c479b8aaa0a3a32dc4730bae172a0dbc9f30c0e196a013ca2503fe06dc013842686930d2451547978ba6165a3c9c037007e15d429d855303511bbe4f986ee80db01b406a417b8c1e05ea3c8c60b0c1e050a3c7c16b03b50ef66bb83bd1af11e3629f86670ba612aa3c5c557093d15ce669863f19a102362b9808d0f12311a046c08d18bd1e266288c5314ee30fa375ce570dd639620d4c59f0351147e14481e0876728a42a2871509162b8c1d945198a32147c0a54787857e0b3c1628a3684930924257424d8e5e09343d444c58e9a118203bc2ff00ed127651484c5159a127226bc4d709b6050a3bfc83915b220ea3bec87f056d1d5645988b1056a027c51046c9944626a42ff83c68ae3174c2a085988ab708ec0a58723108514c62ad8531194a329c64e8c9114fa323a2b7ca23134e03121c1c1870d1505ce4ae8382806300c40b942e38ade0b8a292c52505c5140e2928570887f10fc28141ad835a317a2b9c08d18c10b8e17185728a0f0b8c71f444986aa37346f34205840a0d640be816d089107f6283835903fa358235ac5071ab91a4e2838d5a86ab0d5435a44319bd610c220ac9db082a289231fc6c914450c1e00983068c531a4c51446018c5228a20f3c1e70c7d08763ec84a5043908c614382308bd71f943aa4579881a1802105c5790bd507ae0f381eb04161662359c96512ba1acc1c546af8e8a1aba351c6a314591de617882308b231fd42c845a58c0a12942d2477585020e2a3b8c7f104391b663fd86d888a7118c22946eb86fa1baa3b7c6030a7215f424f44f38a5a13ca035c06b143d1d062fe874080fb01f451246838d062892244c9cb09111d9e45988b11146288404f82ba8ecb22c4510475f9352121a3aec3ad146d1d564f986f081cf28b43ee89cb01cd171e6f48430868311ec2e34307860e0d022e8c7dd139e20fa0ddc5d70b9901f60ff81ba80c701f403185d081af275c06b8a2a8e87152429942fd830e19ca17dc2fb05fa04f206bc9db139e035c1778a2c8e83129437d473f85be0afa04cc099143d1cf62b785708e770ea451540d594420354528836c8e73374439bc6b51bca0d52330c5d70cc104166df810508611cd617a836f14551cce6bb87bf1af11cc66bb8a871af114ae2958204873f1d341cf472b91561c8623d87ac83ef228c0fb471b944222ac23f4719899a2ad426940f39376288a076c35701da03cc1864707944a323c2238c99195d075650f8ba903a91c160e4829d146d1c0e514854107651c062e9854d0b9d1bfe5118667078d1bf63f687f102851bee3f884b9090118f61ca863c887b32d421e8c8f19310c861908a2088a715e422946f9994a19dc65346cb84ae1b2a142c84f05091bae1af837b1456052449786ea8def0b8c71e46c18d82251c24c46f589c613840a144ff89fe0baa379c07110711066451883881a71b5c20c4045808a034a378c6071352266a377c615139a266a376c9a909191bae001814a8dd31ca426346e5934e266a36fc8a306ed1b6646485b58e9616d20d2c95d03490f0e45183c28d771aec51146cf91821b2e4e5899a8d77181c21246b989c60a3208cc43b1b0101ee3c1807b0232052a10ec4d90439180651686130fde121a0c4c60103122892011c0b3004602d2071c0e101c628da32dc6db0bb90cde51683f5066d07560b381d501ca2ee2308c21103c111de26d857f08ee16fa208c9570f7616c21c9c411072515be308856e840b196c3088204883b104420e43558c220d52296c16d0a5910ce1ac84328a070d6428141ef82da05f40f78cc68a0f0d64283455f86b2157a0d6c16d035905c60b68170803305f40b68018811b05b4046442d82fa0d640b6842d1b6d07ee0b6835902fa07ea0f1c17d02da0d640f1450b82da05f428541df82da05f40ef442f82fa0d640b6842e885305f40b683590852) (ReplayFast.packedGroup 6 0x12621d0c847047611941d0474d945a181c3af449993d2268424c41798e9a05e2488c7d907ed024604882cd057d1d062708740839713b42cc80790395157e1cd838a8a270dac11d855e8283085c289413b828204ea210ce6708410e861d08594921f1024201839c87b7138c27083da80e70184039859688d311a40a1489b923a247c44d490d84ae1ba2485c72f107101b651080dd00d9152e4a6838a8a67152c2994909828204ea04ec2df013904ee09d813c920f0bcc1c543878b660e1a482c8cf0d5d240e2438ae70909240665784fa81a728944eb80d2917b1a4c45e44cd89761332419ca2d13e620ca01cca1f175200e247fcd8507a923f62878447144523ee511850b088e143a3bdc7150ef51e1638a87848f87358c21d88728f831f043e148f7859a0af247ac2c505b60aea383cc830e0d23be25d883e8e37185424b44eb89d61c6a448cd57112123b641f8ad1107916d612a85b491d711e412b48e981e626a441d469d944a1b542fc85828c4f22c43134519936e219a286c72d11621a720f7c50d0a3207ba1dcc47b0771238622e836a90cf129c43347af9ba210c2310c08b0e7d0ef635a8d6e80a7014c1de45b7831a02122dac4730f5d160e512854d0cce23821fbc84d0c4107e612a81f908e616c207ec0fd02950f6e2db85b5028502c61ed83f70c7e12a405841618b06050c23c86d502c1239e27184e10dea16dc472c70d0dd1072e07e823a82b7056c0e546179456156430b48e38a9e130a21fc9f30ea21d3c21f48e186722aac2fb469b95a21a6a46dca9507c5231e0b384e8917b35bc45bcd8510a1208e6d985208faf08f40e147938a12183230bca2b13ae1cb425f44299b82375219ac3350851159e44587d70abf2a9c411455d8086185c3c941fd8aba07f20b7c16f03f907762ae855e82b7056c0ee43d587aa159a429c3d51b5921461ea8daa835b06b4429408d811a214a27dcccb09f51fee62e88508fc70d8c3f142238736088a3cfc8c714591d9645b8a2c8e93222c45988970576287c04587648b1f1f6c2c7474380a21e7a0dbc4df036d0c1e0078306896b1f9c25a42f18aea1d0a118c2f1046111de3a48476886722f4219409585920252194c32914511a8614487fa8d0b222c34240df9442038c35040459442037c022444d88de1132069c55701a51186235846088832f445e7844101dd12be14482c9056d034e51284bb01a5091e12384ae91af12e431648d584760f0235bc6b708650dee1bd8e568043109c01081b8914332bc28647c791421f1a466cdb31b7510fe16587a683df07bc21f48c787ea083441d44d3944a155c2fd84d2917f0b2410882b689ef1ef423987b4870b0e1427b48bd98f21ada45dc3a5043d22de3c887d2864312dc19048b5944a275c25d86e10ab21a0a42acd8310a9228628c8cae8f932f445e788a101dd1e0638787b70f01014e0aa80528a33111c6484441800a14621f7cca507de329a0e3ca2d030e1fca0e2cca5194e1be40e381c508810cbe2838e4e86530cbc548832885f70bec1ff47c59aee35e43e487c4910f221c093411982322152078c0f101d922b666484fa83ab075427448a998b6214225ac4a5096922966c088549143055428c489b830216ca25ac5fd09690dee1bd8e5889f30e14642444f870a13e2198c44f066122666ac8d6a8e6f1cdc6ab8dd1112335ac6dd888d9b0221546d3485b934a216a192c5b3064921ee662843e86fb0e146428c9886230c44219437b86f60df40a448798daa04a20ccc715134a06621e9c5d30a82165a12fc3d304bd21d629f84ec81ab086c06a44c588d613122d2c5550edd144e0a1827d896e16920f1c1e303f6144c13e8d4e90e7144428941118e121ba2086c111021a2092435c5fb0bfa050a434c8b308b9219e42686ac90cb0d8c35647fd945a0a243fe4423944626dc211466d994a19b4653471d956a172a32ec71d0cb9127e2a9849e8c6b22c431a442986660cbc079842890c71c8c1bc481b8e2a206a34dc84d0d352186038862c90bf093c515485d8fb207ca2c7c70d0b1d1e9e3ee87a6892322d4248485b8e2a207242cc70d0b211016202827e90af078c28948318a6a052a3aac8a30ea920be497814a8f8b1f140a547c38cd2199c09387c30295200e25d89d70efd14a629483308d1328b41f6840507cd10f61f683f1146d075640181d482db10f4417880302d9081621e8803105e08122b9c82f10061a22289c43d0a2507be401882f03dd159e21e856686c310f41b0401990060062216c43d100620bc2b9842c83c7200c41781e28a17200c417850a83bf200c41781de885f10f441788030ae610ba188c803105e0c4235bc803105e1ada047c803105e023a0b3c80302cd0e16417838482bf20bc401815e8a5f20bc297400b905e002c63a8c8c8a4f10f441788030ae6149a0adc83102b50cc6418833090ab10f46cb4853905e31ca428c82f18e10f5621e8d9884bf0f5412f82a8907728b42728a7b07c520de4ec877e857b0adc53082bc8c6f0b7c04f82b4897b28ac2a789230979123633386368853151c246409d813a0ad20fdc82f087a200c0fd85130e6210a2286c50d087d20d638a87d6906728b43f2875e8e631cc46b14831906228ac75189d91d4920c675184151d4910f66c687e11b1d058e64f843c8183047c20a890d0181040608081628cdb)) (q (ReplayFast.packedGroup 6 0x1afc0ed434b882a272c1a5498f85be027c14482be92d3014433b433d867a109a4adc2ff12d1124636d89f113a6256c24844cd939e13323cdc2cd101d1bae61f84591049158e1f288ac80bf03fc07b85cc80af015c02f85968ac30b4415b427988fa09e414d434794561e6c1a3441987560ebc51b435b8e5a2574375424b8e5a10620d1ca2b04960d6c15d419d8ac2158c3988d6e819f06740d180ce931b22ac39388170f5113a640384e8922f11cc3e3442b997a10ac43d4825988e22a231bc6370526245a2edc6d50bb502ce41288970165260603384a292b30b4436d86bf027e18141b5893108de175c11147ab8e5a25643d541f183e2080451b48b988f622e44b1829a92fb228c392883886731b8425d83388d071b8425d86828dcf327465946d38da61b9c51c478d8a9a1e3244dca2d030e25a2226ca210b66226c2264489891228b203ac0750f6525ee25d88a704e91b5e0a5848d0966198a1f3c0f307cd054e36b815292d328b4206834a8faf1f5c51647d182860e7c4b445af85f228b43e889f30fde16ba40acc7903dd110640a8440848f08ac12343e7882a273c1f349798e5e0aea4bbc2810c2525c64a4848a90bf1afc153466d94461afc211449f8c66127a2c9c5450b2516be2d78a2a800719b400144cb92ba217a19cc33907fa132a4b7c41513961fca2d4c2890b51241e1cb89068007111c37c8a25000620540a4457f806a0e7c2bf496d8bae11ac2e649318096011c33084650b29102e23785d7043d0ede10083b708152006458872d0bea20e412a84b70cfa2002471c93111c50d560c4818706a91c1e259884d1089099e25d89d704cd11c6510847b11621b8425d84708857061c5118c790e0d07a60f4842a901b050c392880c86eb08ec38f87d906e912162428a2c92d710544e7834a92d31bf446b4337945a059419b44858b3e269c242496784aa0baa46dca2d02ca0f2240fc23d0ea91ed638a893e88db22c417540b3903e12a405940bf88be11b405f41838cfa060a244c9cb09122b14247427784f209dc067405b80b6220c229405b8fde228c46d8751110a016402d895d11461cb43da87bd0f6e04fc19389470295236e43884528b7f11e41bb457f8afe16fa34dc4b3109a273c3ee869b0ba10f2651688db0791164e2e0859287032094053838092cb0a24240495588f625741344353881a0d4a4a5c3af06ad105620a89d9145524fe023804d04761f7440f45418a8224fc478493785e60bfc51583b3144524964598277053517b623e847b0bda033a174c07105d106b60d68c51011a05c46168a7518a50d4e1a98a2c921b0e7c49241ef83de288a473c7d911cd1f1e16f88b30e5a0a6a047c08f0f8d115601b84548333023c0cc45b5809216d235dc041121903c645180f08cf319e435d48d7918624da342c7d90d0912563ef88d682231f6c088434b945a0d2c1f04485945a125456f84848e331c64512436586ca28b2482c291129508862c08220906f05ac41b4499929e1262481c7e9120909f63ef827c85cb0b4417240ed81da371a244c4891459055e4448156909f119c05946ed8a721bb2187c7b9061d184e537838a881f0624079897907c5090e121840e886310c42228dd08af325540ac43fd8312090c4c083e080c7018c0a54115822a052a1aec661033d0d4e309857915ca123a1a7c90314590c364e58842857728ac1a98a6d069d03c645988b106ba0aea076c84f1b9103ae07680f101d60c3206eca230a8a17fc31f83fd00f21232035c0dd00d508a6114824892c328a42a289a7022d257e4d3849692a30e5c17985ac929b288c3038a230a8a1afc2b7494b80ce16da4a3c8a313961cb43f785f48e3728b44e6871a8d7712a435d44238846288a4a0c0f3134e20ea49ec3ab075e038a49cc243139e0f8249bc70b0dd124ce105832d028520d60c4818704b120064ae8800897f28ac4ae84be8443186c1104227844e09220ccc7c710f501ee4458a29134a252441a819900f50dd64518374925f288c376c6bf0dd9032e514822f01950ba645182e892571bcc1b642a391460a8a372c6070dc9099e45382668ddb1bb45114425884a288a1a3c25702860a341a344258c0e1afc21246cf934e1fbc36746dd8d9a1b7410445c584121712049c63f0cae024a080c0c50202052a3e6ca23136e1e742cf41698e8e0912093c1270f9a05a21f2cc830cf6327c1f24927823e156421346179456257430b4925828614242df4921876a287a48fc8b3114e0aea3e3c8070a5a311c4548c8502be1f1c51146058aee19c2240c2c90c4102be3028480814f029c05786ac83df077c0f7491999221ada3f3c2f905e6125a3e1cd4f0f8516f63f385bc85a30b4450f48ef914e23ba41bc0710a02033a3e8ca2d13961f423e7c72d106d1e2e3a786f48d3f119434f43b3876628a2093c1270f9e05a23bdc9490ef51a163a3868488ab095c3c5440b85ba102c22a4917847a027248ac3610ad11b0e166823d0c41126636184988847129421145998d7e15142cc48e591862392489c5d70b2d036e06d85968e0726a41b5407b8e2a26943bd807b08c6167c38143a190960e82431c39b07151dbe11d886302950ece4db83b28aaf155c3b742999292151414c426b945a181c4f9826a876728a44a483b28ebf28b430389a9120514ee51489490a76232c14c4499912a) (q (ReplayFast.packedGroup 6 0x60e021818283df023c0f7405591a2015213cc7ed12f901ae0358a1e84d326cc360426380a20dd212dc8e31455094e01b857e848b011c2da422180761aea0efc28104f106ee2fe8494834b01244b441a388ca1ddc3b9851282bf28845dd80e502bd063e2a285b30e2a26dc478416f8e961fb446b415984320daa0a6c2f90f3e28a209dc6610a7e167209bc6bf0b2504b6298812c81531eb465e80a9191205bc4568c7907c904c6456816e825b158c0b7412b82ce14b2090ca25191e111c37340ff8bf200fc2be853908a902ae4f986bf0bf2176c19686b913e618544e686f5001a233c24740a98016322429840a794560bb40d140a18e5a0c3204ec5810db6255204cc419071500460ef8010810f0c443e1405d912e02da006c00d143d01664ae81ba80ab15540d24025855228e44a987b2801b257400680250276272c006872d01fe1f7401280551442000400a86f5076a22cc09887c680ab135c0008908804b04842bb8025032e19fc3028a22804b15dc04e8025072e0e6c04c872d01fe1f7409089cb1002288402e88b310ee22bc35089030932015433e879908ba021c050874311da21341d0867f08a1015624c818f047620f4050814300aa18bc12a866d015602a44ce80590551017641c85f5014219f427b861880b31b340964025813a0bcc2d6857701fe04dc48186f509ae288404e80990fba017409588b30d42227c4578499014e0bcc4e5845d076a05641e78577029a015402c823d0f020c9c012832b0e2e03243de85e9144505660a18087014223b4426822102b2198417b870f1092267441341598f7625140ac8929048904ae179872d139620e405085c1027e04ac1c54137813204dc02e80ff0fba027417985ad07161614095422190921b740694137916621dc0c6412b8e5a272c04c830d107217d442480710142034c0b58aad0d1a1a5413b87a900b2050c12b86cb10121ba202ec0ff0fba048404e82f300ba272c33e84990b5a1614050831911da22bc3cc884d10921144193867f0dba25141d040a78fba0274179838b025604dc46080ff0e5a272c04c80a70b1e063445988390142098a09bc0ff013a1cb44e580990f1606344a8858511660c342fa884901a61a3434a87a6825703fc396809907b604ac02e867d0a3e021c050885b10d20c62095c0ff0e5a0f6c4e588d709ae288409582c905121a840788925026320e402c80a1028504ae46b894911821c544d28253044204c44a4871504a6235c40285150cda04aa098c6ad0f6a0e1c11d412b870e04aa090c121026e22cc09841378e5a272c3ee88390142048407f809d001a19f409b42218ef6145442d418d859a0ae209bc13705e6063430941378e5a20e4050895d0f52016409b8142826304c41da4137800204da090c0ff001a1bd4000813681ff23444e580ff0fba1bc4511410980ea0c1207fc8d1013a1cb44e5809912e627a44f789f30d4a1a5434389870a3e03fc4c389ef13d2234430d82f30b5a0e641cd853307420c34459845b087103fe4ae855504d20f5c2e7847301fe048414f83a5116620f415c82d10701027629d872d139602744c3825b107202842fa830d044227cc34a86a513de27a44b98a291182003404c8109059a0adc00a895d04c61c34304849b0d22247423989091175042651481090e2a19f40a1860900aa1952131c4d70286288402e80590f361ea212dc221013a27cc4c389731452026445988b114421a8415c82d1059a042438a844b0a2a0b9a110c94914510636098863a81a7257432d81970295029e21f88e6813b28a43ee88c113961b94511406982ea22cc495401191fa2462006c00d029e19f400886ef052a0ed44598069144213d4131406980221bbc14a83b511661f744e5872d042a17d4511822108e620c2008c6ef052a00341da88b30022053c02e82570fba004c03486ef01320a541da88b3014e186c069818d04c601c425184a9086901a6510809d0e5a1d1456b867d0f8e0c3416587ab12a6212c4238a230d7a01a2053c00d029e19f2006c00d09b6288402c86ef052a004c00883b5013a22cc1bb400d8fba053c2ab86ef052a00344598920801b204434a86a512e6053c12b86ef052a00343ee81110286098c0538a2304b60bcc04c82b70c9604fc51084f51036256212dc2210a6a096a2abca2911ca050c0a88a2280d314e42ab80690b6e289240dc97704d120460a782570fba272c3788a228ddf053c27182570fba27cc4e586f11445003600688a30e5a00340a784e304ae1fbc26f8a21120a289437788110619003604c800d00221842376c255019105864ae8160886b1bb45114413882610d23eac791043901b6510808903fe01b22cdc6610b351bce4db881a86ff1f6c1bf4365945a1f744e783648d77010c15686ba8d6f256c51646af8976229c41c45c98952019c3ea8a228883143c35b85c908810426461858f02121aba03ac0750f511a8e3a381f884570bb411582488d071a0c512466d814e23b2310ca210112086c06c449f828614e424f4511945a17fc3ee86a28993180c336413985fe0faa099c8a510aa1cc4288412f859a1882096c139026604bc09685d50d7a1322340c2d10d01026e04d86f30945096e12a825b12ba11cc2dd47ad811a201c29647698eb21da43d6432186422882135ca2d04d62b9c41949938cb62ad40dd49918c7e) (ReplayFast.packedGroup 6 0x172651689cf0fa5104e1c3867a867b1f74243433b86760cf216ec2dd0825170612e80788b3b0d440ad417b896e05ea2b1c9cf0ac5164e3ec859283d30fc40f4417b89b205ea2c9c9d70b390aa612e859282af1b1412e82a902ad16de0c0814a8b6b1e4436742678fda099a22dc2d90f0d07de22d81f68b5b1c9428444698a1211a22d5c72f0d5d16a61fa820d07910c4e42483128b3b1cb445187068b27199c43a45918fb213d228ac2cb02b5022e2178448808b2884045804482ef08242e841679b761454446401982ce05dc00c43199162193418c458f86a2056a2bfce390afd16366b1843b0ac91626392865e82db10bc6e9816c88933744224453d8a7a3972283c5070b1116162838e508b031bdc2c4457f8dee39422b6cdc11bad14c66df856c8a5336fc6eb4381870214c2005c00b0a610dd6747858c86e33a3c1b843519d1e14a2195ce910b190b4e748837085973a44294425f85f2097a09dc05102750a8e1518a24826f00d409b428785a628aa020c041059508b6143822c80ab015451542638096098a129c4e304a50aee195837485170aec1a84065851601922bec45903310ffe51289d707fd006600c88a88ae70d842b540b188ce02c21a9c7ef13e60d4a07ec7a100f203f220ac8b10f610aee20a890b057515c632b82a68a33213425385190de61f842b042bd8e8e0af22b1c4b91071155e106894087f7240429a42d5872a0fec16a81e882d30e5c1cd8168835b002c2988c790359041608285359a9e358c21d88bc82d3222c0b4426993d609a2299cba911f50fbe1f7850e8943358c1de84a0823335646b581188a5f10ec42b452d80221f0a0d2cca7034a329228ac04700921f12282c04f00a21f12279c23b08d9128621d88b6893b28942238c8f09f232644508c79089d0ffe1ff8837014909a64478268815f12b425080ae88832ea42748a1f089e1102225c9d70972112a1edc23b07b511b625287df0d59040624e81170201110e61685f10a290bf617782fc886b28b44e587d2883f04cc6d3441d988e13ca1ffca2513ae107a1f6c9450b290646648819084cb09941e083dc864b13e419243df945a0bfc3eb43db8e3e130217ec28907ea0bf21ebc8a507b50f463ee870287430fe419943259922326419283a0879f11641cc433587fe00ac19a43a59aae0e920c8c4f903210e1627c8384875f2eec2828bb8874b0f5c21a4331945a1a9c3af432598f2113a182c2f912810b0e1988e6708390a8e0c3802684db1d14296425f85e60bfc1928a288493175c2214235887621ca110c74b0e1208820c8cc990731060e359843e81931f641b540a7929215c4330869f0295026e51583b1014d01d639380748123102c3b740859aae0e9202ec9711451010e254805c803715dc43c40018e8a1c943fa8107145600040208085143e1fd439280431442027c00d8745000201043848183131625d404d86230121026e34d825505d61ac414a8305019102165128709030625fc4c5898512ea026c042847b06f211b445c841114460f3412f82c3041102165108a1f00a2012451281870d620a54042806f0952064403e409b94560bfc20681870b52026c5108a1f0d620a5404284a90b9224fc3a48966832319dc1e3418b8d7e181204dc46d0f7a18d2048c57b005204fc09488790f1d010e458865e803700041cb801b0fba04fc3598725139e127c2bd8a210d6200a414a89930eaa07cc41c809b0e02191425486c880530644358401b846a241c1408a25072e000450f82cd0e8a00a41ef85ab0316006c048826d11661efc39287b28053287c3a2810714560bfc4838a25081a16a429780f3079e0fb41f88a230a661c243ee8745059a041c51583af05020bfc01d80410086022c49e88f7057e228c14f83d105461c9416d81df12fe06cc23d8249005201a2299c82d144211ec4838281054514be0838a2b05fe2894206800107d60a543584235846a000414a86b0846b08d438b8907050228942978a1f028a000404888b30e9e1f7401d804100861c9414f82a312fe11f423d877f021201c40aa86208a5f287c41644c788b210ca21bcd59086d0e760b581da820f00ec02184c7020e1c9c467839c898f0ab439388cf0e8a131a169c9cd05a50e76020818284930e7404c413d827a0844124452d8e16164228ac8c7089d10d645b84350e6235aa022ca2105be011227dc1b71441130e31e838a84b728ac261825b105d0cae19588a90ff61e24274449f8976127a1cccc79144605f41cc84471922113a27ac8a3021113ce454817702cd136e44e88891109135e51583b10575128e4a485de826f252409b449f91621dfa24dc463054d1256274844e826f118c09b445b8f82123222ac71511161e0a228c8a30fe22112225c7f1049510fe45186a2884f01c425b84b9144228940ff8187084d059e0b388a90ff61e24463443982561baa096c52f025904c61c0808d0a6219ec09840198256006221acd8710a10f6e6c3885287ab361c1ea419d8d6a06721ebc6b51ae10ed6349819c874b1a4c6b843a1996213ea1ccccb110f506b60d68c86870f06b4644400b835a002a046c08d19110e06046800a86eb15cc642432b900e13ca188c8070a59059e0b384f2861b0e6c140838a831f25240c7413b809a04ea182c86d0d01023e047881485cf21ac24f42cb8086263214fc8171019))))) (q (q (q (ReplayFast.packedGroup 6 0x18841208005062a034a08fc2630fb2275c2c9895d0786092c06989930476193c322816b0a7e26442764041944211ec155811f11460d6c0b9804102861424213847e8a2b391430b8e330595115e29f8796869b1cac23d828112f2115a141c94905060954232878482cf367c1d286531b3e048c2948167069913de23285d7036a12c2251c07b1451126e5148e3305ea1a8a1fac65902950e7651285f70c460e721dcca2d030e1ada106ca2111560ee206bca2d041a28941fa85a901ae1a321f5ccbd07d510766478a25187e30b429943738bae25b4235871c85a7014402680490dc20b4a190c949064204ea1b4c9490b3e0c86319846307a50bc64a486d90e161cbc2a084d682770bc40a1411d934e2b842e9804d009225242a288c10a9e272c0b785b3095604ec2e98545009a01242d9854f095619bc4d38949118223c420e816f065a27b44f38ae11312022451088a71266142409a84b70ee20c841b4862b023a0a9c1b98a388277125c34987910c3e18cc231813a86e71d842bc4089826a0222089ca250a9a1a0c37084bb06e625aa03dc5bd00f5030638a89a70a8a052c11d849b0b3e128c1af81130db2050c3b28633018209ba057c6fd015e1f42258c4651225032644580c88937222c25288268927264424d446f936e1f64258848a87d705f409a86a4877f26dc445871512210d2637081288113022419bc1ff030e26442bd867085230fdc376401594560bb40c383f5081a0fac00a82910d610c0628a836a81d3228c3a3888b0b261cb44ae84f701d1099e25a86e1114e1f644eb865104ce18cc20542b38da20c020dfc3b50ce906ae4ae83bf1001069e0ff81ab034e28842d58348830328b40a38145041a1de419b4127944a17fc33b86e10976229c266897b0566199433581270cc211bc23284930a3a060417b8ab1037d1a9621c8c3f185a1164463837c8d471cf41b845819b760e7e294858080f71f9429d839f00f51a86225869f80b6095a066ca2d0fde0332220cbb91442116422046958f5e0dc233fca2d139e19fa080ca290a8a0a9c4a48465020116063d785808d2728b430787f7092d19d648a83a50ce90e062b583808d23248c3c6468d831219da1d4cd63079e194c1d4422d845a1ac2343c73906e9141e34c874c82c7141c0b1432b849e18ba046c32b011a056a340c2f9071516062818371903216041b8459d9ac60ef42b441618fd61fa40b0458f9b76048c39e87390f5e0dd62bf8374875310ec44643718ad60dc42ce437586a20dd472282f507510b76648823505b90dd6283858e86a30cbc2c5837502b60d442b584210b6214da2c7c3750ad6163a29ece5b0b6214f233ac123059516c62d88e3280170e1c005412b82560e1a2fac385073115b616e8dba886314bc2b68dbb0861027604e8140822b17d408a435b91460d6a2b4c43b0ad10bee6b1889905f516d60b785b48afb15f46dd43ef911a04646bc850507dd19b63998568883f10dc20f4663888a0aea2bec4330231145646a82188233358c08c441d8cea24b425543bf864e2a840cb4367936e0d9c10c4381872614dc0ad8e5b05850c4621b841f1b750bee21d83d685bb10ec29742d3891a052c2a686628597171c009c5250b0e0cac009815a82c715ac1698514811b0b2c29b842080330c4400c808d0702058c0ee88ad076a0d842be83a4802720642b582ca801f003c00982fa84030efc10082dc825710e4095841c8843398421043719cbe0dc2169ce5f05a515ae72f84208a6338ec725432b9cce0caa1bace6706e90e4e733839287ab0f54298436186c214c22b4c8ff0ad10aee1ea856a82c70aec0b144f989f2058a099c1331b5114be4528da883c7078c29744bd897a28aa143c5f90cd908ce1438a2a827b08cc09e428f851e28aa2d4c5a91459054e4eb81528c7718ec51640c7818e288a0afc15f14422eec07282ba826f00ec09b412d825a163230ac7d91015182e1cb86b30c290cd619a8a28853f260c307860b0f221c3414f407d80de01f211acd63086608d2178c79105e119fe51685ff12bd0cf651689a90bfe0cf233dc5ed0f5117a63a788588bb7264c3c6814a819b28b44e785ff0199006600c85da83b32894647844710ad03ee0c38a2513ae062405284b9020e17a412b814301f60762147c05b051d123e51689a70b3e0962241c72d09ed0bbe33b8482819b28b4177848e80c703342a980628aa30ec4176861285df2b94243428784ae0a1a0a9c5f90cce15440a9415985de103410181588cef289425986690e3119b64eb85590daa1b5a25ec95d0e5a12f42a782f9069612fa1d4c3a9145119561d6838f071516c62d88e308adb23342b6464d91660b7c08442c784220b1c15f458991621fd42c444cd899a289231dc2f310750b0616d82c086c71fbc4e788ee850f0a1c0a1409f813e0b7c1b142c185820afa317c29505261ac22e6c145028e18da1f6ce5b0a421732143c729050d09de174827685ef0bdc1f68a38892b30fc24a461b84aa124a30ac993028e051440f81f2892b30b422c8494823304646d3460992ba1564155460593920fa22c2ce3b0b0914be6b1852e8b9b112429b45b185ea1cea2d0c5a10b61036e2e980db0b9917c62ac895d08f61b8415545e9939e2574396855904ae246a2efc47303da0dda2edc3110dd5031e33480c7078d0cf651689cf0679) (ReplayFast.packedGroup 6 0x66c39782850541005e6cf83d1074a15cc0288ba90f9210cc20f8dbb073e061c206823d0bde09c4202845b087900562bd820b14560ec43f2801705da0e2c18b802314560bb42bd894909ee0efc0a287e50592005411880c10d6219c41e980670125008e26b85bd045e1cbc12d86d90641005e4a485450a7605ea003ca21000628ac1308a290a8a082c29d894902f5000e45180071c6628a40018747012e04d44458e47145604fc61f8c2d02e2116441280410af6008c0728c79002e289463c8145028e111417682f5197a04fc61f8135185a05c422c8825082622b46b18d4f0ffe10ec098858d0082324417e8065042236cc358866d0612105c39782eb0f6e1be40be865307ae0e7c6dd852f0f8612542874023827e1114515800714520bd47198cbd187e289409a8c2d02e211644128413115a358c0018d4f0ffe10ec098858d1c8e32445dc82410ca60f5c3318023197a04fc61f8a25026a30b40b88459104a104c4568d631a9e1ffc21d8bb90482194c1eb8a2b14520bd47198e4705fa10dc6d987c30ada0e7a011cd9f111a10a428185871b6636ec3d788190ad631e41c9844102b61f0c1f682c2802f111465e8c2d02e230fc22c88250262104c456858d1b3e14d42b988a314560bb417a843b0e8e222c6a78d631c8e32445128417002e0f445dd81a5066e231c1d48ba908520eaa00bc0090e8e11ec20888a314560bb40ae888b0fca26a420b83d10ba614fc33886c5041211b435685670c561c244868549071a12ac186835f08ae1d841a64007997a289404b8135185a05c409f8c3f08b220940988413115a16346b180031a9e1ffc0208ba909d20e64329843b07ae198c4458747129217cc22a87b70df21c543f289a91c8e3244222803f052228845dd833701ca31e416e84290a4e1ebc2928351089236cc2164003997a289404b8135185a05c409f8c3f08b220940988413115a16343f289a91c8e28ac0208c910066051463c815d0e8e001c04b8a25026a00cc0ff85e9068e0efc4518949028a1f944d48a2b0af613dc00181470af6228c4a4874703fe0b3404b82ed072e1acc0fc81550ce2115c0f3899108ce005c2108023030a052409e83ba80070a64001897f01121862001ca25027e04d422c8c3f185a05c44128041197a2ea427483991ac6104c45683bd0066039463c8c91007e2eec26382fb088a36cc09183bf129215ec27b868f028e04c42c688990576228c21d8747028a391c5158e3106520a64281806505f20dc409e80db08621cbc0f182eb0f6e000a003ca291c660bd417683970d660e2c6d98445114608740a38a29072e1acc17681ff012e019410882c105aa08e406d86b107421cbc126800701c20bac0ef847b061e01a210ecd9f10ce24540fc81a502fa128424a850f02320cdc2c040db80ca08b2019ca2b144a04d409f857b144200fc51483970d661d1c23d88ab0fca26a406d82fd0bce219c01981f90eda1dac22b40db8e8e222c510847b11561f944d480db144211ec3a384110416057444588ab066617a41df829f04de0a0c10e847e81b728a41cb86b30e421db43b5876301b60fdc12a403f84161d1c445847b115617a41df826f050600fc23fc8cb064111a6510847b1156081c04043ab8a06149c34a439187220eac1c5445189ae150c02e4437827e289409a8c2d197a324461f8c7908810d1e0c484930f210cce51087ef0e8e269c1368791090e12144df84b709b213ac26d86d2804f009c10d428f8b1a12842ce81230b8e03e2109c2130b6d004663c801082f705ec3004115886e143c0e288a30e8e2574241407594520bb409f899305aa176c0a5835f0c460ccc1fc893d016d0156515872d06b6272c02a88a30fde183c3c8828f068e205c03a854f022900264e389630011109e4e788a30fde1c7c1e08563102d108e17c85450cc2165c18688d30bb51086254884e87bb250c2ec8596879f1e4c51043a19452252c1d08418879712cc06388ec83ef07dc24643c18e3e13fa07cc0f914550a36196828d069d0d064d4834e83af0a044c94117935217fc32c40578a8a26a438989610836122c4bf8812807715144d484b50dc2157408b86010cc200ec23a805703ae0d02188c311073d03de330814b01ee067a137c7d50285012e0258051062618641ee897f04dd0e8e51285ff091a133208bc7e5022e106c4bf86ae86d312ec4e7802e868311a40a543298fca16f4117829904b723241b4416f91821f940b78321045d016e196810700b6050a117c5451292222c38a84b10a25053e2c285310b1610841c9815b0a7a0b0a07cce470935032e51587e505d207fc396805b139601544ae89a9020e061c2bd8791028626440a784a508461e7435880f91452151c11780cb072e0ca41e5892700b208ec12d84ad08a102be09b80ae862b1c4402e42d78992050a155c8a1037d07a616b83a303d10a8e451885c84971f6444582f3060109066488c3f185a1a9446383ce83ab31e40ea8384814728ac4ae872d11460d6c0c384bd097e155437e84f51072205c04184b70146288434581450b72051c2ab421982d626420c8c13f185a05c43758459187e13a40c84041992201020b9ca2117760394285404198f218c2002c13f0cb628940c388a30fb21cb40cb823b078221041e18219008201c44e089d303fe0a8c49382ab0682173c23e85d90baa)) (q (ReplayFast.packedGroup 6 0x1a8c39c8e451b7608041d882ed083e0e2c287838f0e0900fe09f81ab1441005e04b8003028a051c00388bf088a367c6d9813f0af632f461f8a25026a30b40b88459104a104c4568041026228ac018803f0f36203c6a783b5122a28ac1d88201012e0d6400b804502fa28a40e4829d05da18f41c5403f812e000c0a28147000e22fc2228d9f1b6632f45128135185a05c409f8c3f08b220940988413115a2ee4120819d122a15ec00b40318762080404b88bf13521f741ac8135030e24dc11e8077081a04e42f7855f0ac200c427b83d1131619c422b899108c605ac01687530216207425281430a76101426140179352025c3ee8867145611146cf8ddd002e171c09183a51a9e0634130827314520a642a289490e2a0be427b8450802f26a404b87dd10ce28ac1d88e471bba0b8c24d8949008a13dc15c868f04e60dc471882ed07160c5c26b4007827e2894001803f00aa257451080530fba26a443389cb1b6632f404b81351776090461f8c2d118e05140a3857b000e08f404482b50eaa245c30c40079b3e32f404b8135185a05c409f8c3f08b220940988413115a16346b183bd087622dc1b084450246000c6ee85c70a4a324463c844f0082005c481872d12ba1f7422289cb11661f1c10a85bf08e61be43c8850f01ce04640034017831a0ae46a78045002d01567238d63197a04fc61f8097026a30b40b88459104a104c456803f177609041de843b000628840298d9f116e231c07281310b1a05140a38ddd008232446d9844506c2048c2e3852500aa08fc6a783a91b761ce40a7852b0a422ea411a4055985a05c422c88250262104c456858d1ac60ef421d88b706c2048c2e385251c8e32441a88739175215f2029c145028e025c308403f8c4e00fa028c4f7031d011644b87dd129209b438a809509ee144c2528022807f28ac5128051041e04fc2bd8e47007e01141768cbd012e04d46168171187e11644128131082622b42c68db3088a367c48a843b1ac605140a380031bba014c4d487dd10ce22c423d83970d660a6c3b48725021a19842e5838d0a0213f427884530f2218b40a185490296068c30d40539a9e14d409185c70a4a014c0c3823d081a19cc13f85ef11ea0fc431e809880a7367c7238135197a0d440c8873680a315ec723803f008a36cc3ee88b1000628ac1768445028a051c2bd8ddd144a025c09a8051030e08f4206867304fe17bc15b83f1112e0b1420c838b0abe0e3c27b81f1060226443384051997a289409a8c2d02e204fc61f8459104a04c420988ad0b1a367c48a8bb90482128409185c70a4a391c64883510e7236ec08c8c790881011665e8135185a05c409f8c3f08b220940988413115a16346d984451b3e24544d487dd10ce000c6ee8a291c620a642a28191129209b438a873d094213dc02e81230d1e171c1b8898512fe0fa41e68635004619c449a864308d900fe04b8145028e000c308402384b60c8200bc3a9000f38cc6dd868680070154512802303fe001c16f8097028a04d42bd81470066128c4d48003030e0bcc1db8089047a10142f7899101921e1c49883ad0abd000e09f80550006289404b81350af6001c0118145028e00cc01f8e33197a30fc616817108b2209420988ad0262353c1da8017177609040428045192231e4463844f022a367c1d28663088a01b43f789a910ce014c44684290a06128c1bd81ff01ca272c196805105f2019c2af83b11c8a0dc43d78db31b75019e2228d9f08b230b46488a2509ee2ea40e281fb0a461ebc1ba882308910156003802305be025c5128145028e0b1c4d4812f047a07fc00189cb0fde04d4196857b002e0ecc1cb805104ee1a02028c489106a1a4c441887f13220444338814308c2032201fc5bd02dd008e0018a21002f0cb4105822104dd001e00189cb0fde04fc5128097026a0cb465e8c3f185a05c422c8825082622b40988c911ac616341ad895d0e5a001c5108bbb01ca0ba4463824118f20ef42278023027e28940018097026a005c4ae8055065a001c510872d06b6272c3f789a901960a3412c887f0d3e13d4252831d078d008e6a786df0e8e10ec32985ed07ae19346d981a5066e0f54076850f02461f0c0998dbb0f5e14940118e3306ea11245d4842c804704742da4017944a1fbc196800714420ba40ff872d114625744e58017144a07fc4d388c10a8a20d419d81b113220e2c2bd854b00f20e5c4a38628802f28a417683970716051c0d883450312061c320822506820ac443f867a800f0d6c286874f0631000e0018a2b076205147238cbd027e30fc5128097026a30b40b88459104a104c456804102623244222800718f2222c0118d4f076a005c5158023111605143f289a9026a252438a8179145615ec0a38033065216f411782ed04b60bc409d4017945238cc17a82ed1b6615ec2af814709ee00cc6cf83d1122a069419b817d092a0e9400b403384221202011c2df028a025c09a8261028e0b1c514857b0651005e2878310800f001c4458d4f197a289404b8135185a05c409f8c3f08b220940988413115a2ee4120819d1442229c222800314560ec40a282010fca391c648857b028e00545148e3301360bd41768db30716157c1c784f7002e28ac1d882ed07160e540a381450402025c10882310a2e1ac432082d9130217bc03884c306ae0a2c1fc840709ae) (q (ReplayFast.packedGroup 6 0x1afc13d813703160544144895d012e147c28b8747116616ec05784e10fa1003609f80030aee00d400b80970c0e0034013818b006e26a43ee84991396219c0218a2105be11741e884f7128a17344f985eb098a177412b86dd08d9010e2bb86db012100de04b82c9131e13ec2574027806a0cb400b8003001a181c083818b08a6050c01b818b05120cb404b851f0a2e1d1c4598026806f26a43ee84a50c5a1ab44ae872d09e620ac239829a806b04d45128017145610340c38003012e15dc35f804306ce00d419580770c5e0e6c0ca84f7006d00d600b8a251456061c01a824f052a0a4c3584037819215841e840359ac604fc61f8c2d02e211644128413035a28ac0218065006e00d46a781dd08761594001818b05ea005c0008a2503fe03943ee840d030e0d9c6cf8e471b6611140288867122a38cc01e8ddd0e7a161c03387dd0d7e15dc4588477028214e4025805c80cf2eec46383250a6a048c2e388190ad60e4c0ad82c31cb614dc39c8dbb111a194c5d4808e80bb19843d0403d82d2060a01aca25041e000c3038017081a061c1b386bf05fe025c16683970722179c0f48055028e05140e68035047a0afc20282db01c610640d984d1066a070403e86b0806f017400140358bd2151451281ff081a061c04b81cd00ce181c01b803509c611e43a885e3007a24ba033c8a30bd215143ee86bf0aee253421282d7007a012c2cd4065802e2884458813f08f6000c2bb86db0b86010c3ee8a25145610340c383670d7e09f40328001031612644338477028614e43d0827b0baa056444982a50c3101960288a2880bb00ac5144055828e051411f4043944a28ac00b83b900060bf414482c90ece008200bc1350086005c0018a2d0c0e289404b813f0aee017416f87dd04d61d7c04f83c50d321aac44b818b086a01541e885d7043e11f423585e510c2095a02ec043145a000c04b813f14421f7402aca2d135215dc36d840b036e181c13e89cb086a095c23a821f0ba608ec328876f1166129c4324043826a005c51583b1145a000c04b857700aa010c16f806505da157c0c5845d00b9019600b804305be000c02a8a2d0fba025c514845d053204dc1d3885a8087000c00b8a2b00aa1afc2bb8a2d0fba26a41d88a250402025c51081b700ca0bb40e6838b0abe219c0c58499072a13dc0a5823b06d61c3c35687e305a2224c21080431166165407585d90baa135c152825080cb000c35f8a2d1452151414c81370f99015602a81450066051a02aca2d012e051451081b7117e051a00bca2d002e26a40018607027e1f7402a89cb086a0d3c28386ab0d5204d44ae89a90316196c22984f304ad015609a80030aee01545148017145a062c032813f187e30b40b886eb0826000c22c8a2b00aa28a417a8e33087636cc7238017088a367c6b181ad1a9e07742b2891500ce03940348d9f088a358c21d8413035a353c0ee8565122a28b422c8e47145606dc6ee849b0b8e048c29a84e9064901a65dd88c7064a14d41cf8dbb111a194c5d4808e80cf104c22c8e47145628b45108bb9036e231c6ee8325020a126a032c7dd1352219c04b83970d6610fc0c688b303f21d6c3ac805d89ee0f4202ac017145a01463ee89a900060112015c9490d7e15dc38a87dd1352219c04b885f014e001c01540458d7e15dc38a8867012e04d40e6885f014e00ae23388490165005e09a80170006025c2ef818b145a0cb40f685bf055a08ec05040278e5a272c4ae85bf055a0422010ca291292008200bcdb3002d00865148545134e1afc2bb8607026e00841f985b90ade040407e859f0e3e0c5408d80830541005e04b8147028a184409f8a2b002e000c09a809703a607444c88a2d039a008451482ed01da0bd47198d63187e30b40b88459104a104c0d68d4f03ba10ec2b282c9028e051410887671c8e324451281b70e8e2ea401c8a2117760c9407280650ffe023c35885690ca60c241eb872f073e31e41758dbb0f7a1edc29786f9010d008616480970cf215c200bc0970006074c0e88991028e051410881cd059228b43038a2503420b1c2d781b714420b0403280db0d6204f40158017145a06dc51082c90c0e289404b867906a602dc0618026802f28a416a839707160cd419f8343074212a401081b9037a02f2001ca250006025c51681870bde005c0a38145047a010419583b31455010651683b7030e025c31d82f3080a0fc432a845b146d00fe0b1858b0b62023200bc003145a051c0a2823d0eaa28940c383df1456025c01f8003145a051c0a2823d0eaa28940c383df14561cb400b84cb012e04d43a38627076609141258337144100fe15b862706ee0ecc510847d0fe60e0c3e780ad00e2036200bc097000628b428f8a250ffa28a40a38187028a0f7c515862714420194185834b0145001e3ee89a910ce18fc2a2826d054e1e7423284630c66008c1e8879103d606a412a87570b461682001c003144a025c0a38145000e0d6400b83b3007e061c1db8937047a10142f7863d056e0e2c167875c807f04fc04b81350af6000c0a28147000e22fc00b89a90fba219c01f88c11292014201fce330766272c19684451b3e36cc1ac8ddd007e1e6c4078d4f059e31e40d58cbd027e30fc5128135185a05c422c8825082622b409883b5122a1cf46488bbb00da231c12080f5089e0e9409185c706ea) (ReplayFast.packedGroup 6 0x28ac17f802a80131a6c131866111461f744e782ff0546182c4c98a2912c6255c186855d0a8a17a403c85970d8e1b1422f8209028612e42e84005801a025c28f800d028a051c11e82c90ece04fc2bd8003139e17fc51582ff012e1fbc00f87470782001433b804302ba1fbc0048126808700dc0aa8667025219c438c816b0c7e01c44c8806b02ca08a410d814906da007405d40378af628ac17f802b887e052c18684f6800b003417e8187000a28a2006c13f0006003436a802b0c1211e451680ff02c226a4198871b0d5606ec12b402b806e3774001813f001a006c5168c3f185a05c422c882500160e1c6b184471b66273c0158145028e00dc04b86108057367c4d4869b067a0d943ee84450f8a1aac17c81bb0056000c09f801b0aee025c0c688b30f9607cc3308993061a1dd42cc85a68057353c015845300862eec46384f903ba159448a80f90b8e048c29a89011752057a021c7dd0d36006c2bb858911620da41578248806f000c0068a2d13e60cf2006c0371bba358c65e813f187e30b422c8035115a000c00685f11776009c1de8171104a002c0fe858d1b66010c3968003027e15642bd805912ba28b44e685ff012e20b40c687f9116607cc2b185c911d60c9a021cd4f0876194c1eb83d500a6367c2888445111a38cc2c7403d8ce21ee401cc6e304b900de0068003145a17fc35085c8804f30fc61688c7197a05c422c882518f217d2012c88b0e8e0d2445587a2801b15ec6d9800d088a367c09f8c3f185a116401a8171104a002c65e88ad03fa163448a80271bba000c51685ff0b921a6c0128037004e00346cf8025027e30fc6168459006a05c4412800b197a22b40fe813f000628b44e7869b0fba0cf401780e51bba11142ff85c91b6630fc616817108b220941c38097031a0e5c45986b30f96264c2ed814b11b20d245dd8039175213e40cc88ad051d00de29a81230b8e03e446c88dd11be1e3427b825507b6052a01ac171104a0e1c63c83e4805f288423886e108f612ec45883490b8623b40178275108e212c2eb80611326258c1098103024a1652013c57b1b6600342228d9f027e30fc616817108b220940018a2d003e02a465e85ff0b922ea42c68915067a220c0dd80e50d3628ac01282f51c8e009c3598c3f185a05c422c8825070e13a427c88ad145a358c1cb81691a9e14d412d8349087638cc5dd839f03322242013cdb3001a11146cf813f187e30b40b88459104a000c516801f015232f41c385ff0b922ea427484f9115a163448a80e504c61a6c515802505ea391c4c985db0296236407b805f1c660ebc0cc84a1073e36ec0088118803f288430680270b1215d4284400d945a26a409f82c9028e051410880f1145a025c30887ef0006273c2bd8027145600940068035057a0f0416082ed0bfe121c43784170006123416a82c905da025c1e583c7029612a40aa86230cae007c03580b708ae0524070839b0abe08dc1d04035812e051c0a28a2d0c220bb41cb82390d660e2c4d4813f000615ec4c98a2d004e1fbc1648147028a084407889cf0bfe025c243877d13ce27b41e081f70592000c04b83cb078e12a403a40278fde273c51084710c1a16243708363069225ec0318508801b28b40068145028e000c2ae8097144218342c485090c2100967238027197a04fc2bd8445000628b434d85ff0b9236cc7188a29187e30b40b88459104a0e1c2238c7903aa00341f2812d120205f46cf84a10b3a048c01b8003145a1a6c2ff85c91452269c09f855d00f6109c01282cd006900de6ee85c70d46396434788d309ed00365168147012e051430887ef027e000c2ae8427139e269c2ff82590af60b241e5800d006b02c42114027800628b44e78a29027e17fc51084bb0dc222c416985c90fba1a6c18981f300c2108c2bd4025867a28b44e785ff054621fc44180bf0376123a00bc9cf0bfe12ec370847b0c6a1334476865b0b8619ac4238963061a1702006c2c9000628b44e7855d0bfe025c2bd8147028a184410880cd084e1df4441814b017e123c25286fa800b269c2a2813f000615742ff809703fe1a2c4c880c50af6014c1f984270c92191c1ae4003826a005c001829505261ac2001c097000a009401382df08ba005c0018a25006a0ecc30a81ff05e6195400681870d1204fc0c583b70d7e15dc39f896f008223a432582cf01c2219c1b5804304f6037c0ba853900e201bc23e86b109de094c30e4027802e009c14a82930d61009e0018a25006a0ecc09f818b0aee288436d840b0476005c0c3896f06fe11dc04e4025800a003409f80030aee00d400b8a25012e0b243fe8289131e12bc5148517144205442a288b30db6102c24884df031609a44a480af029611340bf8305062900160018017006a00340138a25000a0ecc2228db31b3e04fc61f8c2d02e2116441284130c4e2eec46383250a6a048c0d68d4f03ba358c21d8565122a061c0c580371bba00943aa829505261ac2012c3b30c4e28840ff82f30d7e061c2df837708e6009414b87db0406085c47486031c8a054429c8e33018a1cd4165402583160ddc239823b0e5a257435f857706020994421889511260c0c4e089d305ee1d5c0124037914600f4023824a800b000c00b8035001a009c4ae8577012e00dc1798055000a1a6434b8684806f0ecc01a4027944a1ff451485450aee)))) (q (q (ReplayFast.packedGroup 6 0x1d9c15e85bf0f66147c3dd87b912ba15ec0a38145000e1e344968197007219c2003c44b08021cb44eb895d09ea09543f686fd09660b9c462814d09a50016001813f0002003404b8005000e002634d87dd13ae25742ac857b028e051402c823d00120c9c011847901f500261e882e50ab5001e006809705120782002c44b00b50006003800d14560bfc00080050012007421d8d4f088a367c6d98ddd000604fc00d86bf0aee17e47238c3f185a05c422c882500160e1c6b18447028e05140e983df047a24e41e48c8f024219dc07981dd04aa159448a801f0a8a1c5409b8045014e09ec5d487df0fb62b6438f868f09d20b9c260849f06fa23640b989011c620aaa00fca291c660bd41658c79024618c41fd4007801a0004001813f028e051411e87dd139e006c2bb86d50eaa07cc2398006803b20b414a82930d610026002800d012e0a240f04005800604fc000800d1456025c0028009003a000c09f8001003600aa00ec88b0fb21d043a3801b0d7e15dc17f8147028a074c11e83c9005a03cc239846504f60a4429c87090dea178a004c13f0006003451582ff0012000444d801b0bf2074c021896b0ced00263a388a3000604fc000801b0daa17e40068a2b0fde273c01083c105fa034401b4005800604fc000800d1456051c3ec8263003615dc00488a30daa17e417f814503a60f7c11e893901a20a8c305866108e628a411185988003000409f8c3f185a116401a8171104a002c65e88ad03fa16340068003088e36cc00e8d9f088a245400f80050af5007e6ee801f105a0a5414986b0803f32f47238171104a358c6a785350876048c2e38525001e1ce46dd888d0ca607540be400f865e00fa002c00f001a051c0a2823d1b660074222813f187e30b422c8035197a22b46cf80050a6a048c44587470876353c00187d902e2209400581fd0b1a24540008a2b05fe391c6b18447012e06242fe85fb081e0ff40e1801f191e03945d484e906fa05f4329888d1b761ebc2928023054608bc1488473145238cc38482f51032243463c81631776022a007c00d028e051411e8db3003a111409f8c3f185a116401a8cbd115a367c00285350246222c3a3843b1a9e1f644518171104a002c0fe858d122a000451582ff1c8e358c0018447082e003c07988e9048626dc1f188db191e19dc30c8a291c6610ac01281550456140c63c865317522eec07781d9111a081429187af02da053a009ce47145628a471982f5002500b601182a307ce0322007c005001a28ac17f813f114600744458747082e36cc2228c3f185a116401a8cbd115a367c29a81230876353c3ec8171104a002c0fe858d122a391c6b18003088e025c43380c9004a188c0118ba914422eec1c1842b01ca323c63c865303c60814217888d0a4611243d78525029d001600e8001145615ec00682ff0006098c09f8147028a08f40028097059a0afc17f83910fb2000c09f81890bf60ff41f084030812007c16d81e503b605ac0fa8129121e00b41514005800a00bc07989b709ca236c514800f067e179a017c147028a08f417f8003012e04fc01781550252188c37f816b0366076c10d82270051001613187d911460bfc510860d0dc212ec1a488711102001412189b70c1628a2017c2cd0fb2000c04b813f0cb2052c33089930502258c4ab830d0bce28a42a281eb099e01e42cb86c7084208241e3888710410016002846902961984017830d00c206d2017ca2108f60204330814b061a01842cb402d83ae0e2a00fca21079e1c94357401d801a025c28f800d05120b243b3800114560bfc44d8003012e04fc2bd801f005a00bc0aa8667069204a40b586710c7e264403580290452086c0a480b7016a0074254836d0dfe01c41218718805f15ec0168003001a28ac17f800111360a241648767028a051c02180d70cee28a44ea89c3048615143348097018e00bc1e383f3084203141ee86c702ad010e3a3828905921d9c01b82550c7100be33480b9078d00b609f8003001a28ac17f80010512025c0c483fd105228a44a484f70546008e33882190251007e1448a2108e21834370847b0976044c26e888110fa007c011802d0cc2052c0cf807f0aa616b4175402d81a2090c27340238e3e043c20a401f90d60ff413c40078bae088c27b4005944211ec1068871040d000600185ff001a28ac17f813f0af6051c0a2823d0fba00040028bbb0692273c37088b10cbe18d4011802c800b04fc001857b000a00343ee8147012e0514000823f003e30fc6168459006a05c4412800b197a22b40fe858d1b3e36cc22289150a6a048c6ee85c70a4a10ec6a78e471456358c0138653111a36ec39c832f029e162c29585210f8600bc0728cbd027e11644a4800707061072017ca291c660bd41c040238f2a264a00fc69b139e2884238802f0dc211ec25d88b10692181431a851b079a170c0bb4001827e30fc6168459006a05c4412800b197a22b40fe858d000a367c6d98445122a000c0068145028e08f42bd89cf0bfe391c5158d63088e025c00f80e5000204fc001801f135217fc17f809700120554094862302d6076c37f81650366089c10d40019a9e128c29a843b02ba00040918ba900560cdc33383490252323c38c8bbb0dc60fac0b984b90ca60fbc63c80231b76081471987af02da140c0a7402b8006098c34d800d0af6) (ReplayFast.packedGroup 5 0x51c01984f711c1003e51680770f4a0bfc0a3823d12ca0e6c2bd85cd000e1f6444584f70192103c553824305dd003600082df0762051404b855105da15ec0a3855f09ee00cc22e83d0800b36cc0008a2b076205147238003088e04fc61f8a21177210e4095800b000a154413082ed05ea30b46a7857b028e0e2c22c88c70abe13dc27c838903ba00340008a2b076200142bd82ed0aa2157c27b814714420514004400d945a0604003823d1b3e323c11d837d18f2240422788a1001a28b418f8323060e236a006ce33037e37743ec80c9048623ba004c0030976025c11d83630ba222fc459845d07a100167188a29027e30fc5dc8439001604ac0018a210dc236cc0008a2b028a391c22380970af604d40a38c2d08b2151446384f9000a28b403b82ff0736001c647837d120207f44db8445001200045168077073605140a3823d145204d42a2857b0006288425d86e1012e0b24257891f00e61c541df846f029500266cf8009145a08f451084bb059a08fc48f87d900e608ec477884107fa106c1fa40099a9e12c406485191bba1a3c24e81be800f28b40c383de800b28a409a857b00062884370800114561f7400380770736015c0048003144215ec09a8a290a8a17fc00087dd134e28ac03b839b000a003409f857b026a28a40008a2b00ee0e6c0018097144212bc08b803a801b01140c38a2b05fe000c4e7809700021f740a3857b028a076c0d38030801313dc1d140079452001c09f8135000615143ee8a210af619fc17c8016800f025c00087dd000628a433f82f914560ec443189a7139e04d42a2857b144212ec2588715002a08ec41f88b30fc500164e78a290c7e03740e5841b06f1000609a813f00060004002895d0aee1b5426a801b13ae17e42ac86d7009e0dbc006872d04be14143048479071236cc61f8c2d02e2116441283870be22eec46384f9144203940058d63088e025c0a3814503a608f43db843f1bba20b40298d4f1b3e00240ee823b0e1e0f8c2b284c101e631e448a84f3070a2ea448081ef02ce145447c85a505ce19f410b865c800b001c00083b3087604fc00185f1177628840138c3f185a05c422c8825070e231c27c8cbd115a367c2508db3088a048c054819d06c20014072800d1ac615ec00e8d4f0ca622346dd87af0a4a003c39689d712ba228c3a382630b2616443d980d30bb624a4496803c801f377439c800f1c8a0bd40b18c790b0a14ac2908ba90a59007e2bf8162803b000c4eb813f12ba156404b857b028e051402c823f05461f6408f878d125224b40cb83c303121b8c42382a8800f0014000872d000604fc2f88a2112ba003404b82c90512)) (q (ReplayFast.packedGroup 4 0x1b8400080970af6051c0a2840b047a010415a85ef11660a1c3918802800f04d40038009001a000416f87dd000617fc00289d70af6051c0a2803313521f9c4d4813f000a0cb40018559012e11741e884f7129e251418682b306e6135411986e3041211b2004c3b30009001e510813f000a000c37081450af6051c2058008800b04fc00180050a9a199c2f08001145605142238c3f1b66001c6d9813f000a17840008a2b076205147238003012e30fc2ff87dd139e003c5108bbb01ca10e409580130aa2098417682f5185a353c0a3878d118e062c019835f09f22ea465e80271b3e22b400c83a5088a26a4008841f1b760054044839d00520f641704015892e0e7c46c8e32802728a40008003000a003c51082df012e1f740a28135028e00cc22e82990636129412d4007945a01dc3d282ff028e08f41cd857b185a001c0ca878d02e2323c34e86c70d8a1bac65e8035175222b4274837d02fa0ce45108bbb01ca259436185cd0022367c6a787d91116107c2228019074a10a46dd87af002626dc38a893b126a0c6c2e286250dc6160a008ccbd01ca0042007c9cf0bfe12ec1694005800228ac0a28005001e00140008a2b028a003400a814712ca1b0c25185cc802b025c00087dd000a0b7c51583b1028a000c51489a70cfe0be443186130af6) (q (ReplayFast.packedGroup 3 0xe942878ba9122a048c20f81fb0a0636ec29087af0892007a007c0091442001c00180050d2228a40aa89d70002025c2ff8147028a003c11e863705e602ac4d48089073a029401481cf00e2091c06a400f800617fc000800914420b7c003813f0f1a001404b857b135210d431188f30e020c9c0b586d508fa076c06783fe8013001c00180050d2228a42ac8001012e1b8445a8153001e12ec51681930bde010414a82930d61001e0008007145a00242e680050006051c0a286c301d1003604b873f059e28b417982df03fe061c1db8689038e06bc06f4009944200241d98004801304fc0018005116a001c516826706aa) (ReplayFast.packedGroup 2 0x288c50f813500020024510800f145a25942228d9f027e001c00180050d2228a41798655187e30b40b886eb070e17845dd88c709f203940058e33009a01241b78db3088e051c0a2823d0d8600346a78c8f0d3a31e40ee86a507d632f42218901033a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40000a0a0000000a0001000000004000800084004000810080000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40000a0a0000000a0001000000004000800084004000810080000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40000a0a0000000a0001000000004000800084004000810080000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [43, 52, 59, 74, 86, 91, 107, 122, 156, 173, 175, 205, 207, 213, 215, 234] 0x40000a0a0000000a0001000000004000800084004000810080000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ false
    have hv : Q7.OrbitH7.ext p d 21 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
