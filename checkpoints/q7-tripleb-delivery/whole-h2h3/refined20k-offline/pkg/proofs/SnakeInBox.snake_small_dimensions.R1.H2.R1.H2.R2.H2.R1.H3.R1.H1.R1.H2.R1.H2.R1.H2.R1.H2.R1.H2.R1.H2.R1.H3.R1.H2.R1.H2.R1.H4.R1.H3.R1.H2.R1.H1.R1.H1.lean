import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0xe21b42682d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1c22844e891) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ba3344e85d)) (.fork (leaf 0x16224446889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1f63ac5d8ab)) (leaf 0x1ea2d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ea3646a855)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x13a2340e80d)) (.fork (leaf 0x17a2b45288d) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d239c72869)) (.fork (leaf 0x13a26c4a81d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xc8589310)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1c234466851)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12b826))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x2023f460881)) (.fork (leaf 0x1d22a453889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16e27c4b893) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe615429843) (leaf 0xb8569236)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1962ac45883) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xba16c2684b)) (.fork (leaf 0x1822c457891) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1da3ac728cd)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x124898)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba3346284d)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1d6394718a3)) (.fork (leaf 0x16a2744a893) (leaf 0x13783e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ee3cc738e3)) (leaf 0x17e2dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1be35c698c7)) (.fork (leaf 0x14622c41803) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x101147) (leaf 0x7a0d416825)) (.fork (leaf 0x1de2bc4782f) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f63b4758cb)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x122894)) (leaf 0x2023045e8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e635c698c3)) (.fork (leaf 0xee1cc33837) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x10613f) (leaf 0x2102202402803004)) (.fork (leaf 0x1762b45582b) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1de39c638a7)) (.fork (leaf 0x13e2744d893) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xc157b2f4)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1be36c4d85b)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x10e615266))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x16e2d4598a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023c4768b1)) (.fork (leaf 0x14227c4e891) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xdd5b3364)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19a32c6288d)) (.fork (leaf 0xde1ac3384f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee39c6b877)) (.fork (leaf 0x16a2a4528a3) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023846f8a1)) (.fork (leaf 0x16625449883) (leaf 0x13683c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1da3ac668cb)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x104a07) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x105145) (leaf 0x7e0dc0f817)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1f23a4728c9)) (.fork (leaf 0x17a2744a88d) (leaf 0x133e604be))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x121812)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xea1cc2a835) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x4e01c)) (.fork (leaf 0x15e2b4558a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee3a473867)) (.fork (leaf 0x1b22644b889) (leaf 0x125643274))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xbd5732e4)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19a2b44688b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xf61cc35863)) (.fork (leaf 0x1822c456891) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1da3945686d)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xdb5af24a)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xee1cc31853) (leaf 0x12a824))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1aa2744a815) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xb4561234)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x15226444809) (leaf 0x105e04406))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xea1cc1a833)) (.fork (leaf 0x1622bc568a9) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1d638c5586b)) (.fork (leaf 0x1be2844f89b) (leaf 0x1408d0))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x123896)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ea35469895)) (.fork (leaf 0x10c177) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x14620c11803)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xc4d82302)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c23746a89d)) (.fork (leaf 0x15e27c4780f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762dc59893) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1c22844f891) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xe05b924c)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1da344668cb)) (.fork (leaf 0x10616d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1c629451883) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1a22c448889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1ba354668c5)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ea3746a855)) (.fork (leaf 0xf61cc3585b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x7a0d40e815)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1d239c54869)) (.fork (leaf 0x1ba2844e88d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xca58d240)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3a03c0700d119c33048050)) (.fork (leaf 0xf21d439855) (leaf 0xf15db256))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x5)) (.fork (leaf 0x1722c454889) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1ae27c4b817) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xba56d236)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b235c64859)) (.fork (leaf 0x19a2444688b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e22c457831) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e23b4728ad)) (.fork (leaf 0x13e25c4781f) (leaf 0x13d673282))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xd95ab248)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 104 [103, 102, 112, 120, 72, 40] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ba3344684d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1d639c718c3)) (.fork (leaf 0x16a2744c895) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xb255d2b8)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x18628c41803) (leaf 0x131832))) (.fork (.fork (leaf 0xa212423809) (leaf 0xda1ac1682b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f63bc758cb)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xd1d9c336)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762bc5588b) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ce31c53867)) (.fork (leaf 0x13e2744d81b) (leaf 0x13c848))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xc357f23c)) (leaf 0x1f62fc5d89b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x15e2444788b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1be35c4f897)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1822844f899) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xdf5b724c)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 9 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 13 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba344668c5)) (.fork (leaf 0x1de1bc3584f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e639c728e3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ee3cc6b8d3)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021fc3785f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xbe16c0f81b)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1d239454869)) (.fork (leaf 0x17a2744681d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xce595242)) (leaf 0x17e2ec4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b635469893)) (.fork (leaf 0xf21dc39867) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x5d03a)) (.fork (leaf 0x1762b4558a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1de39c718c7)) (.fork (leaf 0x1722844c889) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbf57723a)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1f23646a899)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e22c456831) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1de3ac738af)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xdc5b1360)) (leaf 0x1ce35c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1c2344668c9)) (.fork (leaf 0x1e61cc31833) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1ce2dc53827) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ae2644b893) (leaf 0x11f637270))) (.fork (.fork (leaf 0xb615429843) (leaf 0xb6565234)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13623445883) (leaf 0x10760740c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x20230440841)) (.fork (leaf 0x1622bc56831) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1be2844f88f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xd5da4246)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ba3646a895)) (.fork (leaf 0x1021e43a869) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x15222414809)) (.fork (leaf 0x1622b45282d) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e23a4738e5)) (.fork (leaf 0x17627c4d88b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xc6d8623e)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba3546685d)) (.fork (leaf 0x14224447889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1de39c578a7)) (leaf 0x1ea2e45a8b3))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1822844e899) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x12781e)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 10 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1a2334658c5)) (.fork (leaf 0x1da1b42682d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f23dc738d7)) (.fork (leaf 0x14e29451883) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16228448889) (leaf 0x11462126a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x17e2ec5b8b3)) (leaf 0x1ea2d459895)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ba35462855)) (.fork (leaf 0xfe1ec3985b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1da2f45688d) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1422744a88d) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x120890)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e234466851)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x2023c460881)) (.fork (leaf 0x1722a452889) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb956b236)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1c23646b859)) (.fork (leaf 0x13a2444688b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xbe16c2784b)) (.fork (leaf 0x1e22c457891) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13e26c4781f) (leaf 0x141852))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xd85a9248)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x19a3144684d)) (.fork (leaf 0x1021c437851) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e6394718a3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xc214427849) (leaf 0xb155b2b4)) (leaf 0x16e2cc53897)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be35c69897)) (.fork (leaf 0x14624c41803) (leaf 0x103e00260))) (.fork (.fork (leaf 0x10c147) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da3ac6586b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xd159b244)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1e635c69853)) (.fork (leaf 0xfe1dc33837) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x2402803004003004)) (.fork (leaf 0x1762bc558a3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1de39c53867)) (.fork (leaf 0x17627c4e89b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x11e88c)) (leaf 0x1f62f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1f636c6585b)) (.fork (leaf 0x10f18d) (leaf 0x134838))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1ba3544e895)) (.fork (leaf 0x1762d4598a3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x2023c4748b1)) (.fork (leaf 0x1c22844f89d) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x12689c)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 0 3 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 9 4 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba3346584d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16625c49883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1b235c6a8d3)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xba16c0e81b)) (.fork (leaf 0x1622bc5388f) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1f23a472869)) (.fork (leaf 0x13a2544681d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xcd593242)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ae35469853)) (.fork (leaf 0xf21d42a835) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x5702e)) (.fork (leaf 0x15e2b45588b) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d239c63867)) (.fork (leaf 0x1722644a889) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11d80a)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1f23646a8c9)) (.fork (leaf 0x19a2744888d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xda14426845) (leaf 0x2023e440879)) (.fork (leaf 0x1e22c456891) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1e23bc738af)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0xdbdb035e)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf61cc31833) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ea394628a5)) (.fork (leaf 0x13e2644b893) (leaf 0x11e635270))) (.fork (.fork (leaf 0xc214426849) (leaf 0xb5563234)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1922a444809) (leaf 0x106e06262))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1722d41c835)) (.fork (leaf 0x1622bc56891) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f63ac5586b)) (.fork (leaf 0x17e2844f897) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xd4da2246)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1021e43b859) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x12222408809)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x17627c4d893) (leaf 0x12de54278))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x11f88e)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x11018f) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1da394568a5)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1822844f821) (leaf 0x145683286))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xe0dba24c)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 10 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1a23346584d)) (.fork (leaf 0xe21bc3384f) (leaf 0x128820))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1c62cc51883) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be35c4f85f)) (.fork (leaf 0x12e25449883) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ea3946a8c5)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ea3544a855)) (.fork (leaf 0x1f61ec3585b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x102145) (leaf 0x13a2540e815)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xcb58f240)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1d439855) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x7)) (.fork (leaf 0x1d22e454889) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1422644b889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xbc5712e0)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1f23646b859)) (.fork (leaf 0x19a2744688b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x20238440861)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1da394668ad)) (.fork (leaf 0x1be27c4781f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x12581a)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xee1d439853) (leaf 0xeadce252))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1d639c71863)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xb355f2bc)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x15224444809) (leaf 0x105603262))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1622bc1882f)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f63ac718cb)) (.fork (leaf 0x14227c4d897) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xd2d9e33a)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1aa34c62895)) (.fork (leaf 0x105177) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x11620c05803)) (.fork (leaf 0x1762bc5582b) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1b62744d893) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xc3d802fe)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15e27c4788b) (leaf 0x110619430))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x14227c4e89b)) (.fork (leaf 0x1e62d4598a3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f63d479873)) (.fork (leaf 0x14227c4c821) (leaf 0x143856))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0xdfdb824c)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 0 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 9 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 5 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da3446688d)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ce394718a3)) (.fork (leaf 0x16a2644a893) (leaf 0x11862926c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1da3ac728e3)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1be3646b8c7)) (.fork (leaf 0x20220430841) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1422741081d)) (.fork (leaf 0x15e29c4782f) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13666527e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xcf597242)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfe1dc39867) (leaf 0x12d82a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x6a054)) (.fork (leaf 0x1762b45588b) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1b22e44c889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc05792f0)) (leaf 0x17e2f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1be3746d85b)) (.fork (leaf 0x19a2744680d) (leaf 0x10de14266))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1171b1) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1de39c5786f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdcdb2362)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 8 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(bitC h 23 1 5 (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1a233464851)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1622a453889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ae27c4c897) (leaf 0x139842))) (.fork (.fork (leaf 0xb615429813) (leaf 0x11b806)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b235c6a899)) (.fork (leaf 0x15623c45883) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xde19c27847)) (.fork (leaf 0x1e22c4578a9) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xd65a5348)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b235462855)) (.fork (leaf 0xfa1ec3986b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17a2c45682d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b62ec4d893) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc758730c)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1a224447889) (leaf 0x1358ba))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1622bc568ab)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1422744c821) (leaf 0x146685286))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xe2dbe24e)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x10f1cb)) (.fork (leaf 0xfa1b42682d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14227448821) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1a224446889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1722dc5a8b3)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b23544a855)) (.fork (leaf 0xfe1ec3986b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xda1341680d)) (.fork (leaf 0x17a2b45282d) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13a26c4681d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x120810)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e234466891)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x2023e460881)) (.fork (leaf 0x1622a452889) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ae27c4b893) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb8d6a236)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1c23646b899)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xda1ac2684b)) (.fork (leaf 0x1822c457831) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xd7da8248)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da3346288d)) (.fork (leaf 0x1de1bc2782f) (leaf 0x129822))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1ca2b452825) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e6394718c3)) (.fork (leaf 0x1aa2744a893) (leaf 0x1378be))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb0d5a2b2)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x18622c41803) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x104147) (leaf 0x15a29416825)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f63b47586b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13766727e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xd0d9a244)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e635c69893)) (.fork (leaf 0x1ee1dc39837) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x610a212422843084)) (.fork (leaf 0x1d62b45588b) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1de39c63867)) (.fork (leaf 0x13e2744d88b) (leaf 0x12964b276))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x11e80c)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1f636c6985b)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x10e615428))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x17a2d44e895)) (.fork (leaf 0x16e2d459893) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023c4748d1)) (.fork (leaf 0x1822844f89d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x12681c)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 0 2 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 9 3 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x19a32c6284d)) (.fork (leaf 0xde1ac3382f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x202384688a1)) (.fork (leaf 0x1a625449883) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1f63ac6d8cb)) (leaf 0x17a2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x130830))) (.fork (.fork (leaf 0x10c145) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13466127c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x121892)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ae35469893)) (.fork (leaf 0x1ea1d439835) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x5602c)) (.fork (leaf 0x1762bc568ab) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d239c638a7)) (.fork (leaf 0x1422644a889) (leaf 0x125643484))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xbdd742e6)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1c23646a899)) (.fork (leaf 0x15a2744888d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023c440871)) (.fork (leaf 0x1822c456831) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xdbdb024a)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xee1cc31833) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1d2394628a5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xb4d62234)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x19226444809) (leaf 0x106605262))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822c4578ad) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f63ac6586b)) (.fork (leaf 0x14227c4b88f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xd45a1246)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ea35469855)) (.fork (leaf 0x1021e43b875) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xc611421803) (leaf 0x18620c21803)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1762744d81b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x11f80e)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c23746689d)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1762dc59833) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14227c48821) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe05b9370)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 1 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 10 3 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a23346588d)) (.fork (leaf 0xe21bc3584f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16629c51883) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x340580a012223846010) (leaf 0x114e22442))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1da394668c5)) (leaf 0x17a2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1aa3144a855)) (.fork (leaf 0x1f61ec3985b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xba1540e815)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1422744681d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xcad8e240)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1181d1)) (.fork (leaf 0xf21d439835) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x85)) (.fork (leaf 0x1d22c454889) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1de3a473867)) (.fork (leaf 0x13225c4a889) (leaf 0x13a844))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xbbd702de)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1f23646b899)) (.fork (leaf 0x15a2744688b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xf61cc2d853)) (.fork (leaf 0x1822c4568a9) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x17e27c4781f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xd9dac248)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(bitC h 39 1 5 (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 11 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xee1d439863) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d639c718a3)) (.fork (leaf 0x1aa2744c895) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xc214427811) (leaf 0xb2d5e2ba)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x13224444809) (leaf 0x1318b2))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1622b41882d)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f63bc7586b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13866927e))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xd259d338)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ba35469855)) (.fork (leaf 0x104177) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d62ec578ab) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1762744d893) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xc357f2fc)) (leaf 0x1f62ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15e27c4888f) (leaf 0x110619268))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1762d459833) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ee3d479873)) (.fork (leaf 0x1c22844f899) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xdf5b736c)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 0 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 9 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1da374688cd)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2023e4748b9)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ce394718c3)) (.fork (leaf 0x13a2644a893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1d239c728e3)) (leaf 0x1722dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2bc5382f) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1ba2744681d) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xced96242)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21dc39837) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x6604c)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ce38c53867)) (.fork (leaf 0x1b22844c889) (leaf 0x13b846))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xbfd782ee)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1b23544c859)) (.fork (leaf 0x15a2744680d) (leaf 0x10d613424))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1de3ac7386f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xdcdb224a)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 4 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 12 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1e2344668c9)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x15229c52889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x16e27c4c897) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb6d66234)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19623445883) (leaf 0x1328b4))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xba15426845)) (.fork (leaf 0x1822c4578a9) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x14227c4781f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xd5da4346)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b235462895)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x19222424809)) (.fork (leaf 0x17a2c45688d) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xc758723e)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16224447889) (leaf 0x13583a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee39c5b8a7)) (leaf 0x1722d459835))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1c22844e899) (leaf 0x145e84506))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xe25bd24e)) (leaf 0x1d63346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ba344668cb)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16629451883) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1a228448889) (leaf 0x114621440))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1f63cc5d8b3)) (leaf 0x16a2cc4a835)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ea3746a895)) (.fork (leaf 0xfe1ec3585b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0xde13c1780f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1d239c64869)) (.fork (leaf 0x17a2844e88d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xc9d8c240)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1a233448851)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x20238460881)) (.fork (leaf 0x1d22a452889) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb9d6c236)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x15a2444688b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xba16c2a853)) (.fork (leaf 0x1622bc48831) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1e23b4728cd)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1418d2))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xd8daa248)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1da3746684d)) (.fork (leaf 0x1021c436851) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1aa25449815) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe214427849) (leaf 0xb1d5c2b6)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ae34c63897)) (.fork (leaf 0x18624c41803) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x620bc1682b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de3ac7186b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xd1d9c244)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ba354698c5)) (.fork (leaf 0x1ee1dc33837) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x640a813024043084)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ee39c53867)) (.fork (leaf 0x1b627c4e89b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xc2d7e23c)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1f636c4d85b)) (.fork (leaf 0x13e2444788b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1ea3545a895)) (.fork (leaf 0x1762d459893) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023c4688b1)) (.fork (leaf 0x14227c4e821) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xdedb624c)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 9 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x19a32c4684d)) (.fork (leaf 0xde1ac2782f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1d639c728e3)) (.fork (leaf 0x1a62cc49883) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ba36c6a8d3)) (leaf 0x16a2944a835)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021fc3b83f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xce12423843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1622bc4782f) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1d239464869)) (.fork (leaf 0x17a2744a81d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xcdd94242)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b6354698c3)) (.fork (leaf 0xfa1d42a835) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x5b036)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1d239c53867)) (.fork (leaf 0x1b22644a889) (leaf 0x126645274))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11d88a)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1b235464859)) (.fork (leaf 0x19a2b44888d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x2023f44087d)) (.fork (leaf 0x1622b448831) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x142854))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xdc5b124a)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe618c29833) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1ce2bc53827) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x16e2644b893) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe214426849) (leaf 0xb5d64234)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c23646b8d5)) (.fork (leaf 0x11e23445883) (leaf 0x107607262))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1d632c5586b)) (.fork (leaf 0x17e2844f88f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xd55a3246)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1021e43b839) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1322240c809)) (.fork (leaf 0x1622b45288d) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b627c4d893) (leaf 0x13d84a))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xc658523e)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba3546689d)) (.fork (leaf 0x12223c46889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ea3945a8a5)) (leaf 0x1722d459895))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1c22844f821) (leaf 0x145683504))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xe0dba372)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 10 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ba334658c5)) (.fork (leaf 0xe21bc2782f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x2023846f8d1)) (.fork (leaf 0x13625449883) (leaf 0x115623444))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ee39c6b8c7)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x102a03) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x103145) (leaf 0xea1541a815)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1e23a472869)) (.fork (leaf 0x17a2844e81d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xcbd9031e)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1d439835) (leaf 0x12c828))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x87)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1722644b889) (leaf 0x124e42274))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xbcd722e2)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1b235c4c859)) (.fork (leaf 0x13a2344580d) (leaf 0x133836))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xee1cc33863)) (.fork (leaf 0x1622b454831) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1da3946686d)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13e675282))) (.fork (.fork (leaf 0xde19c31827) (leaf 0x12589a)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xea1cc31853) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x110a1f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x138840))) (.fork (.fork (leaf 0xe214427811) (leaf 0x11a804)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19224444809) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb214424809) (leaf 0x720dc1a833)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f63ac7186b)) (.fork (leaf 0x14227c4d88f) (leaf 0x140850))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x123816)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1aa34c62855)) (.fork (leaf 0x106a0b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x12620c09803)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1762744d88b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xc4581300)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1c23746a8cd)) (.fork (leaf 0x13e23c4580f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1762dc598a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1822844f891) (leaf 0x144681286))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xdfdb836e)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(prev h 13 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da3446684d)) (.fork (leaf 0xde19c2782f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1d6394718c3)) (.fork (leaf 0x1aa2644a893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1de3ac738e3)) (leaf 0x1722dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1b235c63897)) (.fork (leaf 0x12622c41803) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f63b4758e3)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x122814)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b635c69893)) (.fork (leaf 0xfe1dc39837) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x79072)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee3bc73867)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x128649276))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xc0d7a2f2)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1f637c6d85b)) (.fork (leaf 0x19a2b44680d) (leaf 0x10de14426))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1da3345688d)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x2023c4778b1)) (.fork (leaf 0x14227c4e899) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xdd5b324a)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1c234466891)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023fc60881)) (.fork (leaf 0x1722a453889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xb7d68236)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b235c6a859)) (.fork (leaf 0x19623c45883) (leaf 0x10960b264))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xa213c2684b)) (.fork (leaf 0x1622bc54831) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1be2844f81f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x124818)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ea3646a895)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xba1340e80d)) (.fork (leaf 0x1da2c45688d) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d239c728a9)) (.fork (leaf 0x1422744d895) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xc7d8830e)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1fa3746689d)) (.fork (leaf 0x14224446889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x17a2ec568ab)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1822844e891) (leaf 0x146685508))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0xe2dbe37a)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6ec11d4395872a29721efc315157a0c421eaca530ef6197c1ea43d9887e297a1eaca5309b2271434441b7915206dc45743cf94ae04ec10943c98c6608921ddc7d711510ee64588b0f115d066e0cd8a54875f169452843a9877a0e9e230843a874b118c50a8a56872722e41c943a387320dfc1d0c345068e088a1cac36b112a0e4e45e823a872316a4528438b956a1c621b8c7cb12fa24ea1b7c84f10a608921b6c39914a10dae52e8891037622521b4c31b064208a21b3cee31de50b7e16f8d4886cb0b7c6a3436385be35121b0c2df1a8509e613c8c5a86bf09e462c435d84f2315a1adc27918a90d6613c8c52850b0a146264357850a312a1aac28518910d4e1428c4686a30a146224295852a30ba1a7c29518590d3614a8c2a86970a546144343852a309a1a0c00b183d0cfe1578bc8867b0abc5e3433b855e2f1219cc2af17850cde1418ba6854f0a9c5cb4335854e2e52154c2a917110ac61548b8684ff2de4158827f16d50c2e1588b668613293c27943079496138a17fca4b09c10a7e526829e851729241454131949204c204fca4d013d0bee2f785f114d50bb63e4897d12790bae6ad87d91ab90b7e69e80011a7d0b5e39c873b0e7a1cfc11d82d1907e210c5354197832e2952161ca530d1e2b6c34642bf973e2e84155c53114b90a56611825b18490a166208c43029329540a4863914ad0a066188aa3186509e6627826718a109de2b98a5884e7303c6068be3153a2f9207cc0f917f1002e0058c0917f209d400582ad055e30241398bb917922f6c00582af050630241398c0b17e22fcc5f18be517ae2f1c15f8bb684eb2f3454d8bce84e72fe45d78a931761002e1618277055e2f2c1568bbd05562eb41538b9d052a09d413c8281050a09cc0058ef11dde2cb2005c00b167509ce1398b48850b0a145a9428185022d8213cc27916e109d613a8b80852b0a545c74277855e0ab414182a705522f7c5f08bcf17922ee45dd8bb117522e5c5c482d104fe09dc5b48b6b16ca2d640708b5685a32de42e08b7485870abc156828317ea2fdc5f18be5056e2f6c5e48bbb057f2e9c5cf8a8d17410ade5f28be3179a2a5c5e742b185622d541258b56856309dc5ac42af977e09945e042ad85060aac5d54283855a0abc141827f04ee2dec5be8b7516d22dac5b28b5901be2d5a157c2a917150ab61538b9885570aac154829517190aae1538b9a85532e0c0018b84854f2e441288b92852b09d41418b7e84eb09e413a8b6e84f30a0413c8b5e85030a141408b50850b0a1414a8eef1dda2caa14ac00b16710a161398b46850709d413f8b6c84eb09e413a8b5c84f30a0413c8b4e85030a041418eed1dd62ca2141c00b166d0a061398b4484ff09d413b8b5a84eb09e413a8b4c84f309e413f8eeb1dd22c9a13fc00b166909e61398b4284ef09d45a5827704f23b9c7728b2284f3002c598427784e62cfa13ac27504ee3ba47738b2484ef002c5994275968209ce5268b3c80172924597400980122b64005427180122b5c005426f80122b54005426d80122b4c005426980122b34005400780122ae40054005800a29ec0034267800a29e40034265800a29dc0034003800a29d40034001800229cc001425b800229c40014251800229bc001424b800229b4001423b949e292c5334229949a292453242259496293c53142239492293453042219472002a10aca350015082e518800a840f286400541fb93ca002a0f9c9e3001507be489800a83db244400541df921e002a0ebc7ed000d072e3f58006837f1fa400341bd8fce001a0ddc7e5000d06e63f08006836f1f7c00341958fba001a0c9c7db000d06463da8002831f1ec4001418d8f5a000a0c5c7a5001506263d1800a830b1e7c00541758c9a001a0b9c64b000d05c6323800682df1914003416d8c86001a0b5c63f000d05a631e800682cf183400141558c0e000a0a9c605000505462ad8006829f1564003414d8aae001a0a5c555000d04e62a98006826f153c00341278a9a001a091c54b000d048628b8002823f1454001411d8a26000a08dc511000504662868002821b1424003410b8a0e001a084c505000d040e28180068203140400340ff89fe001a07ec4fd000d03d627d800681e713e400340f189ee001a077c4bf000503a625e800281cb12ec00140e18972000a06fc4b70005036600384b50009035e00384b30009035600384b10009034e00384af0009033e00384ad0009033600384ab0009032e00184a7000102de00184a5000102ce00184a3000102c600184a1000102be001849f000102b624b8008815711e400440a988ee0022053c42700110296155800481470aa4002409d854e001204dc2770001024e1398000812309c4000408d84da0002045c267001102261328008810b054c002408382a2001203cc123000101de090800080eb047c0004073823a0002037c0b3000901b6058800480d702bc0024069815a0012033c0ab000901660538004806b028c002403380f20002018c06d000900be0358004805b019c002402b80660002014c02d0001009e0158000804b00a40004023804e0002010c0250001007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080170005004600080150005003e00080130005003600080110005) (q (ReplayFast.packedGroup 6 0x20ac52d45058d12294a26fc82d14b510f64188a5a869b10f452f433b84a21462154c76d14b109d6004849a80a327342298938809f01440278a5b09be294a05ec34d017a305c60c8c0f181a09cc13a80bd182e30342f38c0e84eb29440878bf917fa2fa41548bcd01862f3a05ec50506762fe413a833b17f2144428280bd05522fac5e8833909720afc19a82b109d60c2c5b18a8116c9144619d8bf90a0a29445f28be9017a0aa213acbe317d209d415440bd979a02f45e7417b82f6294a287c0c7018a088a286ca510eee14bc1d7450b873e23a41c045098dae0e4a212ca5109b21092275c4eb16ed0cee19d8c00897f12fc75d4507897e3ae2282c33b18050afe15f8ba2897312e45d9450394ba1f3447c88908a0320bc52d44ff94ba0e641cf8a5b0f9a226227ece9713b63a6227dcdaf064636c227ccce50e82339a27bce01117e380a279ca5b05e2029417944f19a460a5469044ed99e633d46728ce719b22adc66844c38e56295a219c37d152a0e1a17ac2f514b50ed652d82f914fe0bd20cfc19f14a90e9e1c18ac106f90d0645d88b714d50cf64288855066f0e9c52f42b794ae085c10842af882e05741f942ad8ff2134441642958f322962142c3b3076a0a0e2a385d0850310cc52f4279813600f2097c6710ce6089207cc24b0985026e097862314a501e603c809b044503266d783331b61002e14084ed04f20a141538c3f052a0cf419b800b05060ab41578c1f181a30845e682b701f22f3c5e68c0f181a2e7c5d080c90afe294207ccba7177603e45e78c0f0b5a2ec207ccbc9176e2f1c5ee8bf101f2301219bc33717ae0d041398bec867b0d04139833d17e2301c0058c2089db12ec634428198fa31ec2768c6b050231b2276c2a718760d5c1af834f8976319a153c34f09da0cec60382a7067a2fca276cc1d067630045fc8c1b181e2a7c606433b854e2fbc5f682b7055309fc5e942a784fe0cdc5ec427f867613b427882a7055213ac13f44f1857e2e92276c4b9176913ae52a8b7500ca2dca274cd2f000e34c2271cd69000a35aa270cd77059235e2267ce31121a38ca260c4c11d1e273c74644c194b6130474689d11d1d13065298e8d080a3a3a25fceb708a63ad225eced304e23b5219fcedb00123b7219ec33717ba0cfc25c82ad17710cde19e84bd057e0cda25ec4b9176d0afe5cf82bf14a2023c5d044bb98ba296433a8c5e8413082452b423999ca08e467344b9975e15245d844b78996168225ac265045112ce47a88ef14d511e6528839b08f20eba258c9c3137112be2b184cb098512b62da83ae895715842b18224895327044dc44a7927a2c3449f44a5911e2972109c21314ad11062208a5e8947247c490822489431a2c529445393f2114c52f449f8baa049c24ec5e10475070e0e081c3044512661fa83f914d1125e2d38a50892b294c0ae8a53025a06940c0448d843204b40f54483878e0f14111447b87ee0fec5344473921a0c5a205c83d108e08ea1f2ca5d112a2c3444b41278baa049c2e84259912229720c6c21b0451048e2ff860114d504764bf897b12f225f411d85f90bf629aa08cce73130239d201fca5d0476147c1c98896807b079454481e88077148c2d040398daa1b4453540318da61b645354021804228b452c402f8fe20892013c61d12850096552819c80471d143a68a6a8043009c010811d00620f7c52a8023004e009401c803f007a296c01d8a53004204742058a51138a0f94018802f0006092c18a831108461f6408c8a5114a611cc12c41198232106c52c411994ae294408c8afb0c6611ec5288a5b07ca06ec0c6892912ea109c11d8123115911ee112852314b9046652b81190f22296208cca5114b60f940dd8a5708f6046c08c8a0f0e5511ee5288a5b07ca295c2a38a0f115a1cac4b5818d08f512064958929044911ee0b3822488f314ac52e4477993232ba21acce5043e339a1f1c7d7031f22cc57488ac823b00e401d803d007e000c1258435023a296c52989c514a2106c52c414b9132297208eca5114a611cc52d83e30816296c52989c5121a295c2a381bb14ae294c50783b9115604740c9818f044a08ec319814b0cb61cbc0aa8688831b296c0c681911059052e528814f0296167a23ac6170c1d1126750826d1d4510d601d8a53007a296c01c8a51005e00fc00180250042092c23a8435138a0f8c12c4435807200ec529803d14b600fc205425994b229545298a5b14a21594212813908922a9412c819d082e108c1ea865f0eda046c0aa8225125210d2224ca550342066c0a481470846106c11d8917089111d63bd8a5888e71dec52c4471960e27ca231cdd31bd1115e71e82691c7d111e760844688ab0e4c45644518e6a295a226c417062111260c9842712e110062008eca888f1004764443992f625e453544358fe626e2219c445156210ea213ca5b037a072c415442594a21dec2b285a28327296c0c981951055106e529877b0cbe1066529868b02da1a220ddc14d037608ea205c40b14a110462b08518881f187411d440d882e0c4a205c3e307d229620ddca5b037606fc41541bb829a06ea200cec504de3b1a1f7cacb07090fb6583876c87d7174457685d287cf0f9c52843e994a21dec2b285a08343068452a43e78b422bb42cf429f8fb20a7a1f2c90111da0e020a8c15104750f8e47b8a5c8377) (ReplayFast.packedGroup 6 0x196e39e823a87070e0c562837e8cb3330c66c45018a022c2421e465783ae22c20a8c547115e06dc0a885d68cab14b444d4171927205c44a044c9899203e2329ca5b138219463e6864f89be040c29a464d872608ec3e3854e8c97270448b863c8c93177c29e85d68c8f29743e68a0304b1191652d84d9139a137a321c5430675190630e83928c7f29442ef8529075d18f62ee85fc8be317c452b447994ba280c281436d86da0e642ef84788c77206c40c89408c7302fc06082228c6f1f4452e463594b60ff402682f0841f0834552820e8ac702fc06085c4822f18b42b14115822e0454534463193ea297c22981c5088118be0e681c9059918ae26680f88c53294408e85dd09a605fa311ca6b0872272449e461b824e175408585dc8c2b1a1434084a68c1f197432c82248c1b14ec3a2855c8c17134407c46098446070c3014607825618160a1853081db294405f80ec8c0704ac0a7c1590a6104de09b814f0bad180632c81228bff294429585df075d15ee2bd8a5111d614ac2ef877b075d17f64a0893f0f9217ee30f823a837b24fc0de89388bf3246c48e82248be314ec39e845188a22bec2af45ef8446070c09245dd92fa25fc11d42ab85562942025ca530352012c0be402594aa00940cd40438576030402145cf849e095c53445c7808203040ad803683a307440e7822281db2944120808101d917161e183c10445170e0bc8aa702f517060d281a9045116ce5298241025605ea021c04302ca00da2d8c575067516be47c8a5c859b0b3416782228b5b20f41918a5a89eb362c6cf43539b16369219ac33506a5138e6758d0089c333ac68344c188da335225fccbf19a912f665f8cda88d711ac65743438686322a25dcc71191512e61a18c84892331c4642448f88de138c676446f88da138466b446d88da1304660446d88d612f4658446b86b212ec64d435986860d64643434386a20d0c6394263945e13d2099c2630265028613180a0889311bc236429188de0a421abc49108d50a8e24882a2851b123c146427f84fe0d5a15fc27f17fa0afc25c8c1486a309fc1a8844917fd0d961b284be89d313a425f45a99ce239fa2d3ce6f1cfd16967388e7c8b4739bc73e45a19ca6398a2cfce531cc1167671083608b3337fc70945979bfa384a2c7cdff1c2116366fe8e108b17374c6f545879b5637022c1cdad1b8116066d68dc28aff0bac6cb42df9a1a0b7a2b9cd0f05bd15b66718cf68ad3338467b452799c633e2283ccb71995002e0058ca686bf002c652435797fa0d4213fc35704fe2f521abcbd117d50cfe766833e869f3b3476840bd817a323a185c0bd1919002e05e800b19210a9e1858c74817b141c1a7835f06ae02f41538c3c8a0f0c2c63c44f1861631da19fcecf067d10067618400897f3ac425f44eb9d5a141a1b2ce8b06c913a6744836486c73a1c1b144cf9d0a0d8a1b0ce2f06c10d76716835c88af38ac22b84cf1c6d115e22b8e4285d73564175435b9aae0d6a1aacd5506a90d4e6a8835285bf347c16f434b9a3a0d2a19ccd1b06710cd668b833489c7334c270ccbd098332b425ecc970977320c1acc34318dd0d4660982be868712e425d835906a230d46088342897712ec63044b997f611265e88be685632d94158436796c60ac219fc367067e12f476c433f867e3b821b3c367089212f476b4449867e3b7a1b2c3651d3e130474a436588923aa21b1c3631d3a1304749436388923a9a1b0c361099e38ea1b0c4571c8d0d761ae84cf1c710d7622b8e4485d70d741b082eb1acd0d862718d7486bb13846c1435b86b60d741758d6486bb138c6b9435b89c236021aac35506b60bac6b1435b89c635c21aac4e11afd0d4e1a9835505d635821aac4e31add0d4e2708d7c85bf0b7c1a984f11a590d4e2748d3a86970d941a584f11a550d2e2748d3886730d8c19c84f11a510ce62748d36866b0d8419a84f11a4d0cd62748d3486170c2c1ae80bd18720d52185c4bb18c90afe15f835b06a60d2c61b42bf8976318a158c33909720afc19a82b1061613aa26dc4db009e294228cce2707363892257c7f50ff60ecc1be412584b6058c0a081248937094428f8518890f0944293851880f70944040807a88eb243446e83828887294c4e186230d1d105612584ae8247096c23a411d92f225ec091811c807729442b5803a88230944208425f852a097a1d4c3a914bd002620a80090762121c24d417f94a2168c572839082fb294c0be8aa102fd10fe52f8443159610fa1f6c3ed14b102d613280b48acf110c52f443b8876297a222c44514bd158e3998a568ac31cbc52b455f8e62295a2aec72d14ad156e00387a68ab31a44529455780021ee2136c26d13d109be1378a1c892700143f7427184e2124a2aac5a114a1154e2d18a508aa309942af454f912e29722a6c89314b9027e2a4809e84f7000413d454b912a297229bc269122914d641a8a5a8a6720cc52d453184b60492290c25100f503ae0758a5081db03b452842f185e2296a01bc24b006d06760ce8a5485df0bbc52d415784ce055a214c26d085106660cc8a548307060c529451d82fa294a038c00300e105e60bc8a528a3705fc52941818302294a28bc25b0c1d08361068a56841f083c52b426b800e09aa108c21114ad0be617c8a5a85ef0bdc52d42f385e6296a28ac68d14a5144e3478a528a23))) (q (ReplayFast.packedGroup 6 0x149e2b6852719ca339c66e8cd1156e333a365c553027215521f6c3ed0916297a103c939040e24f2337c45313ea1caa306c10b01fa17622d0ca5b09321b2a2cfc94d14ae10e42ee89530c1913c627885a086c30d842d0435586c2167a19cc33906a90c2e1858ca0817b02f465145a18df216821adc6f91cbd0bae1ad866f05d636623c2c35b1b29119e1ad8d9286bb387c1ae442388462952124ca1508ce295a122c24514a609243c28a508f03033c3c0476380221e3a2abc7d30aad1d0e06587428173032c3b1405f8172017a209c1630825181e37385250b6118160ac8606855b0ab452d43bf877e181236ec6dd14b909fe13f8a568a03140452d47a18916114c4f68440851718dc14542898c6e292414442878c6e292414346c18d82325225dc48f09751c8e37187228f3f1ffc3fe82248f3b1f344e084de8f37297c241834c8f331f3452d47959c3a0d723c9c8530a860ee23c7c5c50d551e3626c84db05e11e264288a5e8f03177430f893a8eff294c26586648edb186428b47638166213c3eb87428e471494391438987660e2213bc4db0a09030e061827714a11d6e3e686448eb313c42cf47458fea296a39ac7350e8a29a23abc4f714b901960328a54806b00d402c81e68dfb382422bc6fd1c32115a107c439094d01be4c78e7480db083c52b406b80d601bc0f3406780ce01b40f3474f94a20ebc56d84968a13324c64a86950a111d3637886ef04491d2e0b9823a8e93007400d81130da629423a2cdaf066236c22abc5f90f7e155a3a1c4a30f8a155a39acdb1065a36ba017c7f7005d1cce5298183150606020f4c621138624e2034c1e300d207a2398ca57199e13e4397ccd919dd043e5288be5021d063610c818c8e5b187449c472b94be11840e2843e8e4b295c35a816b02a11c8e42f8545067513b667a84ed199e3362390c4cb01f11c7e7068e791c3a39ac1ae871d8df239720afca5302be05ea38dc52b047518160b186048e2b026c49b47138f22130a387c06308990aae3bb852f0aa9023e04782aa82f7294c1fe817a8e1b24ec57a894082f701340bd47098252086401e42118fae155a106ca5704222a441064707825609040f1432f865e29a2382c24903c51c0e3ea88ac8e0309540cb46b1826a14c20dfc5350c9e06fc11d449d8bbe1272042c1e3010a079a332ca530c42270c282410f84e60d440878bf88b3b296c1778ac305ed146605d8a5104ee0aa21b3ca5d0d621532153c367190229545298c6d0d260a9c6448c9c89fb13f433244f18a32167222bc51908ad123e1b384f0866b19bc19a43558cde0d52158c3670562123c683435b8cde0d6a2bfc66f0afd0c2e1b3830a8dff0d9c153434385620d9c1a140bd86ce02f2260c36705621302237c367056211ba25cc2b106ce12e22d7c2b106ce123c680446b86ce0ac4235435986ce0ac41ac435186ce0ac41a8427386ce0ac4139446d86ce0ac42368cda8a0f002c28344e989fa13a21b2c4fd06c90d8e27e8362899f13f426745a18b5e16822cfc5af0b3d0d7628c835c86c3146471183608dfb16bc72746f98b5e394237bc56b0ade08920a2c1450a611bd60a382108ddb10d467946eb937626fc53546dd8a9a2c242a544138826050c0cb455994a6156457a84a08db7339411b8ce685730ae415e82228dab14fc45646d3981e179c60646d1813618840f546cf94a6132c3c185048d6f39cc35b8e748d9b0ac41b3846b19011b2e179831d863a0c7c534429986d20a6418b46c9811e0962263c4e7098e03e2363c087043607aa362cd9b1b7a36fc361c4fb1b4636146c746c199261a4c3698a5288eb36e46dd84fb1b0a13d2166c90d08ea0e1c05f82cc84ff1e44378827e8d7f1bbc52c46bd870e0e0c16086388d77122c52f8a2714b119363ec847286bf1f1449c400b86ce0d7c35d8c7f0d32193400546bb8616002a34cc69318d516be724892d1c950d9e618809b18650ac62d782b109b60d9a2d7ca530b5e0ac434c8a5109ba0d9a2d7ca5b06ce014c15845198a3216bc52d46b98d4e2942326c2a7017915de3268a5c80af15dc2a0833a8043015c01080368d6f26644cb823a821f303c0878c0c832b06fc0ca88aa80bf017c020c041006d038607080df0ba11ad62eb80f30ba1195e0dc86568bfb296c11d85fd0f92072c29a46b38bc6179453546b195ca052a357c5df0a76175a02ac02100aa00da356c41307e510462a084108d570a6c13d46a9837e065445646a791fa2972352c045006d0fae2a383ea8d4717ac2f48a6a8cf719ec29a46a18a8e1cda34fc329045101f604b807c8d3b399c73b41b5992606d464a42bf9902124213fc541098509ce13f8273057d1a6e0f98a6a8d330d9c02782b08d2f363c6d1469599261b3c64a4693992606b464a468f8726063c1dc87d50d1d1a461c9818e8d1f14f411d468d917a14f4457468b9cb2399a344ccd90d0f32ec661468599ca1d3c673416b8abe05ac261414d8296053412c467f8f9a27040b8467d858e0b0411145af9c4a16bc71346778e7219da33dcadf0a6519e630f897f126d045e52b873b022d044e6078c0d0223044408982288cef1cfc53546759bf2383203ec07d0a4119be6a586371a9919b603085c6853b0a7413d466b8a0a040428946699cd639e2333c3b30865199627484cf080213ac1a78447067d198607e810b0ba5) (q (ReplayFast.packedGroup 6 0x23860238182856f295c12782b688ff34243f7439788fe0e5c121472b8b8a1caa292cc9d10ad015e292805691bf36e442f48db84ce17b246cc2fb0bb9234e67788d291af07240e6822291ab093c13546e3998a0b7a02bc6e300ad234e6d18d050672363a208c6f10821234658089b8919f270448b8b011371031e3ca8e09018d13f66de858d10961d646f285a31bf213f20f2c1e51542079a466c4771989031e22b80c6919711dc25f48c99b22368a463cdf5118b36e442f8de0906b36bc1948db088eb11d442f47318f9a200a38fccc50e6113f638f84fc8e63333c3988cd91069230e6fa86fc9183341419c407f80fe1482260cbe314a22fe436984c0917f22fc52d42f794b60acc37c831d05ed090e1218270917f0be454182f68cd3168c38e866909f9147611f851c916b18cc3b6489f8f9a270444f46118c22189c3ff48b39406192a458c26309c90eae12383ab04e122ae1d0837c911b17242e6888c914b0894303c5430c0d228e27d8d849143116c2258566913f187c4a1489d8f82084244cc8bd0db9225e3e58942844f0cd42718ce5044e339a44ac4d3112717840bf48918a92019a447c90d121210ca446c3930771222e3ea818e911312740bf46d58f9a129216ec8bd0da90b0e37882dc82d3294c4bf861d0ffa05a4161488594562962441c4530acd220611d85dd02da129a07fc0ff075d21f6329864a85bb1514035421d85ba05f2109c21d042521ee12282a890f30e4c29583e490e700fc112486f8d4e23ac1c046478a5e191a26ec4dd10d723dc3e684de90c7052404d853088eb366c6c88da308e9218610b82128823148c20848258f962092424c7c504b11bce379823714b52106672823319cd20ae57485da901312741d7474184ca08ea379c17f00a608dc42083ae8d37212411241ef83de1a6a275c547141e019a223c4eb088d031e41580c685bf1d0441582de8d9b1bcc40486cc89fb20ac27e42b190121bcc158458b8e82162a231c74108c50d0e40483428983202437984c088df2024379846e8973202425c45af90121bcc2d7446b90121bcc235435990120d62139c80904e511de379847688db1bcc404846c8a0f1bcc283400b8de6002c65b8ccc880320ac20044479056111a42fc7411b9d21763798cb490af1bcc659484b8e823742410c84b14b6208417c484b91ee13742aa464791ee191a424c4810c6625aa222ca5f088a2acc1a648478aca12742d5484586fe2a641c348218d4e208232dc73b0cb5210e297877714b6159424e83910a1a014c420c6a705e10116022805c907b143c1be463594b60e6431a4167886a333a0aac15502ce24e238ac09b12762c7438a483599e232ec25f4833845e29a2418c4e7099113862708338905f026c1df42ef957e0bba416c4530f9a2502415cebd14223afa3a0ca5d1b8a21546e344ed99be13b211bc3af15ba0e42113c741044e295a119c237046608a2379cca9038e32aa376ca5719a2337437641c794b21bcc0e38a56870b0e641c24405880a2092413c71d1cd520964be8940823f1f5408f482389c60cd2029c4db00a6294a410c0530aa9207e4be870c903b287c5118a6a903732ec21a8cc30e5d206612086c6902f303c60685f70bea29aa409c3b301760e021c2c3b301760e12408c34906f9203e20b82b5061920362148a689017105c162830c86a320245fc86d306b1043e4048351021d20265e680c3179d1f9e6628cd90fcd201e2338da68243297447b852f0949047e090811f115920163f987f90449200e4e0894090031b943738224845b0da4116831c86a31b4c1a847ff8ce2145a3fec971161e25ca3fdc09b12711fde0b1816507410e3e1d6838f07011ee630e84a68f63297c1de872a8df30e3437c434b867233bc68243398f720ce216fc7b90a4e337c16f8cf30afe34242c3834b08c6119c2c68da70eb236f42d18dd10f6213f219ac7b906691fbe3dc834a8ae71ee42b947ed8f720b7a3ddc9cf0f76296a2d4c32305e5031e732835b1cd616a427e81191cf10176063805d006d0f760a383dc8fd701940cb47e594a223dc26c85548d8b36a4362468799e613b427c86868fc71f9458d87e28fd3324c36b8c948fcf10d4677474b8cd61d2c2894271889e09c23f2c87f10f624da3f1c87f10f624e21ffc3ff139e296a3f0c96b163625b234fcdaf1b62032434f477d8ee21df453547db8fb629723efc005047503de04380f68fbb0e4c3d1853f07710e5652e83950a561e8a3edc71b07291e9652e88b90f4914e61b4840c843b087410b8a68893721dc3c9420d8a72126a09fca57043204fc10647d3862e2a1418947d19b5e102c6d847cf883e018c18647bf8c66145a3ddc4051386294a2b6ca510ada2b6c2ff47b99a26091468840bd817a3204644462b8ade18aa3dbc6210f9a17ce49b8b1b127117b62f685f304751ed6529804f0482060a016c02d030519962a386b4852f0a5c13d416194a61dd4332405f82c2017a3d9c5750af208920d5c06307660c3205ac1ab034e29a2035c5230675019e4548b15115500d6033806b006a02d23d8cde51cf21ebe6fc8e6b1c1a1e5438e454b8a961b743d6c39b14b51eae3c885650bad0fae1f587a992121e9e48683808f4b1f2c1b347a3872608ec3ea88b289df13bc186478f898e177237cc39714d115b6528852b0bbe125a137c9fd04dd) (ReplayFast.packedGroup 6 0x1e040218399075618dc140843307060d3c1d2845f121a0eb406180bf122e1c344c0802712722c5442788530136185c112860f0bde023413e85a10c42026c52b80ef01ca174409385d50a92177408480030942063412286d10d8e023c0688229079e12922d0c4c70bba099429e89db00ce275429c831d045a04ec2d040278d1a030c52b8637004e24e400186b50136188430b85490a8617bc000827d044a183c0c684c701ca139c2ea81090942091436886c701a21b241e78228902b2fe413982bf1caa13dc7558119122e24e4501866f1036399446085a31b1e1b1442e8df91c1a1e5438e8e6b1cf20d9419f844706c639dc7338e5908ae38246fa884b1bc116860d78156879f20541e7824f0b411ee62ee87b902a1188e31189cb0c4627fc49c457b9172273431b8763127a09e430e803f0432086c00186b50af608a24f0c771040e188a46cc97912f623624efc9690d990216042813103c52776120817703c5276e03280630ba1276650185f893ab1f6418949d18c3a24da37aca5708c21bd24e7c09d014a11ca397ccc30e5e2302157c3fd055d0eae1fc83aa857f12ec15f88569393185c49c426b835e09aa3e9c2450e950a0e3c882828af7027405287d28ae329442b8877b0af620b42ee483d876620f21b3c3670e5a0e4a4e3c1630445010e0308042937f202c387808d014e26fc14442e78c6e0b9c0df41b3835e06cc11449bf880e0a442044537868214da41fc63907451e8e26b883f106d009e3d185dd004d26f62458a2714bd26e667787ee936f1eec48b88d08607295c5078302936b08ac0ab416f92fe05bc2534719819e187c38c45e194ae283c3fc88050e9a0c0a2a9ca5109aa17842a942ab94a215bc15549b18aca2162228c45114ad048658a8120935b36f42c54901904613e44814191832224023ccc79909bd269e3e688369087210c528499f873221124cec6f710b1239634f82650fa11f6e2a388ae8e2f1c5c3ed484b9b3613ec47244a9900a12a23e3c2c110951c5e3e3836689ff14bc5284479940611e427f87170fc52266501852d113106fe0a681bf0295147e45e851f0db90d76704835c9333271c4bc8940932f04ac09247738ee60eba1c4c0bb0711263e502826e93131e146d3417d808e05f24c3c5e90475261631c81c504460e8403d81f7088123f647e87d08cab22f432a41ed83da17424c1c43914d6271c49e48f38a5623ca44dc52b117a226a48ac8a10b1624524bac40b0a2125ce6cd8d911262368c6c284fb11bd17e611285f90c3224e24b8c7c5042118d652d82bb0c691c6636f865b0e310d3e22989f506990cfe1a7833e92d7148c12c4969981e17b460642ab94a223dc26682aa92cf2b3c1a6495d85660e224acc5c7074525361398490929336f442e462587420cda309c9210dde184c31287fe92770d741b049359b0a24c2471ccbb198612f447149339bf6383229bc4b30a6d24c61a9885f1b3613d2481ccbb08de208c0b38334920303bc3a6483388b2112c21f422d845a08ac18e42c38ad60b0a082cce519ce08e441940998132041c08243a787420e9a425c3450d55184611d83930aa10fbe47583ee8ae724ac37286108aaf02cc065855685d715cc17547ed8fda0baa2bfc5730afd10063f6857e869f10041a7458b9096162a450c84b1bcd21764258de486170c2c42e40bd817a21723f7cd0b0fdd215e64f8856892f125c52846f38de6294244ac8e9121a23e4162838690b3240c52c482d912a29423c0c8a114bd1d8e4e7882c8e8703543c046e181661d0a006c00d0ec5015e42c805688072474370439788060e5a38fc90114b1191e3238a5c846f08dc528441388262952319c6ef123a18cc3004131813604c2184c065061112ae255871e920f241c0a248ed8902243a181c6330e250bf617e8303086521be6078c0d11da044a410c09b125d140e22985028fcf23dc2d583e509aa0e4a3dec79112011c4e52b85470e251a8641f85368c4f283c31986a082a71ff40a984a68b6716cc11d85dd05da054c3fe45b392fe189c3fe42bd9c1a37b46fc4045857a01122d7c7910d69025652981590b6501fe062809500fd056e0ad815904450cd62d78334870b0acc1cc83851596204a022c15b00890bd617a8a508ebb294424f849d0eba05fa2dec5bd0f2e16d41a083b885b718b4249421d85b608721f7c39b07de21ba17ac82105e912ae25587e689270e4c2ee84930475153e11d800503190ce63de854e85630ac419c42ab85562942481c6df120524be4e087cd127114ce2998b110a21249e2a38a0f0d5e175c35a85dd0ffa25d431689258faa1272491c53d0aa120ae4bc8439068223c41f2449f893a20ac24f4703941e196c1c98702922b16346fc87591c1a1e54489ce651caa04643344911853a019a487c805113a0892479c8bd0a9d146e23b84bc818f37d470680c689271f543e584928303060453e851a854f0a9c42b485f9b76217a255c8f319dd125e24e84ab092d236e6078c0d11b6044a483c09b127d21f6501887c92071ddc480cb01055101ae035822491ff17c408b823a91fb099c34f48f389f23342271c4e3066923b600285ec8bf7060c04d89388a3b17ec25341a7834e147245ac35b1cd5138e46584e28dc31b8445a40ff81fe1552473ca5519021a4c23748e59b46237a471c71f086a33ba371c4770dc5)))) (q (q (ReplayFast.packedGroup 6 0x1ad4507868d02a2177430e893708a60d3c22281c70e4904c6053840681cf13bc30540e394b627341c0850b13660b9a065c4b50e95029650786330a8e1e4403383bb0fb21ecc0d580a4810b296c4e682c50912283c31985470f2218dc4968093078e18e4144829302660214219883d070624341cf80670fae1ecc14180a506de134407784de814b151c35a8a0f0d1a1ee2042c3c7125a27341628489141e18cc2a38791086e10bc1a487f70742020c3db872d010a204c1c0890d07761f743d986b4813b027405283128107092c5078547140602141c0890d07720eec43f82250f661d3432140039caa28ac162848909ee37b470a8a271d5618dc52b8cd1086a071467d800314b63614065892d01260ef41e38e650c7204646eb8289052604cc041842f0fee0e8403080210b8e31ac37f80bd001615a420080e3140632ec0428cc7102633745fc8cf304e611fc15f8467103623046c786c51b5221742c08df908c6166470687590f2a168c38e8e6b1cf20d9419f844706c639dc7338e5908ae38246fa8de11262208c25f857b04f2063404e80a50819038e162802100c2296c4e686370f6e24e413c818d013a029420640838006032c0498a2b09120f1c31c8289052604cc162892d14ae07145138637082e10cc41e8383121a0e7c041829515e21e2c3cb80e30272114c501863107e2021411189850102148401e81e50406084c09840e3878e18e44968a5b139a071424482c508f2038c1e7408394560b1424480cb078e024c41e863907060e7c1ce8433076224340018289052604cc1c7892d14b6273452b81c5144e18dc20b814d01ce114c501863108b60fc41f082ad010a0dbc11189850c2e0204290803d03ca079c49e81ff040604c411e8981010629a40d183050851053651582c50912032c1e38093107a18e41c1839f086624340018289052604cc4968a5b139a295c0e28a270c6e11e40718a5b139a18dc49c881f0e5a0b9c0a686170476135c28886610a8620122bdcc6b139a0bb449e83d512fe2f944ef42138106067a09ccb1514b6273449c870d094a185c047836f0496134411184df0a22148407785490bb2183409c85dc81cf213c52d89cd12721c3430b836f0f66134426f851101de186a071c4530c620e94346865f07e202144c2822304f20204176893d03ca1f4c0f3408580c2171c01b80e301ce0212065ca2714ae07140018a5b139a18dc06582950f161e5c1098347068a0d243fb89170a2a114c50189fb13fe10fc1d281f5127a188c4bf897911de241445b868f0b7a1a82109ca5b139a0714244834f122e200c4978999079e25ec30b836f09660ab2065ca57038a12240018a5b139a0b1431b841704260d1c1a283490fee0a241f98917051e0a441518409019624344e782e908a6280c337829f08e60c34053805b00c206341d089970e12101c11482470069032e5158489058a084c1a38345122e105c3fb83f30692289c52b81c50006296c31b858308a6280c21f83a50d1a0b6405b80cb0f2615d42a1887711521f640d582690af5160e1628917082e0fcc52d89cd0c6e24bc396809b0c2e17bc12580610b8e243c3c985750a860e4c35a83b310260e744df41f5882e026c13c85ef03ea01840cb4515922e296c4e688030e5a26644bd84b3136606fa1e7ca5b13321c344bd84b3139a1cb44d981be806b021c01a42e9858a296c4e6892f0e5a026c09285ef0c72018401b850b089a136c0a6897485b30b1448b865f0fee0d244e6841705d2092c06080610b8e00dc48784db0c2e145417682d911010ba648b865f06920d141a389cd074217bc12d809b11da201449e85790f1d0b6636b80248427245c0018a5b139a28ac2448a57038a0d3c5138445089e0b1421983ad07662434140845f074a1e0431b84171272207c386872d0c2e084c427836f0f66134413482650a7a049c03389db0bae03bc2f6850104d61f64189426b814a0cc4199818d14d2173c114823d04d509a607285dc84271a3c07280cb0166243a072c7b30d6a150c3078225100a131a001ca2b058a010c06880030f2e1e2c14a84170912270c1d58a57038a289c31b80e5068e0d141a487f7074217bc1f981410136245c1fa82070c4624e41348905116e114c1dc843f0a92117c10940e5823228ac1c28bf904e6123c05e82c50912010c06882af18d60afc66486ed19a2295c21a800b0ad233ec23f82eb000632042488af1144e07146eb841713860e6427d8e5509ee37b470a8eab0c6e0a0421983a907060d3c1d2890d1cca02fc48b89390e1a1cb404d86210c2e17bc65d881b000223043c2858308c616343ac85a301ca399408c85a314ae10d46688e5509ee37b43f48477097e208c6c886c510ba37e470687950e3a39ac73c8365067e111c1b18e771cce396422b8e091bea212c6f040e58bba1a3c29e885306de019c3078d9b1b4e36f442e8df91c1a1e5438e8e6b1cf20d9419f844706c639dc7338e5908ae38246fa8de11096363c6c382d90ff22754032860a81a312240498027878e20fa001ccd114ae10d4515838517f209cc24780bd001615a4021848909f633ec72a82c509ee37b470a8a270c6e105c1578dd718d60afc66486ed08fe0bac4e18003068e0d143fb85ef07e6026c1748d8708ce160c231858d0eb22052001c41714560b1424489c3070a0abc52b8a27038a) (q (ReplayFast.packedGroup 6 0x114c028870d0e5a185c40f89990f6608942688409004225ec52d87cd137a270c32f8433121a26cc1568a23098e12cc20385dc881329443bd8888880f1e2c29e85e90bad0f3e09a815681cf296c3e680e6872b27343db41278baa049c46c4035831a00d411443058bb22bc42e941fd875a0f7a0fcc1fd03f200f2176c7d900cd0b9e0d882288007000c5138a5e85ab016c18842bf898e08ea127c24f10c100e645b839309ae00e2151c457118e3822004c46504ae0022150c3bb0f65084e109864f055a1aa44394293872613bc3ec818e852324341d98724851b1c344bd86228517270c50186210be50a262be872284d70d24476824b0742073c092424982921c4a11ac36f114908ce0b289c6842719ec52d42038292065a0dbc235046208a20cac3b300c6105c186414d8392181209bc2bf0d321492099c63305860892084c4d302fe04242ac40cb8c520474295874e807300e425040918aba15845828a5680df01bc739407b839a01ea010c2c50ccd000e06583490122000c52885650ef620b45138637082e0b141a387f713860084244841701961fdc4e18347058a0d24048800314a2065406585470692000c52884110f2212243fb89c3058a15943bd882d144e18dc1de865f0d5a029c07382af05aa05342518133121a242c1ef870f00ca01842ed83a1077e026c2218207127a24e40fd89ff0d6504ce2a389db026e04ca0cac195125a120c0528061121a06da0cac41713860b1431b83f3122e039c05282d508e6273c0ca402194ae0714010892d077a10c42418061000a24340db4021838a122420b89c3058a18dc1f9891706ce114c21f83a503fe1a3c1c98ae9115a19343ea82d50476127452d852b0fcd00160ff839300c2295c16283b90a9214f4036823b0926086410d80050b5a08a40108375089907fe30e897f127906de4e7880b032b0a7c145828d0541053612584cb074220bc28241378d5e0ecc1ef413382621c3425384530c3a10fc11d8249036d04c632b823b0c3a1d2a073ca5b11ee26cc32240cb8912032a071ca510aca1dec2ab860f044a132c20a85b902fd032e0018a51019623ac2b2877b105a289c31b884d1212038c52b81c50ae2039c496870d0c620e94347861d138624f2073c63713860a041a783a513a20e52071c909109a294447585650ef620b42a38411077218cc50783930776187411284cb07d2270c3f140cb81ce000c52b80cb077a0b1424483c7012620f44968417138629442b2877b105a18dc098882d14a218dc48680e2826304c43c58797026629442b688bd0a7a23ec47883b9087221a438641338bba1c3449e86310c3a0e9411d84930d1e06544388869095904c652885650ef620b432485dd0e1a24f431886170c3a0e94347836f10e221a426583e881cf000c24480cb125a0ef416283c7012620f420b89c314a215943bd882d0c6e039c50785470f22159435787ab00ce17743ea893d0c3a1272073c90d01c7273c1c386a7051617fc14785dd054624f414f861d08e608ec2d6849281971224162800314a215943bd882d144e18dc4e1828101c6289c2448281058a270c0018a510aca1dec41686370f22284c053834f019621141c3890d0d5e17742a389370f56019c30e892481c7295c0e2834f074a032c1c3890d01ce2c6c4bf897d12721a3c24e861701c60dba073c637122e1c32071c4cb02fd032e4168a510c6e1a9c2ff85dd122e1c32053c1c70e3d02160e382a88107213c52d85470f220dbc3d984d10506276c09b80ef0626102c2804003800628ac1628489144e18dc20b80830756010c06889c3010a0d141a487f707420fcc0e4891705aa029423989cf05160a3c151829f07b60efc2b3809b040502161c28399141e151c3c8863708660e0c48683b1075a030c03386b50bae276c3ea89d5063e02140e381c503fd021648b834d069e112c3868a6912f225ec2ee80070bd62072041c00314560b142448a0f0c66151c3c88a270c6e105c52d89cd010a05345158003010a296c4e682c50912105c1a283490fee0a241f98291122e1024052890d0106072431c83a1070201842e3839d02621132041c637144e28ac1628489000602141a28289051e0a8c20b8a5b139a0d2448b80a5121a24144e7890b010612241628345068e245c32f84170fee0fcc1a48a5b139a07141748453140627ec337843f053e07e41868279007a016c03082ed127a188c0bb83a10ee21c2406540838522102414981330cbe18cc07182c50912105c52d89cd06920d1448b80a51216241448687f707e6283c31985470f22114c50189fb13fe020c05380e7013609e41df8531053e0524186855d00b608ca073c0c3122e197c4e68a0f0c661e4449e862312fe1dc43de86f11366243c26383930b3e063a053ca0308a6296c4e68917014a243450786330a8e0e04285839d055a23b42ba86f1090e190c4ee887f080e063c053864c8107114c1a483450c72020c1d040e392721c343968999013625ec3be80e3018618e43de83bf0de226cc14f80e7121d05361408433121a0ec41d983ad00ce1f543eb87b30d6a0a0c2eb89db013a275409c836f09a203bc28084df10d20a1c147835704260cc431b844b089e045413589550bba0534234426b922e1c32109c445069a071c0ff420388a624e20ffc16b0abe068e09b823a829b099413541398a8e) (ReplayFast.packedGroup 6 0x10c1cc82c5137a0abc003865f0006039c1a287f7068e0e8446b825b1366287c4d789ab1346288c0a181150bde026c094803f1446287c4d9865f0ee21d9407289050871039605c897f12f225f41a087930772089429e82be807f048c22185050cd605cc26d817707261f34072805102aa1344414843f0f1608941d282a9023e00fa0bbc59d06d225f41328880822b039c3fb80a700860e841a288d7082e0b144d789ab1346050c5118a1f1366001c32f8a5702ee295c20b8043058a1fdc1a28a23134626bc50f88d707421dc43b08115120a283c21c871310c6129a0bbc791024605dc48280b90272131c3a687bc82ef029452b41558f9a0144103843f074a25fc4bc8439096624143d1868e8287129c04d83bf0a6205243fe413994ae283c2ee859f05b9048e12d80b90f6504560528a5681cf0b144de89c3086624340038281074a1a34053839906fe030c02182af0cbe000c4d989af027207141a780b90106131c0a182c5137a029c1c28417135e001c4e18433121a0a0409c80a50cbe0e641bf80c3136607141a783a50d1a020c26380b90f020ec41d683ab00061d7c3b086b50a92150c0738225022a048c0a4824e828719ac04d8617024a08942a181428273105c16289bd138610cc4868007014a295a072c7c10421029e52d87cd03f2296c3e682c5137a2714003865f014e0d143fb83471366287c4d78a230272295c0e28155121a241457482e908a6280c4fd843f074a02e40ff81af033e07cc072821311f221dc2858813031e030431c87d90bde265c405844300ca176c04d818b1305055609c8a57058a26f405387f7144626bc50f89b3068e0d1452d87cd138a001c32f81550272295c0e280a7144626bc4d98a5b0f9a271400387710eca1d840ff851508a610fc1d2868d0d1e0b640bb865282ab0a2c05c81ff033e055452d87cd03fe071414a878b0a2a114c4fd843f03ea0e944c1868f11de1e8a0aac2a903b6200c49c81bf02aa026c47c826b1026147c13441f994a223dc4d9864481cb0d1412d863901c907ce14a878b03ea260a0d7ca5b0f9a1dc40d789830a16026c092863883b7071452d87cd08a610fc1d2868d0d1e0b6424d8652833f030c07287b282ef221c3214139858a26f420b80a70fee288c4d78a1f13660fcc1a3834514b61f344e280070cbe04e40e28177038a0b1420b8a5b0f9a27143b880a5121a24140d782e90a1627ec06085ef0136260a0bbc0a5121a24141748453140627ec21f8201040a07e40bb84430062067a09cc9af1366296c3e680070422001c0538139058a105c3fb8a23135e287c4d9834514b61f344e2865f141e02940ff890d120a076c52d89bd0ee21d840d784390e26142c2538149018218e404d88d70a61076e3de874d0c16131c14941af94b61f3426f85350c2a1a040f9820714d504e616287f7135e296c4e2865f018615d42bc8765121e039612d8617074201842e38277006d029e52d87cd058a26f44e28007004210cc140890d074a1a340538a5b0f9a26f43c885470c660a8409c40a794ae111422989b3135e288c05c89390106145430b878b01c9020e2ee893f104a103a003c2c5137a270c1a4865f01060abc0538a57088a114c0d789af137a0d241628083014e0e6421983ad14ae11141408461089e114c22f81c50f020e94429884f0006039c0038549114e0454127814913561f82003c9bd058a0e641bf80c308660eb44868043070a105c4e1865f0006050c12d8163024a050411283f3013626cc50f8a2307ea126449f84c70b9e001c2ee87eb087217ac2ec41af94a21dec2b28109135e06420cac6cf0449064641281910c3a25fc49f419194a21594204823b099615b41b788671391045618e849905f1039e4de82c507320dfc0618043088a0a0422981c5074a197c00187cd00a21c3404d8617024a08940a1853d0bba26cc26340a7935e151c3c882c5137a020c157834905020e9442789c30cbe039c1c283b3108a2944408839b0ef6159428c80a70e9a0d3c265817f08320f9c2df840910da045403340e78f220b144de8083055e0d2414083a510a6213c4e1865f0006039c528877b0aca029c1a781910f9621b443383af0bfe127430e80ea832329442b2877b0a8e1c3449c872d0c2e0894265817f0ab210242f185e503f606e44c880670442287c535414388660e8c48689110c7104560dc870c81d71d2c49f40e78a8e1e444de8281074a0b1420b83ab0732010c219837f121a0ec406180bf00ce276c2eb87d9053a0c4c119822311ae0c7c1f989ab069a0b84171844b05ee045411e80e7124e03ac04381db0d6214e2073c1430826022c0ce4083935e296c3e68349137a214c42782c51386101c52d8349137a0a041d282c50a8e020c422802111f210942df82ed0329020e2a3879114b61f341a489bd05020e944278417058a270c0018083038e1d343b5834d069e1344225844f00a21c34396809b01ce296c48688950866109421385b90eb9039e03386b50ba2175c4ed87d9053a06e40c8840d09de127411d84df0a020ca4199832d06620ec4528826511f208a44c08a6906fe08ac0d783cf0c71020e2a3879114b61f341d28853109e105c16289bd13860d2400180e714a210cc48680670fb20a740ff86330f66089404182850496134439b80ef11ae14044a984df069e18ea203ca57088a))) (q (ReplayFast.packedGroup 6 0xe601c8a5280db00440364133856604ca18aca5d11ee1c5a084c10914a507e623581f883df033c0f742f9933a296217bc0d90e310bd606187bc85db280c44f4297852e294211ec0af04790abe15a82ae85d30ff44db42e791e62972170c89914b90b664198a5e85af213c44e42cb88e2297a161c2c70cd9017e165805e857f0f043e342b190a60b0a152c8530c0d0a8600c801503690a7e00f801b036903b65288a53012a03b411142978bc61dca149c5c314a50a364fd89ff14d50a2e1b48315150e0c5a13ec9c3010509de16482af0e8909ae52989c509b2106a134c12f044a20143d9860a849f035c127425d8dae128210cc219034a055a113c7570b1a1d642d18e0d0f2a1c747358e7906ca0cfc22383631cee399c72c84571c1237d46f0822708e906c65f28a5117f211dc3668c93192a1a540d8886e849f127411d853d0bb106ae0ae8a5283370b1420b81aa805b1704114802d033508f63fc812f0c5508e64d88a5884672a9c0cc422f8292065a116c9c31382294c0268a5a840b107c03182050f9d08864de8a58842b295c33b86df08a102e645780b91159084e1d28a0d087508463e18210841709f414b41f983f22302103c3b505e905f60be8228808f0ffc023418d8482063401a812d0079081655f830e833f067c41c82d6826f123c52a8c81191204da101ccc30dda337c34341b1836229520ffc8f90f5907e6087848f19121494662846d0956059a0d3c1a714a507d672a891483e723dc44d41c392a23992023ca530352011c2fd406d94ae070c0c6806c83df034c26a884683b7334419a41818302294a01dca5111ee00ea0ddc39f0d7106de48487da836b324c64a8a55036a0b9a0b3c10f091e3224292849108ee238c65d846f0562059c27041af921a0ecc324419f8cee20ec16b419394b627343cc4105820a0c9408f41918d4e2112010c4890041062e1b788ec82ef0c44051830c82d30a541014153874220f20a8c66b0105050e4e1891701cd04e6231858c82670e641d0838881930c6c19080c88247097413a40978d6a0542036c09700d9047e6728ce704722104117832b065d045631c837e821b1a543f4823a82171dd4310851281cf18744bf84a681c7153c13c40cb8c4627ec14640c9836e08b205cc7d908e5029e46f8973106a03244208822814b246c4b8409f981e17d460640038006289c52f40858f160d02021c65114b5000e5158002807322ec01c400994b623dc3ad8a5a800f283c16e40058fb206aa001ca27000e00241e3808506921fdc21b8431074224b4528877b0aca20b44e1824b01c6018402182c500060f8450f8a23000a05fc26d878d06e600da042c007125a0ef400483c7078a0b144de8003107a02140528a510ef6159441683bd125a26f44d983e1143e26ac4d18a230172027c2ef811d014d027e0bf86f30996164c29180cb02a60892042c04314a21dec2b2882d137a295c5078633010a04542ee809e800b018416284170bbe047404184a7161a18740028493121a0396191831081c7283c09987c50fae07fc34840a78106129c318861d074a0282052c08514a21dec2b2882d143e26ac4d18a2302a6064443480ca81430e4c445823a813f294420886330f2215944d989ab0172249c3fe822501c618b42658408810b29443bd8565105a0dbc265817f0bbe1774042870d10da219c1f4408590e221a41f4404394a21dec2b2882d14b627343e688f709b21f940ff856d084a144420481bb0106178c2f28193107627ec105887114d608540c74009800e0f1c1e289bd0c72010c004800680bb280c1ca4043858a010c1d1403f920a10e2004ca5b0f9a27341e283c70c7224b416289bd082e197c4d983f1143e288c05c8009069210dc21883a1049601842e3803709b6140426f88f911de142c409890d014a0014085810d01fa156418287650ebe1d842a1860f044a0aa430b89e080130ef44d980b9144626ac50f865f125a296c4e687cd03fe0f141e38639058a26f40108433070624341cf8653055a14d41c9812306de16cc30b81530c6614f4497820714ae18c41d2806712a6145c3b3876b0bae17a40f74007807e26f405380071366287c4d789ab14460b144e18a510ef6159441682af0cbe02140e280e5068a1fdc1a3811f082e0b143fb83f307ea0fe41a38345038a1e044e18a510ef6159441682af0cbe092c03080e7001205a405c839302462434407844d0fb20c6c190832305c2063c14f818d092601741d282a500da0994050809e823f0e842f7825b0286026c221850502e6132c1c980b9044a150c29183e50b1225f441581890c2103960e28281069e0ea41d287a502d208ec08f868e810b0b144e18a510ef6159441682af0cbe295c3c8808501ca1fdc07383a1028605dc482813882ef0b1420b80a481cb29442b2877b14ae1e44042882d069e0d9c3d287c501ca132c3a682a882ab295c3a68712822b0db408a868c82631f140f4412387721e4c29e82250bba054a004c1c514a21dec2b2882d000619bc2308009028e0d9c3d282b70f9a039426d82f6823f0db408ac90d070d039e16287f70586151c3c889c30aca1dec157865f04960184073890d101e1f6437082250dde0aa2073c24b01ce187430b8393044a22bc3e283a511060d9a073c505094e136c098805d0d5d039652885650ef61064204403f814e) (q (ReplayFast.packedGroup 6 0x5a404840138026004433e8106821f043c42b8c810921065e0cb8a548b9f25fc2ee83930a5a16b22e1c23b0bba225a2dfc51b069616142dec4350ab116ce5fc86d3097116c6292869904e512fe4658699097d16b652e8a030a99064e0c98a5a896f1bdc3bd84b688ab297c21d8a5d06921152085c10b14a516ae23f84e08b4316043764559999e232a09bca2b026d09ce13988571902253209bcc810ab2297c1c28bf90ace322452a81370a4a215c34985ae826f29542d08cfb0ab2297c1c28bf90ace15f429387ed08fe13b42d6855914be0e1467d8bf90ace15ec3c886df14aa1dd42d58c6b026e1c7a2d6ca5318da16b22d7cc6b129916b6349894d119916ae67d855914be0e145fc85670af61e4436f89bd056608e46c382c30e3e0bd42bc857514ba0e8c12d818a8b43156452f838517f2159c2c08c811912149442b894d18d61a4c52a459f824229720b9c4bb119a05cc63541218f9a280c09086468083141c020457b8afa160429386ed0af50bbe3fc82ee845f247411740378d4a00da1a1c567068516766df885c8b3336fc450458b9b7e162a26dc78509b5164e3c28da888cf119c26d458999e21fba2c2ccf111810c2e1858cc68b070c2c664400b8616002a05ec0bd198d160605e8cc88afb02f400544bd8d9a12f225fc6cd097d12ee3668cc4821f043c25d448f821e123a139c273097500b60168a54836327340d842cd91ba0b32209c0af0825145639d870280db00540364109821229420b1c51514b904a60b1812885e3270417843b587660ed22abca2714bd0836429820c87b30f6452f44298a821bc42d841c1838210a216bc7f305ad08f6059823c814b213c05241b18c4217743e68a03128504de640830b17f2159413981b1026e155a0d8cbe5021e06c22acca2714b1010629380408aaf15642ab857b88fe1fb2020c0410fd915c652b8cd1086a15a22b3c273091d15666648cc509d90cce1de8332847333ec20085670016155c2ac8527198e32ec52c879104722f9408781368acf0c2c640447194ae334421a84708ac3295c66784f908e115666688a57001610d42b44557801633242934551850a0e022a7ca590a971e4411c446f861632ec0058cc70a4d06ae00181aa83b711bc0ed4533981e17dc606453183921c1a0edc90103b5148e2b98224833f275c0cf451f8a66296a28cc2c30445145e04d808f0e221c12256c7b30b5d08ce52a841f028e12b412a80630465145650186d487c7213c1f141358c6e1f3431a4129825204d41e3853086bf280c1af450b94a21364365450194ae1b7c3c885f082e71a4c52a416d82da05cc25341bf82e206fa0f9c36f03e513fe4328a5e89eb217c6cd84f4895b2954031841f095912c648b84b084db25e413642cd837623dc1668a5089fb0aec24483f289e70904246423794a602cc05789cd09a208da0cbc233032d11962e2844287a30f4423244e19b36136c2c388a308cd11961e9830c889b1e7452d419b87320acc40941078766119207bc10701ed028e0cd82c50766018c051844c89bb296c02683fd07320aec2794041840611fa01bca5b008200dc26e8a5089bf06ec1c143d988822b441ec402b94b6294426c877b001200ec4024029805600a20a6c3c30299136e2c08d9b1b4d131e158818a896b0ecc05d84b48923043c24842f78eee14bc50182f6874f01141d344b58cfa0b0c455440994a60e5c20444ad94aa051c38044ab88ce161c6d3846309f9126e3e4897d0815126616487f50ccd121e644852486bf246c1af4479944e297a23bc37d121a13aa23ac96f163e25b2239ca590f221c7a0bac61f02ea1d543a886eb127d11c666e8cf288db26344c98a6a845b2704116402980520c321f8c2c507e10efe3f483be836312440d841a1826a0682235c52f0b55059e6408a5514a631b40b3405780ae100c3cf4469922e177411d87c910050bbe418864a845b08b43dd82ef14b50a4e38a870d12821eec149446585361f3a22fca2714bd116e2c4858507c905ae52b87910a8e05aa22bc62d12fe245c4b742ef85de0bc2221c62514bd10a60a0860285ab133420a429986d2107c16a8298884b0ac434d44078a56101a210c1e703d6114c410441590d6296a1f8c2c905660fc213ac45f084209d2209ca531386132c11b426384c60c22208c825128205c421c878b0d6a261c2eb42f18f7608b4178440f9b361a7c2c3440d8bca24142eb41f589f636f470a8eab109607d2205c94115ee24f20facded03e9100e3388402845f1db41174409816a1cca0b3c69302cd0a2e159828a880f177c45e892287f3035c06980d9141e02821fac4cd0f390fc64678a5a876b24342a387aa840f0ed427f8206832713440c941e9922e07a21f4c52d0aa10b5e49482d687cf071401e43cf9b0e201a1dfc6950e8206d21d5c381121a13aa1d4c1c70dd20cda1d2c3c707410e7e4a58e648737296c4748798872b18844e181bc85330a64114438980060abc529437f94be259c220436791ee13644e689a6866b06b42ad423794a6183c2824053872208dc0298a5a8667057435643318a9618dc178432f81ae03544b4432d886a1a1452b432b8aca14ac47b85df09b21dec2d5430b8616324c05e86ff18da31ac5558c94864b295c509846885ff296c02982fe860f29440278306862f1fcc2f0402d805a294a0a8c15114a5) (ReplayFast.packedGroup 6 0x3a427382a5032d03a652e810701d10646273862a81d30b5c3e68a03122e27044598731125e126c0d289990c3218ac05780e901be12a44eb8945128e287c4bd852d0f9a280c351853d0c221d4c259843903ba077c033414583223362092c6df05e9041e5288a5d028a294452e810704ee04920a2c0f101fa1f3450181d90bc205141e283c7074a18e42f584df0a3d05161c489c10be6051416b861903f107663e688e903b104962f082c5024a1f34501892d078a0f1c1d28743100617a41c985dd03fe14b40b14125858a1f3450189c10be619e448b864b05ae288c04d8619072614b4170853d0f6604942fb84a510aa23d447782cd082109de52e88e90f9a280c4268655116507f664082df092223320ecc0fd01e227043fa8836820f29740d5841714ae1b7c3e68a0314a201945078107116603f407881d90bc20b140fe892d078a0f1c1d288030c7211dc4a9871283fb1f341c489c1028a100c16b81f981de08d20ecc7cd140623a414481d9125a07e44e081dd8bf203bc41b41d98006294c1c4827713820e6a083ca570dbe14fc39e810683ab1dbc3c387390ab5051607e85ee8087280c3e6817111d2213402186550bf904860ae84fc823b1a8c2eb411585660452075ca530cbe270c310839501d5027602283a080db159452e812114b6009417b86df14ae118437386e514562974297811d0eee019420f82b3013a245c0a283c107860f4c189830d035e01b4272856312b101b652d83230636280c36f849304ce1d0c1b487c51002092c0368222828b009417b81c70dbe297437386e5013a0acc52b8a270a5e1ddc03283a9067a0d1c1a2815b03aa139c27288010b8e1f5c3708443028a026c4d0835e83ab071c52b8461087e280c0a382d90df60e5c15b81d503ba076420386f504fa095c0fe840885f3294c63586950ba50bde08e87770e3d07f6159831d03f900960128a5d05ee15ac2b789c105ae065a0cfc8d1033e14d217bca5d004a23dc184811d0eee0b5c38f880101be188c2ef88b2844f146c2fd421189ea3782103cc890b61045e52b8a0f022d07e63f8885b0421069606780d50c7900960128a2714bd00963bb80250dce04742b5871e804b26f4012419599a217fc52b4025804a28ac52d811d14ba0bdc501852f056606543e2884f0b5a17c41c980f3076a0e040618858832b100c17c40258aca00920c8c4bb0d322332012ca5d144e3aac27b8777023a14bc6eb8a2b1c2a361c52d8e651b3613ec0128347069237b40c88025069229742978a2b14b61ddc1c284e5122e280c2e685c90b760ee41c883af117a0e4c06f88750bba187c17f89c3128506465fc85670232395467d871f0dca065404e82c30322096474083a50711065672a89170232159c27d8a5d144e3aac27b8dd71cca139430685b104b23a041c484830496200405287c5134a173c20541918ace16c46448c80813b294c4e1862106be0652012c19119f6297427b8dd714b613ec6cd8bf90ace15f43bb8a2b0566320464485b10b02149c6c385a10afe161c231847f100e25242c781190da6289c7558cd114ae385473280651bda37e4706879506c239544898e81082e06ac0018389004a294c63683c7078a0f840d286930bd62f8c26081f9044e0da42e0809d040d09662d0857b08fe12aa0c8ca5b056629743bb811d0a5e28ac42281910d4e037c38f86e51002280c1b787c504b1117631b840a84fb245c13e42ff81e20bfa08ec76702390ede46f8598832f1f344ec411d8ed204742db8a5d13820b5c15287cd1406188c06f85f8823b04745138a5e823b26f43c8811c8323267c0c8411d9902002c2e58567191216c42c185271b0e16842bf8a57110a385408e8e8114b637b414a80651b3613ec2c38a5d1bae13dc231858d144e3aac67d847f100e25246fc8e0d0f2a0d841db819712250ede6f68d9b1902002c2e58567191216c42c185271b0e16842bf8a5b09f6161c6eb846314ba13dc2c68cfb08fe201c4a48df91c1a221470a879506c2289c7558a030a5e295c08e8e81052a1ddc52986210716071437a8912824711741db812289432624303446b9b1e157a0c8c1910aa908be15983a2823b122408e81ab14b905a607a80f10941047652d82bb0c760ff419989af135626cc3b48b01143e288c14a8065082e05a411787fd023a1e2c21c8a5d014a23c411a80df08d518ee529800314b917fe46685fe8c1f233428d419594a6183c0ca44e581e613922e5c5cb17f118ae152818a832f051c20f81968c4b289c52f455f8b26157a311c8f708d506860d281a0861303cc078846a85ff0c2445882fe89cb03c41c8426384c6139230dc91d0ed9180648e86008c2b1cac52f44b7816202cc25b460d94a22f8c36983428c1737b427b8df51c1a382449d40c794ba375c27b8de1018d138e52b8cd1086a138a303c9490d861672302c4350e5d17fe66c85fb886a0d2a226ccbb0b7d0dee402844c80e30dec70a405b8352016c03845618ac232ec101446b8eee11aa2fbc3b30176204c40881bb07c917d60dd83808be306ec12c43539b220d4a2f7c0f1087917b63c88a588bd70aec1cc85e9891204522f1c7910cc9178600182c314a5012e529815d07fa012a2ecce73132a39d227ec3fd09f917563e884fb14b5174e4a688ca8ba30efc465455f8b3a366c6d1430f86262b1418741078abe))))) (q (q (q (ReplayFast.packedGroup 6 0x289c75584f719f6245c08c8e8102b2056c1d086bd121a0a0c09b82588127366c04980d10741024e6408c890a4a366c4cd8e5501861aec1598ded070a13ec70a8433121a0a0c0688259026e18e2046c8d105d212c411682f318da18dc08780ed0c6e395452d8ded09f601341cc8d871c2a0b0c7558cfb122e04640ac815b07421af4046809305fa0ec42228d9b04b2399423083dd130202ac149823f031103b60d38193068a03b20c9ca5b056639546f684fb009a361c70a8eab19f6245c08c843305fa0ec41808d9b04b239942b1846107ba11144c080ab05260626126831c82c7030c507812505061dbc4828341087229ac33b826e826f39941cf856308ba1aaa04ac6bb004e045c01f8a5b056637b427d8043009a361c6eb8b01058629745138eab09ee280c02b8cfb17ca123c48b81190d263a04117815102b239546cd80d105d212c404a40d1839e38544cd8c811912149412c8e65073e0344483403f804e045c35d80011446287c5808a5d026604dc05d80c3007d04de4e08b010d76029415b82a51166065c2bc8830807f0a940528a03122e27043e68803034a065c4bd883105de0e4c29e86a307d20c143a9803e821714946448c8080af245c08b8a570dbe283c2018a5d14060a9451187910a8e114439f873902160b2402b880514b60e140a880c3024a1de4385837111fe178c48286eb041d042e52b86df0a8e1e4422880271446100c08b80a502661ecc245800102160a1409b8399056628ac1c041378266245c52d89c10f9a287c09b41518732100c08b848b0f2200041d585510fae1eca09bca5b0e7e1ce4259819e8267245c4dd89d311a1042e52b80bb018604943bc81d8820f05340e2810681a30f041e181f880db118c2c740439456045c2458a5d022e0004501891714a6270c32f810b0eea18843358117143e288c0218a5b070a039c0a884a7072614f40fd897b0d460fa41828189007d010e02e8a52805f06ec1cc8192804f009c2448116804f045c0368a5d125a000c5298135140603444e089390c32178415283c5078e0e8431c802f1456009a017c133005e010a099c4df056e201410a40d194ba01b40018a530bc20b1452d8635022e28ac068406d826604dc52e8a03054a1f344e08679022e245c16b806d144604bc2fc85790ff2132417783930a5a14f4170816310aa23bc47a8895082104de52d838914b904ce08b813314ba0b3409a8a03017627042f982d70c320a9451587b3031604bc15b82ee80db01b409b413394ba04cc52d42cd94ba000c52942b7917a14b4170816310aa137a099c5e107120f1c09940278bc20b141c483c5004d00060368000851318dc2fc427785a60c62136c65d0e4103d6005857080df01bc2ec82fb01e9098e2e88822842b21f452d41fd940620942ee851c83eb1f2c25241ad835a058206fc6950fd2037a0f6c63713020a4a07ec917036203f42ea41a182b206820eec36900b608a20ecc21503da176a0eac01f003a1a7a0d8c0cd019e175206cc0d701b217520c8c015002e1a7a09bc001022f289c52f40df8fbe06d2000c001038a045c529865f13861dd4310866b14ba04dc52987750cbe270c310866b01bd04de48b85010361045e00081c5022d031e6f0860b018d045e528800114ba295c3c885010806245c0e38a031456098c0c88547022e270416b84510b861ecc385847281fb177417640f181fa03c428840f59ce639d403786b7132a1a8a074c7951d5619a2000c0e903aa2944515800119f629740748a5b144e3aac27b8ded1b3613ec08c838517f238546c38be5091e03d409b83c3078e395473281d91d0216c412c8dd6826f03d45288a2b0002295c67d8a5d01d2296c1598a2709ee04dc6cd84fb0b0e0b0c3498917070a2fe41cc8a031b0e2f94247810703f207641e280930b623a0417888bf0b42209418d847f11b6201c0fa8d8f032a12e464041d594a61dd431089c30cbe19ac06f40f594a228ac0008a5714ba03a452d8a2709ee366c1c28bf907123a040e08a5114ae33ec7558a5b1bda0b0c27d81191c2a361c5f2848f020e39940ec85b11bae395412c400194a228ac0748a5b0566288c1cc8a5d0806283c00080f301fa03d427381d504d900065288a2b01d2297452d82b319f61e4436f84f9144e3aac27b8ded058613ec6cd869302320e145fc83991c2a361c5f2848f0afa07f400083c3078e395473281d91d0216c42c081dd091e1604507854709f213dc6f6857d0692375c1fc851505be1cdc4668c810c5a25a425c41dd870604943ba8c6d03ba375c3714001941e151c3c884030dbe245c1cc8a03074207e41c38001078a024c486823505e213ac077882511a2196c4b0873683fb29440748a5d1456098c0e080e914b629741c48e8114a228ac159826319f613e45138eab09ee37b416184fb1b361a4c08c838517f238546c38be5091e15f4032810712b239940ec81250b62375c3ba85811caa31b40fe4263941e151c3c884030dbe288c52d82b3009a245c1cc850108a21ce413180fd01ea139c136c161046a1f5c1f183ab06821de40924263822e280c52d88ff09261f2c20285a8820f0e641d08107088507e61cc83a1022905864e989bb04d9037e529865f01be05820efc29f10dd07764a68c8081bf037c131830683b32f942478c891901041e1e083c3022903a652e89c105ae) (q (ReplayFast.packedGroup 6 0x72c01580370056072c1668029046500de49682df0cde0cf44b54029805226cc6eb8d8517c6123c65d8235017a0b3416a84ed0afe2fe452886d3190212e452a8693047e119c2318a5d09ee072c67d822708d6163c52d80290056107c0a68a590aca11845138e5511ee1f344e08e81006e18c4053817108d203c43af8552806f296c52e8a2b1c2a1d646eb8d8508d6363c34987f909ee32ec1a48347068a0e846f6815b00c219d4047879509c624d46f08df502321bf409b8e59020e054419f81bb02c500a61668a5914b62974528802b0396289c47b87cd138203a41a48347068a06fc229866f0f6218544688423058e29540ad8061006e0dd41e980288397296452e819314a1023e52d8a5d11ee1f3417387910aca151c20682b105be27043f988050e9a04bc309887b01e20e4c0ec823b0aee114c4fd89ff011e07940f1809b094e1ffc32b898b084e05244858a6b08b616440ce8747066903a652d8a5d0f9a27041bf845302e2072c39840a794ba22f415b402b94ba13dc6eb823d1b0a2f8c2478cbb046a02f401584710afe334408c8e6514b2029c7408d9b14aa33ec23f8467100e118c64081971986336410a8a2b1c2a37b472a80e8814f297427b8dd7047a36145f1848f197608d405e802b08e215fc52b843519a204647328a59059a33ec23f846708c6295434980031caa31b40878cc319b20d2c6c7846b0b26163c64084911196138c49a8de112660d542d18a2b1b0a38546f680a6847b289c52c402b99f604647328a5d09ee2964174823d145629446f68dd71b0a32ec16682d517c6123c05e84ed005631b41a88a550d2608fc5fc86d302ce11ac33a82350afe119c231858d1c2a1e541b085a311ce366c40380271caa029a0c9ca5b03261fe4126419394b6270414940a79b3604647328215014e19d40c9423d9bda296452882e914aa0b3452e823d1b0a32ec5f1802b18da043c661869319f63204248844d1bae123c05e820308fe3a045158e15046a100423384630232399472a82e0847b296c16b8547141e0b1420b800500ce173411e89ab08490a4e20a84cd0499064e3ca8de1104e37d473c86fd0526064a015c63300550ba65138a5885c33614235875701d1072e52d8a5d11ee1f344e086530a6a0e4c0e5871b09490b7e52d88f7123e2484112880507e903c606980f1093d0b5652886d317f22f8c661809514a90a4e72c8292859b29645298a5114b60f5430b802b14b90ade29584a48527399408c869c8507076452e409d829a027213acbe317f2083c25f426f94a215943bd882c8417082c111424d94ae0b5c12684c684b332ec635810f1986294c013835904b1054e159804502a509b61a584a084b30d2c36d8cbb0b7e0d2c19680de849b1d3418140a79b36161434b80a6847f32ec28d81f8846b02f4091422f838e0714389422d9b36201a10ac9490c0e07540c888410695083e5f185b314a107ee43c823a83f326e42de858883b30e4c18a41cf9caa04a20ddc1191cf106264138e81031106b617d823a832f065c087411d8a7604720d3ce81099d064e1b18192834b3954345419381fa064a0cfcdd71189065e34c8486832703b419f409584e61a6404a40e98b1a19d43ac80e88313041c73c833f02c7133c07641299cb204a20acc35b0b4905461ad8e6c826f1c742d241298e3a39b2093cdf90b2d04962be8568824715f4293400b8016149a085c5070a4d041e75584e881fb3aac1b240ed9d56111a068c08f067502ce0598412818f289c52c40ab84ae09d2049c485024502362b7826c808712dc528403f839204a2013c4bd021e12ea000ca2b004e045c021808d007e000452d83850a962fe42b38a5d09f60b0c6c38cfb1c2a289c75584f702321a4c74086bb1bda375c72a8d9b01262fe42b3852519123202049c259020e3992000c11714ba00fc4e082d7054a1aec000823d032d023652e803f14ae100c158808d007e29743bb8a570dbe0bd41598150811b296c4e0880505aa131a02bc567021500fe0138a5d144e13dc02182c3007e045c02b8cfb17ca04643498e810d762c0450f8a23145626840008ded011a296c6c384fb0126375c6cd8c81091e1a4c64485251caa38547558259020e399204ac3430a49024e35d80271456010c3498be5022e33ec01f82c314ba2c0450f8a23134200040468a5b03360e64164891702a2058c3c880bf018604944bc8285048a1dd420584a7070e18dc04d8345117e056c19181ad0e6502361648117144e3aac50189171d020b5c3e687f91b36200411a825b0c3215cc201861b074232044a1894f12a610cc4be897912f6255c4868067011a126406181270a7a1e2c2da85c308720b4429b408d891e322429285810dda11fc07a83a11bda385427b8dd7056e03f411784af1b0a2fe420089690b0e12e423181950b1a363c2358da31bf2237c063403f9456010c161802714ba289c27b8a030266045c02b8be5091e245c74086bb1602287c51180011bae00fc52d8399009a0acc1c28095017e058c04680270266297450f8a23022e1aec000803f14b60e1404a81630086015c72a8ded09f6361c6eb82c3144e3aac27b8a0319f62f94247891702321a4c740809300861a4c5f2848f004e320464485251b36266c08b803f14b60acc04a8e55018602fc35d8ded070a13ec1cc8d871bae000470a82c314ba) (ReplayFast.packedGroup 6 0x402053ca2714b100ee01d8a5d00c2296201dca59145603fc52c8a5501e2018c52e8a5111ee245c01483b305660b5c01d8be3091e00dc65d80bd08e208d46688a57086a03c409882eb14b2138452e84f70766366c6eb8cfb1bda289c4de814109420d2c32c8197190100ee52980a704d6197c3bd84d90dee042401d850b0952124c21180e481e329645158e1517c6123c01b8cbb017a11c411a8a57086a33445fc8a510da6025432c89b905d629642708dd71b36297409284a1005213ec08c8cfb144e26f46f684f7024e19d409d86fd1bea2314464882301e103fe07f8a2b14b103fe52e80ff00c2296207fca59137a361c5f1848f006e32ec05e8471046a15fc07f813108ce045c6eb802909f605140b089491b36201a0b0c0371bda0ecc52e84f714ae375c21a8cd119762f8c0a08c6b021e196467d834a828b00a401b81171b0e37b427d8be3091e32ec05e8471046a15fc098846714ba13dc70a8dd7023211ac036867502761bf46fa88c51b361a5a0a0ca57038a385452a8029008a02140808e65029a119209dce150f2a0d8407d413199f611fa07fc11714b2361c4de8dd717c6123c01b8cbb017a11c411a857f14ae10d46688a510da62fe404a86591372119c52e84f7024a11ac036802909f6385408c8ded1b3619d434b8795118a03fa092ccbb17c629443698bf9012a196421a8cfb069503fe6fa836101fd045e5138a5881ff1bf407dc159020e0cfc076823d1caa04a2062c0cd049d00de15b8a59022e00da042c00f018a0e9a01bca510a9e29644de8a59010a0ecc52880370ade092c01482b314ae297409d8a5504aa03fc0ff83ef108a03ec1a283a103a2050410484310c05040e52884c5112503fe52e8103162a03fa042cbe3091e021467d8a5914ba00dc1558d8708022fe452886d3012a168423f84670ade00a427d8a2709ee375c70a8e550232280c09d8a550d26049458a80ff10ce07a46f68c6d02720d443ac819508d619d43ca8137020e0cfc076823d02521bf46fa88c51b361a5a092c03714a204ec52c8a550d26297450181191caa2f8c247808519f60aac6c3840117f21b4c04a85a108fe119c2b7802909f6289c27b8dd71c2a1ddc3d28ded02721d640928c6d06a2065423586750f2a04dc083833f01da08f409486fd1bea23146cd869681ff297450189171446294429787770a1a03fc31f829703ea12742f281fd0bba05d44c786ea824b294426581431111040e48b8a2314a2297429787770a1a03fc31f829707ca17940fe88bb0dd503ae52e88b9067102166688a57086a049201bca59137a29442cf8d8714ba280c01b802909f6295c52c8a2709ee14bc6eb8cfb1c2a1ddc5f1848f14aa095404286e50c3232040e2838b032e37b437a85a10af6399423f8467020225246cd8806810b00dc52c8a5101d629442cf8d8719f62f8c2478c81032e15ec2d0847f08ce29745018917005213ec52b8a59144e13dc6eb8e150262366c5298807046637b404240eb8dee0894528859f1b0e33ec5f1848f1902065c2bd85a108fe119c52e803714ae280c48b802909f6296451384f71bae38543bb86e7041a03ac1198e651bda04041168948810b25247328100806f29644de802909f633ec5f1848f17f2294436980950b4211fc2bd8a590aca334452b8a5d144e13dc2978dd70eee395401b81191406361c2338a551902083c0a280850dca186438f8435038a0e2c14a86f51cca37b409c8d9b044d040672a806d0595021652e8a03054a12045288565144614bc3bb836f044a1e940e587c511f61d0c2d6849d07260e4427281010206127c0b08084858f001c11d41cb94a2159452e852f0eee280c0e58523058d07d652e8a0303e90b7e667865885ab39940c442cb8eb20b2a108c35304210b3648b81fc83e713dc0f942cb8cea1e540c442c794a20dac40441899caa04640c442b7945629620a2c09502890a4e1df8509063602e211fce77047d09de5158a5884eb28ac52c424d80520acc528856d035e07fc1c341898b460622113c807129219d41aa85a3020e0cfc076823d104e1e541ae8e151bea28ac4628cfd11a5069611389490cea1e541b088c9118a37d437e88b50b4e041c0d2833e834f2954640824c834b03b40d281a684bb28ac52c424d8d26240a0cbc48f032e2952103ca550ace081a0d3ce7b034d08fe73d836281fb39e407e423d9cf2069a113cd910b25041e7408106824f118c0934219935a16320fdc58b0b1907ce2c5858e82e713d42cc411587320452074c17301d1054636e815083c712fc52a4093883a024a0d0c1a114a905ce04a817283b3025464084b902e6295428d8699004d072e52e8a03109106fe1de8388837707ec52e400d87660acc0a98845083e018c006829b04ed01ae1b786f700d5010e021836e8327294c269825c82c7366c250415b843e1cda0a8c3310a9904ee52987830275025604a8a548097012c114413b8cc61dfa078cc8114aa2944369827481d311343498258805300a407481c514b229440c98a5c81d329645138a5e805300a452f8a2714b1029e529861707a9023e1bd8a5a805704ec015406194be282448c89f510a20b2a014ca5b14a200a42cf40378f9a280c52888f70a5e270448b82d7093617cc33c8619092e135426681f30c9500a62458028805704b410c402994a2296c52e88f70f9a))) (q (ReplayFast.packedGroup 6 0x40e15987a881f7070c48b84a681ef151c0db87a7115d009e4628027014d039e13084490649038e2ee80e701c6129a072ca57141e0f240aa40d791d2137a06ac32b17c9034e52b8461027d022604480a9015a29a2000c0010049033e52d8d8709f608e42c340c7820a0c9c08f409f803e006c0d989b480ab0b3c0b28054812b02ec07b404f809e294c12080fb0f6901fe04f8533102e11b44c58968808b0b7c1a5400180022962014c005008a00a452a8a59037e2972022ca5514b2297404a800500520aec05183b300060e240d5870f14a60f141e3804511ae143c11183a112ba01fc2e0821c818b07041d0409594b2289c01281191cca001452c8a5d1caa294412e8e1519f62f8c2478cbb017a1b4c5fc8095040611fc6cd800318da0d4407489890082138452981a701fe23240f987590b4613dc6eb80a71bda014c062409182de0242062cdf50f2a1bf401dc82701c9009652c8a510aca295452e8a2b14a21ddc067852901ae033406a8029000a043c1fe8221018e0ad419982af004a0f141e381531406031401d836d121a0d241c340cf94b229443bb810f022e034c06780051366268c52e802907fa0ad42cf8a03014a159415281030512210a08bc00513460b3452e410f800a294c52e8a5900062952063c0c714bd031652880d5018903fe46480fe8213366c25040ff876e228c0b940fd84321b0c0fd40fb955205e2072c0fd0d1608fc07240f394b2000452a40f180da24cc3ac87950b46209c083823d01cb03b406cc221067d029e46482111146231204ec0e1011d024e0cd8bf8810b1a8c0d64083929a023202ec79500a713dc499404397f231ac4a682f917f2232c0ef81e280772974528849d00a60e4c0a84037805608a2013c1d501b2029c131400d894225240468807197601746c3400b8016065c2c14005800a0acc0144005800a189452c4005800a28ac52c400594b226f452e8027076629540318a5914a200ec15880430cbe00dc319800d1b0e366c27b8a271bae00a427d8e1517c6123c65d80bd046a37b40028e651902065c101857f0b0e020c2478cbb017a065c1018cfb08fd020e40389490201003648b802914a212a4402842301ca0d9a002c043138629645288a5d0076197c3bd8a0f004e29540318a270766020c1338029083e00341028093027a0f7c1e88005079a0f6c18f832305020d2416e84930212064c33581990186026c129838102ae08c437c404394b226f46f6803714aa020c67d8be3091e32ec05e8c6d021e080c23f8041004e294c52e84f714b2289c1d98dd71c2a0a7c0428e651b3613846408491011a1284080402794ba020c133803b122e294452c8565141e0ac401389c30ef618cc137839307c60894265817f0bbe010a013c08314ba29646f684f714aa00dc5138d9b17c6123c65d80bd14a21b4c5fc80950406375c01484fb053e04646368351004e33ec07481f90082136c640813901f50216014809d108a0e340a6813d01260e5c022812d0036007c2e0837d010a143c2e2828108b20f2c1eb83db02ae09ec11582e505a62032041ca591456020a046c60f01fd020e08b89c3010600ec0148a5114ba0ecc52a806314b2197c3bd863305620234078842313520c44052832306d21bdc11282650212132c20d849281e337b46eb8a5d09ee00a427d8037122e045c01d80f114be2964319865f14a20ac46cd8cfb17c6123c65d80bd011a31ac08780410b0e080c23f848b1c2a12a46c38807129203cc08b808314aa296432f8a5114ba02345118a1f0ef6018c1d98029083e0a641ef800504ca0c8c2b2803b141e245c314810905b625da079ce65020102360788a5f0916045c01d808314aa29643198a5114ba0ac43bd8a0f00c60ecc014800d024a108c4d480050622029422b832306d21bdc11282650996023424980f302fd049667d8be3091e00dc65d80bd022e29740418a5501e2297c52c8029091600346408197040611fc7328ded122e00ec319865f14a20ac46cd84f709f6375c70a82350952361c2008587100e2524080411797c6123c01b8cbb017a31b4087820314a603c452f8e15010600a452e8dd709ee37b452a869319f6010423f848b001a39946cd84e11902124430780ff09420402006c09d029a003207fc5fb0ab21612078ca2714b1020e07889c30076283c48b8a5114b21e442b2863314ba020c0d78042810703c452c803b0106399452e863314aa00a44e18a0f122e0a64132804281f7123c65d80bd012a080c23f8e1501f6240c46440f181e2155c52c40f184ee2974529803719762f8c52886d317f231b40138351091e02f404a820314aa1a4c0fc823505d6138407884f71bda366c70a802909f6046467d8167131208640d388c91bae03ee25086750f2a0d844628df50dfa122c07d40f1944e2962053c1d503222102041c0830aae2962041ca59014e294401b8be3091e32ec05e8bf90da60254101823519f611fc3f684e11bda294401d863314ba366c014865f138613ec13787910ef6159448b8a2b07da38545138a0f0086035c126834901e1010e13780e7010602844348871008503c652e84f71bae270c48b8a5101ce04040dd894911ee0f3a053c0a70c4a2962053cded14b229445158e15014e122c52e84f71bae2f8c2478037197602f45fc86d3012a080c11a8cfb08fe1fb40b384e102c6) (q (ReplayFast.packedGroup 6 0x3de3d08dd704fa0404342826c8197032c52e818b100a233c0a18393000a00bc3e68547141e2c7c4e28a23009e00a41fc810501ee043c0c78023056616e44a38611055a221c39840cb886600245f286bd163e33ec0798a55000232ec6408207040611fc52e84f71bda07246eb834f0e6209f41cf832f0972032c0848100832b295c0988b1f1b36092c52e84f71bda38540cc83471bae12840808e65073e06520cccded1b36262452e84f701fa385472a8759000a00bc1c1818500e2064c3ca86750942375a06ac0d501bd06562e2866f0e6106160e28a5d09ee37b40b9817f9bae041e732810682fb151c58f89d314ba243409f85d70faa251c042817193f61cc20b7c0a702a503e652e869f09ee08641db80f882bf071404080bf068e14840f281f702c905660e2817f068e05e2049ccfb0dfe02f4238847f1c2a001409c875903a2209c3ca86751292128440381311b0a024c1394151850a15440148432827f2434275413383aa06440c640f58b3a375a005c00118fe002c07a854f17c904c652b8cd10c0903e63ac80f8823f23943ab82a2820f128408040f98f5e0742076ca53048204ac0af40e9848206a447040d9842e235205cc057073a02e203dc057017e01ea023ca53002a011a067c1070395033647485f48023047c3c4400f801e00441a38114819703a452a40c98426066205cc47d027d02ae529869518d61bfc0a8409180022952038c56300af04c4002404f869213fa019c203008216aa014c029068a065452c4029836e001e52e837900e20ddc01981af14b200a406080cf035e0de401480bb0a8e297408283f9141e29643c8863917f213dc6f68cfb037e030c038837706ea02ac6c28057035e0de4014854714ba041431c81bf018602e401983790052030424181af14ba0fe45078547037e030c1bb8375012202bc12d802914b2297400387d914aa000c20b880b100a19cc52984ef01f2180c0958187009d024652a80af04b6296400188050ce6294c4e088310c06057448b823b0292024205cc0b914a9015e5118a55000202e40c280af0ff219cc02b856714ba096c1fc82d714aa000465d80bd024610040578d9b0a8e04146f680070fb23204103820308fe201c23380cb065e03340008cbb1446096c52e84f71bae053473280230202101c064821481971fe40578a5304d213bc21188ce80af20c411d80d9047618b41338567000232ec05e81230802366c12d8dd714ba0534349812b1cca008c02b855d0406206423f88fd081e032a06cca5309a227143b08418819f296c067848307122952067c029017618e467d8a5517f237b46eb8a5d09ee366c06c8567004a32ec05e8a5b09f6033c6c3814d0d2639940808949100e11fc1018487190103665fc8567004a32ec05e8ded1bae297427b8d9b019e04e452d84fb1b0e31ac139820308fe201c4a486750f2a13c406c8153118a1a5c5fc8c6b04e6294c65d83f9141e151c0c9841f052602344a68c8081b31e54278811902b2041c06c80ed039e08f2065c80712920402064cbe503b102e612d8a5900020b5c0c5874d019611ca055c3790052297452c81ad14b20de4014825b035e077c2a3810507f206fc0618a2305ae0614378874d100a04bc418802306f200a416b8a59035e00cc06181bf0182096c0ef81850de204bc3a68805106229541fc8a0f0a8e1e441b9837706ea1f344e08917119e108c0a787610aba02ac229842f085a05c44a0894702f902ae0148a5902fe1c2409980ab0052086c064828b01721f642ee847482670f9c13c812b046d008e40289c1122e04cc0b78a1f004608ea0c2c2d714b2288c2a3810507f21e4412d847314aa032c0c58805025e20c450f8a0f0f9a245c4678133029e1cdc0c28439051a200a0a7c62d12c20b1a065c2451446283c2a3842901a2079c3e689c1122e032c229842f03a626644a0897b0efa294c0a781c10491032e383851714a61dc406541e7922e10820efc00114a9032617180c9048e09c20e8c5a3020e08f40e5c0ed01b106fe1bc81b7068a00a40e48638836f117c52c41b383920e820d7c34909fd06b60d28a5314ba000c52a41a594b2069423c83a5058629520d2c2af14a905566408a55000211ba079cc8114aa000465d830a804b03cc01240ed82aa03b2062c155018900ee0aa803a8333283452f40f182aa03c20caca2714bd064e0aa82d4831305540d2410782aa041a09dc155027506060aa818882030554080417f82aa18520bec15508a905ee0aa844282f305541bf417582aa0b620b9c155066d059e0aa828082cb0554220416382aa10ea0b0c155069905761e381c082af32040414155944e296205cc53d117a02e20a9cded09ee230a025c04b14a5017e02f83a082a3121c6404145945629620a0c48d045104fe1fd8242808f1704120815d008e09040ae849502f9012e120815d14b6012c096817a8097296c26e804a80fb026c09685f30452270426e4035817e01f41d0806114b9006e00a801b003a00d2062c0010482297c244813f0f36120c062413f94be02041a380bf00f6079c0fb83d882631224014412794a602d40934031992a324c482890b0061009e65d8026824f11ec0c0409d81620272092c4530e61047e1a4884d0705045e4ad896511a1043e2a387dd077612b2082c8b7120a0ee2081c3990205002616482b30011) (ReplayFast.packedGroup 6 0x33ec52a8001038a297400280270d2e361408187930d6a22f4071402794aa000464088c5004e04cc2d740539bae071400283851b0a1a5c462869f01a6064a011cdd71b36003452e8853015e02dc0358be500a60344106845f19f603cc52a8001197632040cb820308fe01440e2843509ee37b45158005004619d42508131069601d467d8c81032e29540008cbb026201cc52e407583b22fe42398385048a36140f38807043601d2011ca5d09ee29540008cbb001a33ec0798c81015e02dc0358be5032e00cc6f681390232014c1068051086a214c5158e1504421e5409d836102a6008c098834b00ee33ec640819714aa000465d813114ba2fe41fc810d011a12440368c6a80ef01cc0ec40239b36003452e8053041a0144515845f14aa0014053802317f202ec12a83b300c60e146c28697118a026447e4023801a297442980af016e01ac5f2805301a22954000845f00a2071464080050046124425c8c6b09e6050c4374023801a2974429805301a2083452a800108be01440e28cfb1976008c3a480df09c60fe43c88473141e25a4122862d02b6079a011c00d19f629540008051086a208c65d80af016e29740358be503c6334452e87cd122e003405780b700d62f94029820d10a633ec50f8a2314aa000465d8c8107f211cc082810d0ee2076c63586830046260a03ac8fd129101ce1fc814312d101b6119819280a715d4006405194ba00344298b01143e288c0578a570e9a151402889d30f2215d452b8a0f0552130c3b88961068222b2028ca5d001a295c5078545015e1d3442985750f2211cc0b58291041a1dc405084d714ba00344298a1f144628ac11080050f9a0fc42198029070203341cc851f05a227ec45d814a809f13dc15e401380260534111403d89421a5c2a08575000a2954000824114ba07240a68e6503a2209c3ca805310a6283c10688c501a2175447e8421043605aa018c0f503e500be235806c805731ac37f8a53032e0354243400d84420032011c91714ba25ec0b8400d88be28ac67d8e15025e29540008cbb01e629740028ded09ee0034058892b01ca07146cd802f14a60a9c1618203006611fc011845f145633ec0798a55000232ec01782a7040611fc12d800514a60b0c1d0803304821a4c6368d9b038a24ac52e84f71bda385450f8a23190225ec4c0897912fe25f403f802b010a239401886bf0f22151c3df86270136087c6eb81eb0272020433e84b50866223c5fc87ab027e25345f28955011a069c732818880471cc4229802302b204c40bf403188be28ac67d80f314aa000465d820308fe0e8472a8a5d09ee37b470a8131131203f40c2875900621e5433a84a11bad00c622f8a5d000a06040c9839f038625542e283f100f6223c448402f9b3629743e689c11caa2954000845f038a24ac27b8ded145633ec70a8cbb02aa03cc64081430c2e18cc253805108e211fc17584e1006203cc52a863308e2055422f8a2b19f611fc17584e1125629743e6861700a227042538d9b04b613dc6f68005036200bc30b895702b2180416187610cd500be732802f1bad00c61c985dd06562f940cb8131131203f43ac80310942375a018c6750f2a06040c980fb02f22554027818e805f33ec0798a55000211c423f81191caa385465d8c81000a024c0808c6b0942057c09884b517f2081a011c0010d7e1e443df8627043e09e2006c45f1456001452e818b001a02ec6eb819b1b0a0ecc125880509ee37b467d8e1514aa000465d80f31902245c4e088cf1b3600bc6cd8805119e270448b845f1456001452e818b001a375c0cd8d850f6604bc418824b19f6385452a8001197603cc02783a10366008c732839f029a257c4b184a714a619040c74023804620143d9812f14ba062c418826902862232011ca53054e080c23f8022805f0e0c06b8433005e1e641608a5318da0a9c26688d70d26080c0198be508fe1244403860f042a0404732839f024a05e2011c1550802297427b8ded14aa000465d800508ce201c0808215129219646678133085e0702006ca5d0316092c40284f71bda117c5158cfb1c2a29540008cbb01e632045fc82070406010423f800d14a631b4349894d011a136c6cd80230742375c0a681068047366c46789c1122e29540008cbb08be28ac67d80f319022fe41038041040611fc529869318da253404684db14ba13dc6f68e151bae12840808e65073e045c4af8731045e114c0bc400d88be28ac67d80f314aa000465d8c8117f2081c101847f008220143d9812f14ba062c13484e1119e065452e818b100a20c45fc88cf14aa000465d845f145633ec0798c81040e0104101847f09c2385450f8a23000a1e440a1802f02fa032c5118a1f14ba062c4028831119e1e440a1817d000a00bc2a38a0f163e274c211824b08be2954000800d009e10bc1d0843707f204140a7807700ea01cc01187eb007a07c42ae400d849628ac22f8005070602fc03884330d7a01e4732879114aa000465d845f145633ec0798c8117f2081c020820308fe13846cd806514ba13dc6f68e15143e288c03b807500e606743f5808b01520804318825702ca1cc413e8dd70896113c4bd832f023a0cac080873500622f9425c800c8153399467d80f314aa000465d8c8117f2081c101847f14ba13dc6f68005199e196407b842b015a00f412f80a901cd)))) (q (q (ReplayFast.packedGroup 6 0x1ecc25681a280130ae42e2820a800b117c6f68cfb000a00240068a5b1b0e08e41328a5d0026294c0a185d5004a32ec08c8e5518d61d5c6eb800f109a385400d8273070a2fe2007cdd719f600240068d870472099452e801314a6050c2ea80251976399472a8c6b0eae003c5158e14801f008c3f48221001d008e6f685d501e6046452e823b00460fe4238402388fe119c09c875903a2209c3ca86751292366c403401b81e63994101847f08ce04e43ac81d1104e1e5433a89491b36201a007cded01e6320473286ff090e080c23f8467020225246cd8806801300240068a5a80130884002800917f228ac1c24009804a003c67d8008801f004c63586ff04e6160465d820319f611fa004c01318d61bfc1398581024637b472a87570fda00346c384671bae002409c846b0cea0d541328a5d0026294c0a185d5001a361c08c8e55001e28ac70a400f8f2a04dc067823d0252054c4628d9b0d2d00260098c6b04e61b6c1a580230db60d2c0098c6b04e6006c65d82df14ba1d24009801b04b22f941588a5318d632ec002808704e6099423081c5043600240098a530ef6270c32f826514ba248437786170ffe129c3a587270e5206e40eb81bd115a06bc3d0400984ea003c013861d0da209e406d84530056004c5298275000a0e643bd89c30cbe099452e884f0f4a08ec1c280090f2205a41f5402b844a092c2e2833d0f4a04340ab40278026294c3bd89c30cbe297400280b30a0a19ac28984a306de08942cd859502da03ac0dd402399a20244344401b8002295200bc1e1156207aa009c00d002500561d0807b0445004e0128cbb14b600545fc8567017a001412086db1b0e08e46f68757002632041038cfb040611fc23380171b0e296c11c8025197600545fc8567017a32041038203002633ec23f84670db629746f6875708a62ac472a8dd7023204e46cd84fb100e252433a8355145638543ca8137019e08f441381291cca054c46286970036011200bc017199e28ac32c8d9b1c2a0d2c27d880701fa1a5c1db86750f2a0d8408c8a5b09f6297472a8137019e08f40948153033d006e52a841f000a0b0c48b8013004a090452d804d103204ac01a822308c20a6c2e282bf03da0f7200bc1c500350056002804d04820e6404a401380c22972006ca5d05ae29540008cbb01e6320452e8005001a0944110845f1456385467d801514a631b415386930406010423f81191b361384161801714ae04c44c48e55004e001452a8a5314ae395467d80f3000232ec153820308fe366c0988989038a0b0c02084e1048238540098063096a0e1412a8e65025636140d08ded0d8e008a013cbf9129a138c46480ff00621d640138a5d029a375c0c980a700b9009e1d081851bda171427b8e651bae0402011c69701f1005e00680af0e9a00545298a55000232ec22f8cfb01e60a9c020820308fe13846cd89c10232245c3498c6d145608846408a5d10a615141588be5092202343078989002e003422f8cfb002a0a9c52a80011976294c3498c6d190229741588be50922023427b80af0e9a00140798041040611fc2708d9b0232245c5158e150442094425a83851bae36140178e550eb200f200bc57508521e440688bf9141e151452e885309ee001452a82c319f6385412880171caa295434980011976320452e8005029a14c46eb8e6508a60854078867f104a029c4b481da802f0e8433e888f0f26025c43f867e802b00342a1800d08be33ec0aa80f314aa000405780230e9a11c423f87ed00a2071452e84f71bda28ac70a8221197632040028d9b09c2005405d80c117f2081c0988989004e375c3038101002e3992013c00d19f602bc011874d14aa000465d8c81000a005405d8bf9040e04c46cd8ded14ba13dc0aa80f308e211fc3f684e1131203f408c8853020a01445158a2304422fe46408c6b129a03cc52a800108e211fc65d820702622624668843514ba13dc6f68e15000a375c30386750276054c053882309c60be40218c93192a1b043f48be50db20a34141401780e205340bd4015801a117c67d815501e6295400080af00461d34238847f0fda13846cd8119122e334408d87610ed61d9c02881c514ba214c27b8ded138a28ac70a8b01143e288c1108251197632040028dd70272005c00a80870436079c1208027032e02ac5f2803911ee0f92013c1311312181c33a879502760d840a9806b004e09541d980630131005e6eb8d9b001a33ec0798a55000202bc011874d08e211fc08d876114ba214c27b8ded1976320400b8675094204c40cb8be511ee0cac0f781430aed005e52e84f7001a117c67d815501e6295400080af00461d34238847f0fda13846f68221145600146eb81391b3604643b5876700a2385465d8c810f2a04ec1b0815300e6005c00c82a10322044c462804919022974103802b00da2fe2024c131014e014c34b84e317f236144a684b9020601241908c6b17ca175c2f3805a80e7295400682510442117c5158a23143e2c044e28a5d10a6014401187610236245c70a879509ee33ec0aa80f3000202bc3a6847108fe1fb42708ded000a375c09c836100d6046409d81531b361dac3b381c5197632040398131032e2f9447b832b03de038a039cdd719a22714029802680d7001452e84530a0619fc36e8193070600e40a38345085e0b0c304402797f2) (q (ReplayFast.packedGroup 5 0xe140128cbb19f60064098854717f20acc52e8a0f07f229546408193002a107c5298c6b0526020a00cca591456015c005838517f2081c640401794b200045158119027500561a2834700ae053428c4013809e1e52005c00114b6003452c40098216002c65d400780e200a40b34003829a0022000ca55000229640d58a5c8003004c1e283c7125a297400b8a55002a0714003848914b2015c0008145022a296c00187cd14a60b0c12080c50446114c01a8081008e050200bc015038a004c1e38057078a18e452e83a5085e295400a800714b2015c0008055031a0072009ca5d002a001c2448a5900ae0b1448b8017038a295420b801300060fcc52d8a5307fe1f340e082c3074203141a787630ff6011c4c08819006d005e0008a54802b29542448a5900ae29740a28015038e18bc0e681c90006294c25a82c3001e06cc44740159b36295452e8a590006294c20b848903560b1400f83f3000239540a28e1500ae13dc6eb8ded19f6055400c8d85080203cc153856108fe119c09c87591976333c32c82c314b6295c0038807042a19d43ca801500ae000452c800314a609040a28ded1caa06ac6eb8e15000e33ec0a6803f025639940748119122e168c420822900760d2c034869708a619fc08f4015874200540648163086605842a3888f0762112c033829d050e0a3c1ab8325122e25543b1401594aa297452c800314a6105c24481ab058a007c1f983f70032296c00089c100ae04d412080b90586051452b8007002e0e8431c8223002a058c2198161069e035c1c785ed04a202042a4888f0762112c04e84a3084229a43fd8059011208ac016401f94aa015c52e8a590006294c161814509120b1400c8a5b14ae0f1c1e283a50906005c31c80150866094418b80a501ae17b42a4890d013a039200ec00314a5006652e8a5500270aec2448a5900ae000c0098a5301da18e451582c30745005e02b805f0041001e52a8057000229740a2801d0032122452c82c5000606ac52980b9048204d41618007038a057406283a108a6112c219807d07620eb409380b5042e03640c180dd002d001e02b8a5d14b2000c52982c3003a012c0d58417058a05142448a57000e297452c8a570f22151c486801f13b615e42ba8022803f015c52e8a590006007452981350096270448680a314ae1e442a38417058a007400f800f09d61bc437787d90fae27543d9853901ca0ca414280ef01c210f2003c43302ee0d1400383a5074206cc0d280cd04b6180c0958149030e1ed4507827f011d008e27587d701c9004e1e284170026000c52c40138242294a007ca570a8e1e442758303141e11443eb87d502d6) (ReplayFast.packedGroup 4 0x29640008a23143e28ac02b800b070a1e4415985470022030c0148221086624342eb806f14ba13dc1d8839902a201946f68ccf1caa375c5fc8567004a32ec05e8e15000a33ec00c8a590002288c50f8a2b00ae002c1c287910566151c00880c300520884219890d0bae01bc52e84f71bda39546eb802519762fe427d8e1519f6006c02b800b072e29640008a2b070a1e4415985470022030c0148221086624342eb83b107320544032800500e205d420f814d0006001c31c8015053604f4096830f063a0f2c04f401b801a32046c382070472006a00ccc6b04e6080c32c847f003201c420f81790192113c03387d9061e366c019831b018e04e40da834b0eb212840278795190204dc4a680cf119608f4411816f025100660128cbb14b20004515805700160e145fc8567017a33ec63582730082288c50f87910566151c00880c300520884219890d0bae01bc52e84f71bda39546eb84fb1c2a00346c3801a8007015c05f80c10006002a00ac04d02220772008c2210021004e00988268023015c0058a591456375c1cc8a5d0706004400a8001001a296200acd871b36297427b8ded001613ec02b82390b0e04e467d802519762964515838517f2159c05e8019040611fc4038949009e38543ca8361002e054c462869714b2000451580570016))) (q (ReplayFast.packedGroup 2 0xa400281c500e208840b9400580ae002c0008a59001a361c11c8cfb004a32ec515838517f2159c05e8c81040e080c23f84670232399472a8dd709f6385452e8ded09ee04e46cd8759100e07444a480128007015c008802900160acc001848b111d000e00181c714b228ac02b800b070a003c52e400394aa) (q (ReplayFast.packedGroup 1 0x28ac02b838517f2159c65d80bd000611c423f800905d63204103813109b604e411084fb1c2a00346c3846b009e005c0a988c51b361a5a001c0110006) (ReplayFast.packedGroup 0 0x52c845f0002297452c800b09ee375c6f68cfb004a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80008a000804000000040008000000000000010085080000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80008a000804000000040008000000000000010085080000420000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80008a000804000000040008000000000000010085080000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 79, 84, 86, 91, 100, 159, 174, 206, 215, 229, 231, 235, 251] 0x80008a000804000000040008000000000000010085080000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j14.mp hpred)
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
