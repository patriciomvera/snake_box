import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x152874)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xda19426845))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x19224444809) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x19e334658c3)) (.fork (leaf 0x1d61ec3582b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fe3bc678af)) (.fork (leaf 0x17a2844e81d) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ca1a432845) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1aa2d44a893) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1a233c66851)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023fc60881)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x2bf)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1021842f85d) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1c23746d89d)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1de344678c7)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12781e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14227c4e899) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x18e31461883)) (.fork (leaf 0xf21a433865) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1762744d893) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ba35469855)) (.fork (leaf 0x1021e42c839) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13a2340e80d)) (.fork (leaf 0x1de2c45788f) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 57 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(start h 7 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x185703604)) (leaf 0x17a2e45a835)) (.fork (leaf 0xba1542681d) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f23646b859)) (.fork (leaf 0x15a2744888d) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1d636c658c3)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1e638c698b3)) (.fork (leaf 0x17e2844f88f) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xde1a433847) (leaf 0x11d88a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ea3b472865)) (.fork (leaf 0x13225c4a889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1d432855) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x79072)) (.fork (leaf 0x1d22c454889) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1822e45b839)) (.fork (leaf 0xe61ac33863) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x14224446889) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1de33c6384f)) (.fork (leaf 0x1e61ec3b873) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16629c51883) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ca354668c5)) (.fork (leaf 0xf21a432829) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1422744d81d) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x7a0d416825)) (.fork (leaf 0x1622bc56891) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 60 7 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x154878)) (leaf 0x1762dc598a3)) (.fork (leaf 0xba16c2a81d) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1b235c6a899)) (.fork (leaf 0x19626c45883) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b63346588b)) (.fork (leaf 0xfa1b43584d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023c4768d1)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17a2d45689d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1e63ac71863)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e234466891)) (.fork (leaf 0xfa1d439835) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x106151) (leaf 0x87)) (.fork (leaf 0x1111a7) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xe619c32863) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1c23746689d)) (.fork (leaf 0x10d18f) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1a233c4784f)) (.fork (leaf 0xf61dc3a873) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1422744c821) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xf21a433829) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x17627c4d88b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ea3646a855)) (.fork (leaf 0x102a03) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 2 (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x18c7112ae)) (leaf 0x1ea2d452835)) (.fork (leaf 0xbe16c2781f) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x15e2444788b) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xde1ac3384f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17e27c4781f) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x17e2dc5789f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1e23a472869)) (.fork (leaf 0x1b22844c889) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b635c69853)) (.fork (leaf 0xfe1dc39867) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x12620c09803)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1ca19431845) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1be35c6785f)) (.fork (leaf 0x13625449883) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e61ec39833) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x10ea1b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1a232463889)) (.fork (leaf 0x1d61b43582b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x17a2744d81d) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x18622c41803) (leaf 0x131832))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c456891) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 62 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x153876)) (leaf 0x1762d4598a3)) (.fork (leaf 0xc21742d84d) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x11e23445883) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x19e3346584b)) (.fork (leaf 0xe21b43582d) (leaf 0x124818))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1161ef)) (.fork (leaf 0x17a2744a81d) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ca1b432825) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1e6394718c3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e2344668c9)) (.fork (leaf 0xf21d439855) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x20238460881)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1021842c821) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ba36c6689d)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1be3446788f)) (.fork (leaf 0x1021c436869) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x14227c4e821) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1c631c61883)) (.fork (leaf 0xe21a433849) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xba1540e815)) (.fork (leaf 0x1de2bc5382f) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 58 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x188f0a2ac)) (leaf 0x17a2d452895)) (.fork (leaf 0x10c15d) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f23646a899)) (.fork (leaf 0x15a2744680d) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1da344668c5)) (.fork (leaf 0xe21bc3582f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x13e26c4b81f) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17e2ec5789f)) (.fork (leaf 0xd219c23827) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ea39452865)) (.fork (leaf 0x1422644a889) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e635469893)) (.fork (leaf 0x1ea1d432855) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xba15429815) (leaf 0x640a813024043084)) (.fork (leaf 0x17a2b44682d) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1722dc4c839)) (.fork (leaf 0xe619c31823) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1a228448889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be33c4784f)) (.fork (leaf 0xf61cc31833) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x112a23)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x122814))) (.fork (.fork (leaf 0x102145) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x20220438841) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xde19c17827)) (.fork (leaf 0x1622bc48831) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 61 7 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x15587a)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xfa1742d81d) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1c23646b859)) (.fork (leaf 0x19a2444688b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1d633c658c3)) (.fork (leaf 0xe21b43282d) (leaf 0x12589a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17a2b44e83d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ca38c62865)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x10e1d1)) (.fork (leaf 0xea1cc2a835) (leaf 0x12c828))) (.fork (.fork (leaf 0xb615429813) (leaf 0x5d03a)) (.fork (leaf 0x1d22a453889) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xd619431843) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1fa3746a89d)) (.fork (leaf 0x12223c46889) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1de33c6584f)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1288a0))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1ea3545a875)) (.fork (leaf 0x1c22844e821) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ca354628c3)) (.fork (leaf 0xe21a432849) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea35462855)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xbe16c0f81b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(pinD h 60 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x2b7)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xfe17c2781f) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1b634c4d85b)) (.fork (leaf 0x15e27c4788b) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xc4581300))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1d239454869)) (.fork (leaf 0x13e2744d88b) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1e636c698c3)) (.fork (leaf 0x1ee1dc33837) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc5388f) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xda1a432825) (leaf 0x11a804))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x116a2b)) (.fork (leaf 0x13a2644a893) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1a233c668c9)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b232462889)) (.fork (leaf 0x1d61bc3582b) (leaf 0x123816))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x17a2844e88d) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be35c698c7)) (.fork (leaf 0x10ea1b) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xee1cc1b833)) (.fork (leaf 0x1e22c456831) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(start h 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(conC h 6 (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17a6ed2a4)) (leaf 0x16e2d459893)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x820c417829) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x19226444809) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1d633c668cb)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x13a2544681d) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xda19422825) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1d6394718c3)) (.fork (leaf 0x1aa2744c895) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1a233c48851)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023e470881)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x17e2dc4b837)) (.fork (leaf 0x1021842e851) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19e27c4780f) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1a233c6384f)) (.fork (leaf 0x108a0f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1822844f89d) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1c631461883)) (.fork (leaf 0xd219c32829) (leaf 0xc758723e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1d638c6586b)) (.fork (leaf 0x1762744d88b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ba3646a895)) (.fork (leaf 0xfa1ec3986b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 57 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1568fc)) (leaf 0x1722d44a835)) (.fork (leaf 0xfa1742681d) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x104131) (leaf 0x1c23646a899)) (.fork (leaf 0x19a2b44888d) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ba3346584d)) (.fork (leaf 0xe21bc35867) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1e638c59873)) (.fork (leaf 0x1be2844f81f) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xee1a433847) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea394628a5)) (.fork (leaf 0x1722644b889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1d42a835) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x610a212422843084)) (.fork (leaf 0x1da2f4588ad) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1722dc54839)) (.fork (leaf 0xd619c31823) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1a224446889) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1de37c6788f)) (.fork (leaf 0x1e61dc39853) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1c62cc51883) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ae324638c3)) (.fork (leaf 0x1d21a432849) (leaf 0xced96242))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1da3ac668ad)) (.fork (leaf 0x17a2744d895) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x2022043c841) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x15a29416825)) (.fork (leaf 0x1622bc56831) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1816fb2a8)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xba16c2681d) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1c23646b8c9)) (.fork (leaf 0x13a2444688b) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1d63346584b)) (.fork (leaf 0xda1ac2682d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x390360680ca18822024) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1da39471865)) (.fork (leaf 0x16e27c4b893) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1a233448851)) (.fork (leaf 0xea1cc32835) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb615429843) (leaf 0x5602c)) (.fork (leaf 0x1622a453889) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xce19431823) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ba3546689d)) (.fork (leaf 0x11218f) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x19e32c6384f)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14227448821) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1aa334628c3)) (.fork (leaf 0x1d21a433849) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ba3544a855)) (.fork (leaf 0x1021f43685d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xba16c0e81b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 59 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x2b3)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be36c4d85b)) (.fork (leaf 0x19e27c4888f) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1de1bc35867) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x17e2dc5783f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23a472869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1e635c69893)) (.fork (leaf 0x1ee1dc39867) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x18620c21803)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xea1b434865) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1a625449883) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61cc31833) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1d232463889)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd259d338))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e23bc758af)) (.fork (leaf 0x1422744a88d) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1b235c63897)) (.fork (leaf 0x18624c41803) (leaf 0x105603262))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x720dc1a833)) (.fork (leaf 0x1e22c456891) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(start h 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17def42a6)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xba16c2a84d) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13623c45883) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1d6334658c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023c4778d1)) (.fork (leaf 0x17a2744681d) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1ca19422825) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1ae2644b893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1c234466891)) (.fork (leaf 0xfa1d439865) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x85)) (.fork (leaf 0x16e2bc53827) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3746d89d)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1de3446788f)) (.fork (leaf 0x1021c428831) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1c22844f899) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1c632c61883)) (.fork (leaf 0x1d21c434867) (leaf 0x120810))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x17627c4d893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1b235462855)) (.fork (leaf 0xfe1ec3585b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xea1541a815)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 58 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1578fe)) (leaf 0x1ea2f45a835)) (.fork (leaf 0xc217c2d81f) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1be3746d85b)) (.fork (leaf 0x19a2b44680d) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ba3446684d)) (.fork (leaf 0xe21bc3382f) (leaf 0x12681c))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1be27c4d81f) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x17e2ec5783f)) (.fork (leaf 0xee1bc33827) (leaf 0x11e80c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b22644a889) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21dc39867) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17a2ec5989b)) (.fork (leaf 0xe61ac31843) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x340580a012223846010) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf61cc29833) (leaf 0x129822))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ae33c63847)) (.fork (leaf 0x1d61ec3686b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x107145) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x13a26c4681d) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1b235c69897)) (.fork (leaf 0x12622c41803) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x620bc1682b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x184f022aa)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xc21742a84d) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1b235c64859)) (.fork (leaf 0x19a2744688b) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b633c6588b)) (.fork (leaf 0xda1942682d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1822fc5d8af)) (.fork (leaf 0xd219c31847) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3a472865)) (.fork (leaf 0x1ae27c4b817) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21d432835) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe615429843) (leaf 0x6a054)) (.fork (leaf 0x1722a452889) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1822e45b8a9)) (.fork (leaf 0xe619431843) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ba3344e85d)) (.fork (leaf 0x16224447889) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1be33c6384f)) (.fork (leaf 0x1e61d439853) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16629451883) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d21c434865) (leaf 0x121892))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1422744d88d) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021fc3b83f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x1422741081d)) (.fork (leaf 0x1622bc568a9) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 60 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2bb)) (leaf 0x16e2cc53897)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x13e23c4580f) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xde19c2782f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x2023045e8a1)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1de3b47586b)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x3a43c86d0d41a630849052)) (.fork (leaf 0x1021e43b859) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x19222424809)) (.fork (leaf 0x17e2c45788f) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1822f45d8b5)) (.fork (leaf 0xea1a432825) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2023846f8d1)) (.fork (leaf 0x16a2744a893) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e2344678cd)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1d234464889)) (.fork (leaf 0x1d61ac3184b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x107147) (leaf 0x1de3ac678af)) (.fork (leaf 0x1422744681d) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x13224444809) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x20230440841)) (.fork (leaf 0x10e1b1) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(start h 5 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(low h 105 [106, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1528f4)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x15226444809) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d61ac2582b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1de33c5786f)) (.fork (leaf 0x17a2744a88d) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ca1a432825) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e63ac728e3)) (.fork (leaf 0x16a2744c895) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1a233c64851)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023f470881)) (.fork (leaf 0x10f1a5) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x63e)) (leaf 0x17e2dc53837)) (.fork (leaf 0x1021842f859) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x15e27c4780f) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1a233c6388f)) (.fork (leaf 0x1de1bc2782f) (leaf 0x12789e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14227c4e891) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1a631461883)) (.fork (leaf 0xd219c32849) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1b62744d893) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1aa34c62855)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1de2c45782f) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 57 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(finish h)⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x15687c)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xfa1742a81d) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x2602c0380400620b816028) (leaf 0x1b235c4c859)) (.fork (leaf 0x19a2744888d) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1d636c6588b)) (.fork (leaf 0x10316d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1e638c69873)) (.fork (leaf 0x14227c4781f) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xde1a433827) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x1da39452865)) (.fork (leaf 0x1422644b889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ae35469853)) (.fork (leaf 0xfa1d432835) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2102202402803004)) (.fork (leaf 0x1d22e454889) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xd619c31843) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16224446889) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x19e31c4784f)) (.fork (leaf 0xee1cc29833) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1c629c51883) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1aa33462845)) (.fork (leaf 0x1d21e434865) (leaf 0xce595242))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x13a26c4a88d) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x2022043f841) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xda19416825)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 32, 56, 88] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(bitC h 53 0 1 (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1548f8)) (leaf 0x1762dc59893)) (.fork (leaf 0xfa1742d84d) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1b235c6a859)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d63346588b)) (.fork (leaf 0xfa1b43582d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023c4688b1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1d638c61863)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e234466851)) (.fork (leaf 0xea1cc32855) (leaf 0xf15db256))) (.fork (.fork (leaf 0x107151) (leaf 0x4f01e)) (.fork (leaf 0x15229c52889) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1822e45b8b5)) (.fork (leaf 0xce19431843) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x11018f) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x19e32c6388f)) (.fork (leaf 0xee1d439853) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1c22844e891) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x19a324628c3)) (.fork (leaf 0x1d21e434867) (leaf 0xca58d240))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1b627c4d88b) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ea3746a855)) (.fork (leaf 0x104a07) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x4207c0e81b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 113 [117, 97, 49] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(filled h 14 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x18ff1862e)) (leaf 0x1ea2d44a835)) (.fork (leaf 0x1be17c2d84f) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1be36c6585b)) (.fork (leaf 0x15e27c4888f) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xde1ac3382f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1b22e44c889) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e635c698c3)) (.fork (leaf 0xee1cc33837) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x14620c11803)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1ca19431825) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16625449883) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe618c29833) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x110a1f)) (.fork (leaf 0x15a29451825) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1b232463889)) (.fork (leaf 0x1d61bc35863) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ba2744d81d) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x14624c41803) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822c456831) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(prev h 63 7 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1538f6)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xc21742d81d) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1c23646b8d5)) (.fork (leaf 0x13623445883) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1b6334658c3)) (.fork (leaf 0xfa1b435865) (leaf 0x124898))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023c4778ed)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1ca1d432825) (leaf 0xb8569236))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1e6394718a3)) (.fork (leaf 0x1aa2744a815) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1a233464851)) (.fork (leaf 0xf21d439835) (leaf 0x12b826))) (.fork (.fork (leaf 0xc214426811) (leaf 0x5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x10218428821) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ba36c6685d)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1be3446784f)) (.fork (leaf 0x1021c434851) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1822844f899) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a632c61883)) (.fork (leaf 0xe21a433829) (leaf 0xc8589310))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1762744d81b) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1b235462895)) (.fork (leaf 0xfe1ec3985b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 58 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x15787e)) (leaf 0x17a2d44a835)) (.fork (leaf 0xc217c2d84f) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1b23544c859)) (.fork (leaf 0x19a2744680d) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1a23346288d)) (.fork (leaf 0xe21bc3384f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x13e26c4781f) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xce18c23827) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ca31452865)) (.fork (leaf 0x1722644a889) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ea1d432835) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1f22e45b839)) (.fork (leaf 0x1c61cc33863) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1be36c6789f)) (.fork (leaf 0x1a22c448889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e61ec39863) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x2023e47a8d9)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ae31c61847)) (.fork (leaf 0x1d61b435863) (leaf 0x122894))) (.fork (.fork (leaf 0x103145) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ba2744d88d) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1b235c698c7)) (.fork (leaf 0x20220430841) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xee19c1b827)) (.fork (leaf 0x1822c4568a9) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1558fa)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1ba1742d81d) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f23646b8c9)) (.fork (leaf 0x15a2744688b) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1d636c678cb)) (.fork (leaf 0xfa1b43282d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea3cc71873)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21d432855) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x6704e)) (.fork (leaf 0x1622a452889) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1722dc5a839)) (.fork (leaf 0xd619431823) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1fa3746689d)) (.fork (leaf 0x14224447889) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x19e32c4784f)) (.fork (leaf 0xea1cc29833) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x14e29451883) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1aa334648c5)) (.fork (leaf 0xe21a432829) (leaf 0x121812))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1422744d895) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3544a855)) (.fork (leaf 0x1021fc3b85f) (leaf 0x130830))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(pinD h 60 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x2b9)) (leaf 0x1722dc53897)) (.fork (leaf 0x1be17c2781f) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19e27c4788b) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2023045f8b1)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1de3b4758e3)) (.fork (leaf 0x17627c4e89b) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1e636c69893)) (.fork (leaf 0x106a0b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x15222414809)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ca1b434865) (leaf 0xb4561234))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x2023846f8d9)) (.fork (leaf 0x1aa2644a893) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c2344678cd)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12a824))) (.fork (.fork (leaf 0xc214427849) (leaf 0x2023fc778df)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b234464889)) (.fork (leaf 0x1d61ec35863) (leaf 0x123896))) (.fork (.fork (leaf 0x101147) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ae34c63897)) (.fork (leaf 0x110a1f) (leaf 0x106605262))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1722dc1c837)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(start h 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(conC h 7 (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17aeee2a4)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xc21742d855) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1922a444809) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x19e3346588b)) (.fork (leaf 0xe21b435865) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xa212422809) (leaf 0x10d1ef)) (.fork (leaf 0x1ba2f44e895) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1ca1b432845) (leaf 0x11b806))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1d6394718a3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21d439865) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x2023c470881)) (.fork (leaf 0x16e2a4538a3) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1021842e821) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19e2bc4780f) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1de37c688cf)) (.fork (leaf 0x1021c43786d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1c22844f89d) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x19631c61883)) (.fork (leaf 0x1d21a433865) (leaf 0xc758730c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b62744d88b) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ba3646a855)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x7a0d40e815)) (.fork (leaf 0x15e29c4782f) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 57 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1887092ac)) (leaf 0x1ea2e45a835)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1b235464859)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ba344668c5)) (.fork (leaf 0xe21bc3584f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13e26c4b88f) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17e2ec5b83f)) (.fork (leaf 0xee1a433827) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea39462865)) (.fork (leaf 0x1b22644b889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e6354698c3)) (.fork (leaf 0xea1942a835) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xb215429845) (leaf 0x2402803004003004)) (.fork (leaf 0x1622b44682d) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1f22e45b899)) (.fork (leaf 0xe619c31843) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16228448889) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1de37c6784f)) (.fork (leaf 0x1e61dc39833) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1ee35c5b877)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d21a432829) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ba2744d895) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x20220438861) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xea1941a825)) (.fork (leaf 0x1622bc54831) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 61 6 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x181efc2a8)) (leaf 0x1762dc59833)) (.fork (leaf 0x1ba1742d84d) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c23646b899)) (.fork (leaf 0x15a2444688b) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1b633c658c3)) (.fork (leaf 0xe21b43284d) (leaf 0x12581a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee3d479873)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1fa2f45689d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea39471865)) (.fork (leaf 0x1ae27c4b893) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0x1ea1d439865) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x5702e)) (.fork (leaf 0x1722a453889) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1722dc5a899)) (.fork (leaf 0xe61ac32863) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ba3546685d)) (.fork (leaf 0x11518f) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1de33c6588f)) (.fork (leaf 0xf61d439833) (leaf 0x128820))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822844e821) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d21a433829) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea35462895)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 59 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x2b5)) (leaf 0x17e2e45b8b3)) (.fork (leaf 0x1be17c2d81f) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1b634c6585b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xde1ac2782f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1d239464869)) (.fork (leaf 0x13e2744d893) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1e635c69853)) (.fork (leaf 0xfe1dc33837) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12222408809)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xda1a432845) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1be33c4f85f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1e61cc29833) (leaf 0xeadce252))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1a232462889)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1e23bc678af)) (.fork (leaf 0x17a2844e895) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee3646b897)) (.fork (leaf 0x18628c41803) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xea1cc1a833)) (.fork (leaf 0x1622b448831) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(start h 2 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17e6f52a6)) (leaf 0x1e62d459893)) (.fork (leaf 0xfa1742d855) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19623c45883) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d636c668cb)) (.fork (leaf 0xda1ac3282d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb956b236))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1e63ac718a3)) (.fork (leaf 0x16e27c4c897) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c234466851)) (.fork (leaf 0xfa1d439855) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x2a0340380600a213826048) (leaf 0x7)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xd619c32863) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1c23746a8cd)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1de3446784f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1c22844e899) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c634c61883)) (.fork (leaf 0xf21a433849) (leaf 0x120890))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1b627c4d893) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ea3646a895)) (.fork (leaf 0xf61cc3585b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1de2bc4782f) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 58 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 56, 104] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x18bf102ae)) (leaf 0x16a2944a835)) (.fork (leaf 0xfe17c2d84f) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x1ba36c6985b)) (.fork (leaf 0x13e2444788b) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1da3344684d)) (.fork (leaf 0xfe1bc35867) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17e27c4b81f) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xee19c23827) (leaf 0x11e88c))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1722844c889) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b635c69893)) (.fork (leaf 0xf21dc33837) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x11620c05803)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xe61ac31823) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1be35c6789f)) (.fork (leaf 0x12e25449883) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61ec39853) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x19231c62889)) (.fork (leaf 0x1d61b43584b) (leaf 0xd159b244))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1da394668ad)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1be3646b8c7)) (.fork (leaf 0x14622c41803) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622b454831) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 62 6 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1857032aa)) (leaf 0x1e62ec59893)) (.fork (leaf 0xc21742a81d) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2b44688b) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1d633c6588b)) (.fork (leaf 0xfa1b42682d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x14227c4d897) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1822fc5d89f)) (.fork (leaf 0xee1bc34867) (leaf 0x11d80a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21d42a835) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe615429813) (leaf 0x6b056)) (.fork (leaf 0x1722c454889) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1822e45b899)) (.fork (leaf 0xe619431823) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1a224447889) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1de33c6388f)) (.fork (leaf 0xf61dc39833) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1c629451883) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ca354648c5)) (.fork (leaf 0xf21a432849) (leaf 0xcd593242))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ba2844e89b) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021fc2f83f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x14227c1081f)) (.fork (leaf 0x1822c4578ad) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 60 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x2bd)) (leaf 0x17e2dc53897)) (.fork (leaf 0x10815f) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1c23746d8cd)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1a233c6588f)) (.fork (leaf 0x1de1bc3384f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe21a433865) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1da3ac7186b)) (.fork (leaf 0x13e2744d81b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x10f1d3)) (.fork (leaf 0x1021e434859) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1de2fc588af) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1822f45d8ad)) (.fork (leaf 0xd219422825) (leaf 0xb5563234))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x2023846e8d9)) (.fork (leaf 0x1aa2744a893) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1a233c66891)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ca2b452825) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d61ec3584b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x15224444809) (leaf 0x107607262))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xba15426845)) (.fork (leaf 0x1101b1) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(start h 6 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d645a28580876f26744d08258876b2d8c5cf43b392e22e6a1d8c9df0476278a1cfc399072a095a1cec39f073a095a1d7c37106ee097a1d6d03320850bb61768e8c87530bb474543a785da3a221cdc2ed1d0d0e4e1768e84854f0a9c6d24391854e368a1c7c2a71b410e361538d9e87170a9c6ce42bf857e365a1b0c2bf1b290d7615f8d9286b70afc6c84359857e363a161c2c31af10d4e1618d7686a30b0c6ba434f858635ca1a5c2c31ae10d0e0058d6886730b346894337859a344219ac2cd1a1d0c661668d0c8623055467842c7858e3382187c2c719bd0b261648cd285af0b2466842bd99860b5c15e8cb4861b0b5c658430b97221e3a184cb8d0f010c1e5c8864e860b2e4432643039722192a17ccb8f05f1015e5c5805686032e5c3ec8c330fad0bfe3ee87770f650bf60958b9285db3a040008e8285cb214c42a885710b20984168c98d13222eb20f6c1ed172d0b2e5468a8f04b10b166748ceb0d150b0e6b682671add0afe6c58d8d031b1e340c68b96857735ec5f28d7c854f36641358d9a85471b2c5cc411d9ab2355c5ee8d2c822735040898d428017002c6a98d411a860a0c00582c1059a354c08e8d031a26349400582cd02aa354c08e8d551a7234ec6968d211a220b9468042839a2e2f6c68c411d9a86350467c8bd119f5002e176811d059a34541608d07059633dc1638ce7054e0a8c15d82bf05860a0c0059041207e31da005c00b19090a0e1418c9285870b0c64e42bf857e32aa15dc2bb19750a8e1518cca854f0b1466c411d859a0b040aa82c7059234a46958d171a32344c6818d0519f233ec6798ce119a6047415e82a7196632d46578ca302ae328208eccc3197a32fc08e82d085db0b3416081551a7a34fc69682dd1a4a344c68282e599e233a45e58cea85bb34b468b8bd71a310b5e16b8c9f04c6328216bc2a719450b463938b92859b34241348d0a858305541658cf482ab0b3416882c1057a0a9c6628cc7197e32cc65a8caf1946055465042d185923352166c2c719c50b2e16582c9058a335a165c2c719c90b266668003199d0b1e66d826519b90b1615182c119910a8e15d82a319710aee15f82bb19510afe16182bf19350b0e16182c5207e40f463a42c58016320a161c28319210b0615182bd196d0a8e15d82a3194d0aee15f82bb19310afe15f82c1207a40ec63942c18016320215fc283191d0af615182a719490a8e15d82a3192d0aee15d82bd207640e463842bd801631fa15dc28319190a9e1518c95054e0aec81b903518d90aee0058c7a854f0a0c64442a385460a9c81c903718dd0a9e0058c7c8547322c141cb8f190d002e5c58c7880130024613800a84ef0024612800a84eb0024611800a84df0024610800a84db002460b800a800f00245fe800a800b00145de800684d700145dd800684d300145dc8006800700145db8006800300045da800284cf00045d9800284cb00045d8800284c700045d7800284c32e445c68ba884bf2e3c5c58ba684b32e345c88ba484af2e2c5c78ba284932df4005424796f2002a122cb130015090e587800a847f23f4003423d91f6001a11dc8f9000d08e647b8006846f23d4003423591e6001a117c8f1000d089647780068447233c0014221919a000a10ec8cb0005086e46480028433231c0014215918a000a107c8c30005082e4608002840f22ec00542058f46001a0f2c7a1000d078e3cf800683bf1e7400341dd8f36001a0edc799000d07663cb800683af1e5400341d58f26001a0e8c75f0005073e3ae8002839b1d6c00141cb8d66001a0e3c6b1000d07063578006836f1ab400341b58d56001a0d9c6a9000d06863538006833f1a94003419d8d46001a0cdc6a1000d06663398002832f19c400141958cd6001a0c9c669000d06463338006831f1994003417b8cc6001a0b3c661000d059632f800682c31974003415f8cb6001a0aec659000d056e307800282b3183400141578c16000a0aac609000504fe0038607000904a600386050009048e00386030009046e00386010009046600385ff0009045e00385fd0009043600185f70001042600185f50001041600185f30001040e00185f1000103f600185ef000103de00185ed000103ce2ea800881e3152c00440dd888e002206dc44500110366221800881af0c4400240d5861e0012069c30b000903461848004819f0c1c00240cd860a0012065c3010009032617f8004818f0b3400040c385920002060c2c5000102de15f8008816b068400240b3833e0012058c19b000902be0cc80048153065c00240a3832a001204fc1930009026e0af8000812f0564000409581ba0012049c0d90009024606b8004811f0354002408d81a60012045c0d10009021e0678004810b0334002408381960012040c097000101fe04a800080fb024c000407b8122000203cc08f000101de045800080d70214002405b8106001202ac0810009014603f8004807701f4002403980f6001201bc079000900d603b8004806700e4000403180660002017c031000100b60178000805700b4000402980560002013c029000100960028027000d008e0028025000d00860028023000d007e0028021000d0076002801f000d0066002801d000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2f3c1b5847f11121c4c36088ad15ca1eb424383f104b21e2c0e78850818b0484020804300aa0144022802b005a009c13185af018a2e645728b9711120fdc1f6888915ca128c4828ac903a2229c43b887303321b9c12c821509e50fb65cd83670a862b2c567890d03a20964360819910e103162458041008616bc2758ba1024200fc02a8051008a00ac01680270052098c5cc8b9709da0fb45c980c5182a2e6c20083670a862974250448b804e00b4090805506d600a4016803f008604840208ae5172e00ec02280270006098c2458b990b732b9423f84fc8b5f13ac5d085cf004e00b402a8121172e166c0208043007e00ec02280290006098c572848b08fe2e6427e45a994de2e7a2d0c4570af513f644484f311b61a1427e448b88fe13cc20483f31726107415b8bcf1732222438987110d820fc446d825910221eb424584aa8b3b222435d84dd10f513f62a5826089d7168427582630052009c01580510076048427e859c8b43048402a802d004e0daa275c029004e00ac028803b02421674275459f87e209622cecb97172604ac15b8b99102a2224225459b973614dc1b34587935a26dc1fc44ef89de405a2bcc4ef202915d64578b988ae729d45cf457188a213fa2b6c8a9173115ae2c18bf70af111f6111847c8aaf155c39c454f89b6153c3dc87ae8abf222435d8714844b089411789308aaf30bc39d45559112152a2a7c6e50dee1ce22a6c3d7120a24d22a5c7af03ba1eb227bc1b709ed0c160f181df0f55091657288890d7622bc1fb871509b61ebc0d98745060a077432882610bf21ff43fd82451262236a27ecae5120a13f45cc88890d7622bc564887b103e0b2a27bc54b04c113565cf84d510320f7a275c4f71732222435d88af10e5048609084eb099915265cd853106d113ae5cb812100a200ac0138b9909d607dc5f481f08a8f2e6c29b83688a8b297452483fa88eb0fb42698a5d07f5102652a84d3173104860208043008a000c5c9841d081211d409084710a922bf420f412197260484028802b004e2e5c0fb8be903e1135e52a8b9915ca22241fb87af03ba151c57e854488e32e842e78a5517322b9444487ad0f5e07742a68b9f14e22e8422b84f308e22e7c26b88e704c21a122a6c4311735152e238823d126115265728acb120a107a2a3c4311735151648284f3126a2b341eb81d1042a19e412c452d8b3215fa23acb9308ea10c45cd447588122e4c20e852d0a8a0114021803f174201042e78a5515ca000c131846117322e7c538888908ea1c4c38887ad0f5e1b040ee823b09ae239c474848b04b2073c27f88a110a11516572890515fa2b2a296cb93024201440158027172e07c429984a289ff2e842d9844889af2e845cf8a0513fe0e945b3857917ee160a204c051008200ac013804517261074090804304c6102426b84ff09ee29542968b9889af10c45cd4409972615145c9841d02422e7c5cc84d7173200345cf840900a200ac01382630a8e2b942314547972e14cc0f844d795ca241426b454588622e6a296cb9f14e22b94279800311121eb43d781dd08e2119447382610cf2118a238c1b708e1148e13083d71202234c49b452195fa2b2a280cb970a6e07c227fcae5120a13f457e8aca89fb2e5c0fb8be903e1131e7de84c71f7d13ee3de87ae89f325d4619897289ef2e5c29981f089eb250c4a9893489e724cc62d893089df404413a901289db0fb42698a5d182a100226dc4db172513565cf848d16c61352275c8890d7622bc43941d583aa075c3d544e98f161232271cae5120a2b2a26ec81f103a0962246c9b50919136e3998c3d0e69136640d881904b1135e131800d08120b2c56444d5908e27f440d881911d20962269c8890d761c4a266cb99111222a435d887289432b94565890d1732128456740c5920a2b945cb84a3056e2e6444483ed07ee21cc56486c1059607445d08259182a08542008a5d1265006e00d80c4895b073c255c1cd10a1128e4828ae503e22bfc56544a191120fdc38981d10d820962223cb991112111a23aca7111121c4c21887ad039a1b0423a87ae893b07343d643f3973222241f9448d9366096223ac7bb0f7211d412c41f783ee2e5a245c1c103be0982243c7110f5a07040ef83d7090d12264bd897d1759121e13088db1261120e3898c3d0e2111fe52e8a4907f9071e0e3826088fb074412c423b838e0f5c130823b126111ee5ad8b61175911d648088e912d911ce24a8c03092d11265d0822b089111c611d826088cb2e7c5028c6713fd118e57e890505962b4a1f6c88907d9112e43b8b98889316542c04447902a21da222c8a910e5110e572844195fa10fe4828aca86d72e6c1b58c0506cd0dae1b58b9a887b20545d0442384ea170a20fc4311735107634f8b9e882f20541ef4409936a1b0440f867687ef22241f543f58afa2e821f9c3ed05fa0ff435d8a5d0e250fc648083ef91aa24ca1f6ca490d921c4a1f5c62715ca1eb21f4c491093202c4261825e87cf2e5c0c5853303d90ef619183bc846b27f411a8a0287bf2d8c42343dd831612c21edcba1101a2d1459443d98fd61fc41e041f183e22e5a1ebc97f12f209821eac5b30af10f4e52f8a6717590f0650683c087a310541fd83cd87420e8c12b43c98762278c1e0ca1104c10efe5cb8abd0fa50ef618e8256877704cc09a825e8773) (ReplayFast.packedGroup 6 0xdb45e283e38ae62e4a111c98b132a0982098c9e318ae2792092cb930e6e0674399409f813e02d425b412184fa097a062cadd121a2b22039c24f178e094a02ac17108e501463e88b96808b13140b88496808712ec5f484b4808301cc3238b9a807f3c6c4e3403b8cfe1c4a016c7f50fe22eb2015c7f30ff22eb2014cb99103a21c2013c02b004e014401484cd1732222435d88730aea07da014c125007e010402a802d004e098c5c9804300522e842e78ae51732222445683f710e621dc0e786c104b224345658afd09d100a65c9803b004e00a417e81210261010e5c98125174200fc02080430076011400180270052098c062812f02622e6445388890b9e2b942aa88771026204440b8259121a0f8c218843715922e6c5cf821b04462a4c29186930b2a135c4fe44e9973610c41b544d78b6a15f2204cb99111210221f6c6bd147904960928b9911120fb2223d00120062d1a092c029004e00ec092812f018a13f422344d58fae30bc3ea44ab9732228c40a8874893b22244384475921a2a34564440997321aec4548872824b04944448b98824b04945cc83ed8d76228c40a8874824b00a4013803b024204945cb8b93026222d42234125972604c415b8b991112205443b403f805200b401f804500860104013803b07da0494097840900aa000c1b585b9173111c65008b9e86cf2434499430587ae24d2157c36717350a066f08df6848b38a41408e2a844b29ac51e421d98621cf2107c8db04c107565038c39140104be0978b92824b0fb40208043007e00ec0228003004e00a413181d515ca150c092854b048a08745d08ae514aa102427b856d0ae6150c3d68b9f0d36083c0cc8225081211c426b42258a9e2144423848316ce09841128a050b2a11441d28582843b09142a18a55172604c457287ad043a0abc57284ec855f10c45cd421d855e2b94388821d0e2622d41828483033a12b412c86c117310c1657283d7120a24d2157c43117350496014802b007e010402183ed007601440228003004e098c157812515ca15545cc42b390f22e6210ec21d08622e6a10ecb9f09e608ec538821c848b15c45d0420f973e13dc107890d1266234c1058261033628120ccc199039e096210ec8d30af20aca092ca55043a10242b98b9f0d36049457281f7116e0c145cc412583ee04941228b98843b2e5c52a8b9302620adc5cc8ae5060a10c45cd420f841e08744994417940e30ec5024305973e222453884f308ea08ec241869305660c1440884ab0f590c1612c86c10cf21c4a159cb9f11d2083c502423b89ee08ec38841d5860a07541598b9f093a22c434d8416893b127440a8b98893b075415983050f122e7c5b18029008a010401d802707da2e4c09888b515ca1f7442781df0f61105e3c4841717310c16159849d173e1a6c0ea88b116c615cc13184d5000608d41308741060a2e6c21887390d762e6226acb631366123426c878b108d0c162b988b1173e1a6c182449d972612741598b9f007600a401383ed04c6000c0ea8b93026222d453883050d2609841eb88e70862241427c449d88622e6a241c1c1036a1c42182cb9f060a13a426a41d595ca07545cc41f7972e07dc5f481f088f7122449a447587ae241449a4305973e2d8c11a8a0313fa098447481cb09b221320eac2b3102a01044448051008a000c015802704c62e7c5b183050ae61aec451869b03aa211c0c681f7024a1ce43a08261046a12742464305902a22245cb83ed0076009c0148b9302620adc22541d583aa0c1442744638ee21d9a159cb9905662e6c01f80410ba60abc02280430006098c231854d0ae610c423a8ae50a9511d657288a90d7616f41308b9f0ba61ebc3ef87e3186a157c27b82250e8e11d42d7847a88eb281c4d9859c88c70acc5cd8029007e01042e982af004e011402a8003005a098c2198431085e2e7c5c9848308ea1aec5288a5b136e1c6c3a2874115ca118a2dec19b03661ce22d7c27716ee2c5443d454d88622e4a2a2cfeb04de3fb2231c8a9173e2e6c2a587af04c21f8c23d84630a7e0da417b8a0714362bec5d64463973e11ec5bf8bad1436281c472859c856700a402085d3055e0fb4021803b008a00b401382630b5e000c1598b9915ca152c3d787df0fc619042b988a90d7617041308b9f11ce16f4580854d14a2296c2a2847b175a26dc2e142b3972604c41598b9910e61b0457284628b5f16bc5cc45d391122e622e1ca1b140d16f6320857311521aec2de85c1833606cc39f45bf8ee209622dec26107ae239c48289768b5f00fc02285af09a629522d7c2af007600a401383ed04c62e4c09882b3111221cc3608ae508c515e60ce8260855f00a40158b970b5e009c01d83ed0af2014415745bb88ae160a157cb97031607dc1578b990d7621ca2d7c889173115e65c982ad0261128e0988b9287db0fb4251454391122e6223fc26111b6279a1f6c3ed008200a402281210086000c0168ae508fe2e6227ec8b1116a0bf2276c4f30d0a236c27682610fba1ec2276c4f30d0a13b2095cb93179e04aa276c67f07e2236c12c876904c111fe23f84fc89d70ff460883f887db0fb45cc44a382420154016802706d5128678b8f2c89173e1c1368f88890f2bf456943f3a01a15e21f6c029004e00b401f80450076010c020812107e611fc06280550006098c2698b93083a))) (q (q (ReplayFast.packedGroup 6 0x39c21adc5f91cfd0d3e1d4834f0c8e39ba1a7c5f91cf90c661d383190c8e39b218cc5f91cf50c3e1cd830f0c8e39aa187c5f91cf10c36186838f01ce360c1ae430d9b4e36b216bc2d7071a0d6c1a78d8085af369c6d542c5863217ac162830f05ae0c342fd443b8ae62e4c21d8b9b14e22e7a2efc85310ae216442a82610bba177a1efc5950b560f7a20fc90f122a241420f83f88bcf10445a085e68cef099433d86768c2309dc5bb409984ca028404c443f95ca10fa21bcb99115218421f1c6f9086e0f8a37cca2d07fd058e133845502d6058a2f1c7e10bc516ee5d085930b75175613185d488c7099c2314055898a0152167c00105b2114c167426d84da289454046f794ca29c45378071080100260048b7e80771b0401d45818b9e2b2a0d1c715186a1c6a0b8c26b098a06040fd8171034515f65d08581182a15f2095c12b025d08d611a8b9e89f313e45cd46f390e62e6206fc26901bd1bc63e98b968ddf1f645cb46ed8b022e822c1c58317411ba63ea8b968dcf1f5c5cb46e58002234213ac27516dd1b7e00288fe8db725b45cd45d784ee175a369c87517311b3e4388b988d6b09a435a46cb940a2e7a363c9ff173d1afe5038b9e8617063418540bf883a2e3c05f46b780020b3a336c0030cd91ace4ba8b9a8d6325bc5cd46af84ce058a226c26d08991ab61328098807b098c01e41f383e62e5a355c26b034507be0f78b968113000c04446a984ce1d9a1b2c36517351a9e13b8b7686db0db45cd436386c62e6a352ca03173d1a8e4fe8b9e8d432cbc5d0469f80122dfa34ecb2717411a0e43b8b988cf32cb45d0467596522e82093c127172515ee2bd8ba08ce71ce45c9467184ca19da32ec73d172517863998b92899f1cd45c944c990f22e621a8c87317310cd64378b98859300242f042838992133c5d540e786a2039c6b0811d1aae35646b187491a86351c69882c91a2e0a8c68c40e78cba0cd46a18d4105060cd46a0865d01ce0b246998d1b063217ac162830f05ae17ec1868cad178232ba141cd2d1a620a0c16440e79a2e039c68c466f90e22e62014cb99111200a2193c327065e095a335c0ef01da095a334c41b14860ff22afc6270abd199e6ed87e51bb9116e22d8256825b04b45c94665944a28a45d6466380d6097a330cacf18ba2b1a2fdc5fb19810cd619a8d4a888f111c803465f888e401232ec3351a990b161628cec8bd717ac67e465b91c2295c4ef46599fc214fc7f1465384a22f9c12a452b8a7214ac5d545e7883623844f343799de60de477a439984ca0e642f346519c52216c715464f9e8e284c7a4464d972e22a431987d8843f1fa410f82610c97001412f46479cce0adc73246459c6e38a45fd8e2a8c5f3bcc4c08ef48c2f0fe45ea84028c2722a443746118daa21ba307c18b0971183602086451725182e56f85d88c130f5c2ef826083eb07d45cb4607856e22844518b97172614f403781ec8c0b061c4508b968c072cfc59c8bac8c030ffc60483f88af32e6c18a84310af117fe17185a7092117f65078a0b17590f564cf89a307aa2e822b5c2df09861252219c2e30b2612421efcb2d133d0da6203842b08050d0e34d83de866f14dc0d485048623244c30f8932856f2e6418882b7115a2e5a188c8af17250b76218843317260b3634d8732858715ac5d042c182ee01ca15fc6410c860aee1b48b9a854f115c286849082ab098c3094113920a2b7449d41119de60e2477a400b857617f415382bf058e362416183370622002c0aa82c1059a35a46ab8d6b1a2e0b740888d191ab21b6c675411199e234140898d191a2e35646ab8cf919f6044438f8b928227344c6808d111a4e34e40898d4e86230c446908343023a34d219bc343023a0cdc69c8d51001635aa2fecda71b610aee6e28dc30bfa36cc15d45fd858e36141b0839106a7369c6d742c786a617f419a8d51058e0cdc69d45fd9ace0cd46a58d411a8635946ac8bdf1aad0cd61638d371a6a0b74164c2bd1a390b1e15e83111a450af619a85fd0bfe0b1c16485fb057917fe1628cee8bfb17ac67f45fb8bfa17ec5c98cbd0c8a32fa2fecb9b0bfa17ec5c98cbf0c8632f22fecb97197e01d465e45fb997a010465f45f99ce6001c73a45f79d5a001475745f59d7617d475d832d1d7917d65cd89091d7917ce2f98b931ef610dc7be45f39ef615cc7be45979fae2b9c7ec4447888e400c2cb9000888f111c5d045f1a04609dc8124339a056002481643378622349c19c85eb0582340a188c3370be20b1418845f18bd634022f7cb9f0bde3a8417b8e9e8bdf2e6c74f88ed1d4117b65cb81ff00c207c2149ce29052638aa2f5ccf9083a33ea2f4cd571ab21d543a882608bcf029404c45e591be279a2f1c6210f69177e46d893a8bbb294c5278bac8bb7000418d82d9059d17665678c5f1591175635c861b0c25174e35b86b904b1170e5cb87d303ae065413041d7972e01440eb87d28b832e5c458878b00a116f65d08b2718c62cba2dcc083010e093a2dac0950122093a2bfc57f174116be5c986d50b3b22a4399457997360ebc12f806306d515d65428a8704b115b603483628a9f2e4c39b81250a9b1d0c1304229844e08a412b45439232247c12c407181ca2e4a020c04100e22e5a27ec50f08b21242276c4c3098a097a274c46f08da095a26bc5090a262eaa239cb9b06d2) (ReplayFast.packedGroup 6 0x3f0a4a9c0ad11e524fe7d88fc0925f376c1088ddc85af38a44328e2a857b199c6e4835a823b0af408e82d692570f5c3ff49299da23b9a3f7cddb0fde3772101cddb0406377245ec8bd173d1ff65cd897f0ff9249e6be81771af51dae165876a922f0f042f341d583aa2e7a25ac4b5180a12e248ac7770fde1eca485ca110d221a9247fcfa31f610b9e4718b8b05cd23f6080865291f7029c143865291f3380470448f7972e1e2437381e310a123d65cb8789109e078c37348f382ea0932478c5950b0923be4bf882091a72a3446448d19c5221a471541cb839606d44f148cf82ea125a0ecc84d03b2211a466caf90011232e5728ac8836f279c0db89de9193235437248c78a822e5a462c32b064a095a461cb9b0d6231641d948c19f5e131c3ac8fb51f862112439c873173d22fe74788e31d2122f634986a503962132421c4c1108522ee4708aac8ed31da4354489f96c61a6c1a181d91099214e429889e916f098430488db116b30b449c48af8c822e4a089c8e1022522b635482588a5314a428385048ed709643b586a8914f09841e088e71411227e42c8bac912f3cfc7aa48939eaa3d9a443c43117251e4e036879290f3059c0ae84ce90e721cc43bc3c10d4921d65cd83d704c2239c3594873973e30ec34986be90e310441fd486b91ba24da433c7ad02f61eca3fec7fd1735218e62187ae90c33ed47e1485f8862185a42dcfe10a823f8a422c5f70be613bc323835307e60e42421c4bf175520ce0b28193099d20b642b826090570ffc60583fa9037382470e47fd8ffa316440d48218c4a206240dcb9b0c6e2bf41d9481995ca1ffe49a8c53126d1ff65cd863715fa1ac20e3cb9f17261a6c3528235038e19ca3fcc3d704c2237408947f58d0e27a23f9c61f04b11fc642b869310991fae5c98a6f0fd51afe5cf83c104c2239c35f47eb97261a6c32085e08fd319f433841958c4a24d40ca87ae8c3318640aa47e78f12215442747d991c2063e499818f127511fe1e483c10d0e11fa3ebc3c104c2236c4f247d597261d0434886728fa716642bd47d18a1e0cda3e6c8e116ae277a3e1c62715de24ca293c5270a091f0652a86270d12224438947bd81d203ac12b47bb82aa09623dccaf90d3d1eae118822d0ee51e8e30e81548f4306ac12b46db8db61ac411785c28f3f187c0aa446b952211ac5d0479d82d2061c357479b95fa2b1a3ccc19f038219ca3cbc88310f5116e15b86d288b3116422d479582ea147417185ff1832123a3c9c04701d6069c01e479197421664118857e8f1f2e842ca822d0af506160c286ae8f1b11a423382568f0307ec0ff825e89572b942ec429d853a12aa024c049036200f23bfc6cd0ce11dce198833304ad1d9e47486e48ecb2e64441868287373e5c7b9839a8ec73d347af47619e423cf23afcf211e6d1c2677c8f0e8e0f3b3477145f99d9a3ba22fac5f90be91c167178e448dff38bc72546f98ba2386233dce051c31195e7028e1e87170e2c6fb421f843e374a2f7cdb91ba50e4e10f8dcc86b736e46e6430f8bde0c3c1ad83931d2d17be2f78ece861f17ec18787071cb917ee2f887051c8d17c62f586ff1c6117ae2e886f91c3517462e8867b1c0d17461c585fb1bf10e2e1a585f11bc50d2e10f838b1b9d087e1ac834b1b75085e3f38217043d09de449827714a62bc45aa8b768b2f29e432b454596d21e4215ccb730ffd016615c805885d3174417442bd857a1c2216bc2bd1a8e0b5c2f58d5e86b30af41ac85971a91111e2a284468bef17dc223475d9f723f223adcfbb1f8d1d667dc8fc68eaf3e747d647539f3a3eaa3a8cf6b07511d1e7a28f5a8e8b3d0c7ad473d9e8a3d6239dcf431eb11ce678b8f2e8e6f3bbc78247359de23c12399cef11e0d1c9e1c78ed885db3944176471f9ca60bb238dce271c751c667128e3a8e1f389c71e470d9bfe3842005c00b1bdd1c2e0058dec8e13351c1ac42bd8e120af468f47099a3634ca19cd01b06710e4680c833886c3406c80f4353a032407a073c0e71bad0c360738dd48017039c0058dd8858f0c346de40e78e120d4c1c8836101ce0b1c6c34709861a370232fc30d1b7d0ce680e833889df403c27744479ffa111a323cff90cbd15167ea85448bef3f4c2a245739fa215ca2f9cfcf0ae50ea67bc83a8874f3ddc1d3448b9eea122c2f98f808917122c7c6438f9d3a0e3a1c6ce9b07190d7674c835c8beb3a541ad45ef872617d42fb8e930bde3a8a2fbc5f71d6117d62fa8ebe85db398c176434f9cc20d3a18cce5f063117e672d830e87271c1c1c985f91cb2191c73445f98bf239da383ce430e0b38b437fce170df3380c33dcdf50bf7377c2f8cdcb07170d2c6db43599aba0b5a1a5c5eb0be20e2c1ac8d7f1ab60d2a2f8cda71b5117ae6a285979a3634ba162ccaf05890eb665682c486730eb419c85f120510ce619c9030875b0eb42cb85f1204d165e19c902e8a8b15147f485971fbd15162a28ff28ae715cc7f385971fb915ce2a28ff087530ea42f98f848753122c7c843a7874e17cc7c143a789163e3a1cdc39b0be63dfa1cdc48b1f150e3e1c7839b0bde3aaa1cdc5f71d710e3e2fa8ec6871b0e341c785ef1d510e3e2fb8eb6871b17d4762435d86ba0e342f78ea6871b17dc75a435d8bea3b0a1adc35b06ba17bc752435d8bee3aca1adc5f51d810bb6176835b0c8e)) (q (ReplayFast.packedGroup 6 0x13a42bd4b138c4624e220bc417173d2c467b383a687b72e8454783da961f1904028478d8f1a2632586c519097e1262403c807174126ee57286271265201e4cf8b45100e26ea585cb9f133e2d8c3524a4d933e2932583c98f04c12c064cf8ba095ff186c30647758eea1aa235cc6390d711ba63f086e895ef01a40974aed96aa1a9a540c19102be1bba526c2cb0c2b2d144038a4c88bb117422f825682ab18540aa46818d022a02202c43108092bae31489328f8723843e14ae3972604b45e1812e95b719643a94ad5973222844918094954f038c0d389be95472a8c5538baa8c872e7c327407580ea190c5cb4ad1972604b45e284a2959b020c043825095733d4455bca231ec6122a109c889155d025655a83348127376c1098ddc8123024404a8250811b0234049825092df1f844b74ab59026204412c4ab383ca09820a0cd591aae05043a48b929537023454d4ab191462e4a446cb99111a2abe1a88c4f0d9d2aae34d8b9e91273cfc44983a6954f3bcc3b18ef48dcb15d446c86e4954b2bcc2fe4aa39dea3bcc1c18aa18c5e2e6a54fcef3181e3bd21c3c383070e2eaa3b1c981070e2e6a1cdc76307352a765cc88a10d052a6e049824e94d72e4c53585e095332e6419a8c3f0d0524264268c4710951b0e2628183096919f640286990fd10cb6361867d100a2a020a9c32d12122e6a0a7c843029e054c276408f849a023c12948b99c2a194470e8e3286eb189c1ba41e1809a07fc0f0400991720022090c27b02412a5e25880cd09712a4e5cb87dd0f121b9a548caf515f617f2544cba10b6608ac2be49af937a07640e349ab935626bc12c4a81935e1a6433846078c0a181a141c13702720a0c1dd49738a1625ca322ce390c8a385470e45578aae2e4a53fc61b02a929f616b88d104c129ee0b481e0888b11145cc4a319462108a070c0e101c6095a53cca211f4d29de29b81ec94eb1a141304a718a6612e2531c6d90dae096252cc41d0d45293e40a8a4d96c62cca51bca371731292e4518846948f01bc2cd4a4180c604aa51cc8850d121c4a51bc8830d9d28ce4058b45166528c65098b9e945f018c0974a2d972e07cc5e181f4945705a4514c299049923ae47584b0944f0e145d549eb95ca2b4a150c2a104991d963b28b9893c30ab40f6476591421d92042c2fd010a049a4dccb9b0c5e3bf211ec93b031e08f413045278a0e149a2a6c7410a9902be12680af04a123b609b81391755035e06b825e8c1b1df456f87ac8b432e842c985a080eb01d43068b9a8f23024c046824a873b2e841ce846f0f2213a21cecba10b321bb42c1822d07391e461ce879085ef23b417b8b9a92eb16544ba49b18da218ec3cf44458daa11120fdcb97030207ec0f9492785461322460cb45137121164d889e08ea31aec26443ad875a230232fc3ad108919664f58750873719644f5839a891727ac24545f5924e197a187c8bf0be90b1649388bf058a0c3c774435d917e0d722f8c927058a17c4725438d917e0e32393c8bf0e4d0c36493830c858f249c163421f858a249c10f40e7924e039a37cc927058a1be22f5c927058a17aa1c9c2c5124e0e4a2fdc927058a17ea512c2c5124e17c4722438b924e0b141c54359924e0b141ac411d924e0b1408e45d1924e0b142e88e1e8e1b002c38645f7875a17da223c3ad088d15ce1d685728be70eb42f947578cb21d5a3a9c6590ea50e9e4f583a6875327ac7b683a8944719647cc4a218cb23e6a50fc6c10d8a09622e6ca5b0d4d16de2db852f086a0ac42e682c8943b1b0436282ca9437062435746138c262e6250cc25f09da0b7c24946b98d721e8a503cb93023618cc2a745e38bc618843f08a06942f278462989e2942b14cc0c381ec940f31143d74a059c520a447154a03902a112a500c31b0642095a4ffcba1102a2d8c34e49fd8d2611c23a4cd590e92355a437cb99102a2e64451886e86eb22443d6434b858a249c1a582810716199c6e4437386e60dd45d5491d923a27ee5328a3c93f30ebc179836c9217242c5cf49f3814e09f412a49538b4e254a4f8c3791dce27b67648ed093b73bf477f83791d921c1a4cbc4ef0c8e0fcc4ed490190923124423470b9202241c12c431190222e62005c9270e16265c6e3885b0622002a4cbc30d0015216e1018db28cb33e4c2358f94875b19645cd8fe310b6265a162c2c50c560eb24f5cf7114ba3dba4edd02106710c4616380e68473187c188823912692756298850493a70f5c111836a93a314c4258405f80be009c01e45418a8214cc5654157832e055c12c49cf80d226fa4e4cb6316ce160a4e3c2590ede219a4dfc047007926564bf899506d5133e0b08191099d26f6339815f0bc126ee5d08b630cf126e6471868913bd26c661a89e693532e4c13086350a9d26965c987410d1e19ca02ec02700ba00f24ccc5330a0903ce249849101e6210a4cbcafd172d1846570861093230b6c4c6498f926a08e4499476b84b21e143b5498d85ea1ada4c2c23d045e11c23a6c04b0079136e5c9869b09b51d2e3a6874b1759260e5cb87dd0f121bba435c3d710d609824becb970fba1e2418048b787ae22da46ec3d704c2237449d48b5916a24ea4bbc37f04bd25d62d9858485ff1f743bb82ff185a1ed24b9c507175525c65b088cc92df1f74130496d973e2d8c34d86a292b3099c12c4957898e) (ReplayFast.packedGroup 6 0x199a4edcedf17363b4c77389da9237266c48d4c2394aa0f5c0894c1991c2277a4d2cb2907910ece46c89de846f08dc1d9465d8252048c2a6865d186226925f4ce29051a38aa503c54d140e18cc3e9cc390cb905560aa825882d305a435746b397420e5c3e946ab8ffe188c304464784d209820c1c1830d550ec60ba8be883970ec40e5826087672e6c1d98c310d650fce32383f297d316ac5a08490917f2264367434b98322fa41a543ad984a0eb232fcc250cbd1c266118708858b30645f488bf058917c65f48c190be11ce661187388943308c250421f97d2087a37ccbe918321be22f5cbe9183217aa1c9cbe9072517ee5f48c190bf528965f48c1914490e2e5f48c19071504765f4811c8503306414045d198322fa42e8470d98321c32005cc19001637fc70944ef984a13ba1f9cc2507e5312e6118f12989330646fe4c45983237ea621cc231e2926a62d585950ce9121e56e8a83120a121a3e6ca550f99246e48d89a8987f05d42ca849a843b08743394bf99742160c5fc857a987b2e4c21883f897b30fec416cbd908050aa642a882c82d705ac357404b8096163a09ec1750b2a1242096c2a9027a04b261ac66b07f126a652286c913f51f565c986bb14de1f544d44997984a111c4cb4c33848a385236dce351c0219ea092c641024a1b6a617c28917551bfe37f831898530634028405b95ba2a0c5644035806a016c0fb4bd191c22f42613cedd153e3b7a612d009118e402a611cf09173e268c78546459c461912610c18d118e12d2523ca471735221e15186bb110e13aa146c291051a097a0c2c16b0309307646d8bde983337c440b8df2982f2e842c983970af5205e40b8b988b432e842e783970b412f9e24c8be70929304e20a8bfa982319ac5c94c0f856e0d42606ca791f690a9e17182a68f4306b43d047058e0a0c3a604c2e30b261262602c59504a527ce0ba89f29807115c2ca88ce93e70a644f94bff880230341ff4bfd886203941fe4bfb886203942004bf5973e11c463286c697e70e941fc4bef973614dc194836286b30d645f4cd17054634625f2c9911dd52f7e52a868913b92f762c984570b422fe42c148cf8a1e233a5edc41101ca0ffa5ebc90d122609625e9c68b04990a1e1d7828706e50d661ac811d0e92350a52bc3fd07f2295c4db89e697a3290c4f34bcf835e06c41e64bcd8856102c1fe4bcb835a06ac1e64bc9974211845444bc7973222143374bc5863238cc7244bc388a210ca5e0c16b09210c6645f8318861f22fc187434f917e0d3a38fc8bf0e3d0bb645f82ec977f169c0ba848f1832124235ec6bd149228f25dec8a90de12eee22c850d0a09163e0778067007916262c4858f16d52ee652a86270e252ede35d888510f51dd65438774976b05cc26284969767193c79948f99c6e191432888f8952b0f5c30486250ffd23de5738a9508d61242374cb970c6e1ba247ac8f7187623d25d8c8a1156a09643c588508fef376c3fb8ddc975f2e7c4738a0d082d2ace4338ab30f651fae3f588b1172516462c885d697533bcc77a811112ed14d637786e7008214d41b14ba78f6a30b43d94ba5823604a43eb4ba392161afa5cec87f11162eb25cac6370fc21bc25c7cb8905810f4e3ef87e307a52e3600282609717029c08740a393a214c405184ba94eb02c424c46978d2e17821e4ca7507912ca65068b28971309fc13c8baa8d1b005c00883cc817702ec56846778d1a19da5c3cb9b06da2f1415d4b8590fa2274341480f95ae2bd4569480d901a203c12c4b839de6088c77a4b81973614f4037836296ff14f41ee485990b2212a45fce5711323952073c8bf01ce2df46e840e781ce37a25becddb1bba37245f98dc696f71b143d14b798b9e2dde1cb887096eb064413040b7849a02dc1274b738d762e4a5b8c69b135d2dbe34d89bc85e30bc435b4911910618321eec5b307b918664888618939f06b44e746cd8d9a1b4412c4b6d973601bc218836296d708040fe8baa96d32a0c26e8b3296bb19fc3384091973e1a8c63086c6811b02340488acd01bd2d6601a805b03dd2d4e79f8fb51eaa2c4453c4b4d886223142754b03862a2c0a5a4c8a30d7619ca5a3c8a30d7621ea59ac6bb10f52cc67a88f530c9e3ccc3af4b2f95fa2b4a596c7dd0ef21eca595ca6900eb10ec1fe404180ea01045c942f785ee2e7a4dbc9b7173d2ca646f8844960f2cd45d6463d8c7a18ec1b14b03881a100a553c1b3160d136e5c98a6f09b509561298bcd04a92886714828d1c551c6e45183348e1f1c6c3878e291c5638845fd8e1483671c540d987128eaf1b3436882ca8ea70a8c36746598cb21d5a1d4c3a90ead0d761d4875286330c641ae430d861a37a245fc0e71bd51d5e5108756891728847d4438f89163d347b2438d871a22fc1c78eda94470e3476b4991871a3b52245c48b14450e9e7b483a6918f2d9c5cf453f8a7e2e6c58188c68f1b00543c646e582121b921cac325072a264230ac99f0c29002657d80088ea32e6445487509407280c5cc4a078232281a4e7c0e3139d28560d78a1491a72434469479d834a1e72024c3230091183e2d9860e8d73244c35c497180ce2a9a402ca6d12e117be2fa85ee825b2e4c05d812c8d03201434049239246248412c4b2795ca263a591c8e115ba24ca590cb450cf12c6e5b186789633202c33a4b159742)))) (q (q (ReplayFast.packedGroup 6 0xc944c6484591b62112457c8af14d5168e53e800317d10d862d18c6e86730d8419c4c598d4a316423847d38daa1f4a67dc41d15c51f9e45088010fcd17065cb8b930c821fac2e086cc99f301241e841498292356267bc6510dfd33d631f8b7a90eb22f443a4cf381ca1faa2f8c1190be1089636a822499e33d441d342d785ae17a2677c0e5080933b65118eea996332c45c147e78f1221543f347f594221fd243acb9b07ae21d431b88c299d7078c1304c3b98762142674c66b080932ee3428cba99cf06cc1304c499dbe2e6c7698c491dce3b241bc8c9c87232004154883486a70d4c1c847e790a230ec3f348b9917231ea672c0ef07f928e652a861d1471338e62c89fc97a716ac5e94ce18d0e1a4c35a452d8d66307c2964cdf983e15ea66eca850ecd336e08e835a99b33bac66bcf0114ad33561cb8cd3881a2f62296c3970a5928265af8a0899a32a1c408876d0f0e1aa25dbc801176d136e5c986411162136a36dcec91891195e7008e090cae1b6a65bc8e911a532167a08f54989317e464e8c4b0c5e3b7c3834a8988a216545444bc7901628745e3430f9c0217ac3828c33061d04b60968842988b200464247b996ca1ee22c5cc3713c90a1e2d6858b0af90a16143828506e52d763608b5c985f38a47158293185d310e228865e842f085c6ed4c3d8c661bc24c6c3a113192d1e13083c10d69197632e8b928e3f22245a3438d8e3e0e32176c2ed07191c9e38f872689df0bb4393436189de0d821a9c4ef06a51ce6621873897bb310c7954a5798863ca2186c30d1891039e0738c48869f393c1a745359bce3112275c4eb14ad0c0618085348297052c5cc4a3b94762e625decc05173120361518c3c8ed720343b54ba5902e1b3a2c8c59117311d9e4ce8766910f1b244434b9197ba2e825a4c13f174928565de8b9690072d245c946e582061b923c6c0110f191dd622781a90a1e266228fccb71731061622f8184854b171c15244138a3e104a229c8030ee90e5622983949363241c4d849a7942a2e5a469c9a711a50be617b82f8861305dc184464980822e44324430380820c0a026c04d026a07fc0308088999f28041e84ccd872e2f6a665ca4313f508ce5c988ed04662eaa664cbd7159529065c981351481331e1cb841110552ac60728ab10da5292e34d8a4a998b16542bd4cc39eaa3cc479f42ef85de1ada660c3bb05f9055650f815f02a9012e190804a997f228c4de40b981da027605c809c944b069c0d28256861f28941874cbd852a023a609c315082a304c270cc1517f9012e0d3804a89bf138426f825e89cb13947de4c759142200443d4a079c661bfa096c12d17251c6e1cb871a8be32e4c08d8a06863317c418c407980f20932570c93918ba24c222ec59508ba15ea3e9ca6918e9153e5c9854d0fa6153a479c59511e5225652a8ae1112932ee50889e495db0a0432b4895912a2bb2581c39716050fb64878a6907d932e63418c410d9d312e77f8c4a996f1aec4518590996b0adc3414cb391422a621d6ca7907592f8e3288e328e37103420045cd95c222542e6458d9ab2051c6ab451b89322f8c24942a58a36163420c82a50bad052e366871a8293355c0a4814a996309ac5d44185834a061260dc2ad024d12562458fb4860f0104183448f892a306c2474caf88ba176a0b3c1670e252a7e18a8b9a9373312c54f89b8995b3b9c64e4c9f98d22b2c5738c9e995732ac0728ab099570a8c19a4ca982ea146c2d184908db71b6c1228e32994f244c55a4237847e08da0a8c151029d32961658660994739341a745919002221436944138b8e104c2c84c05956a228c54c4ad582ea301251dc8a1156a2a62490c92114762b52567c575159d32866f28c4498d32b2c6348ac6993f114409e4217842e377261fc51d187d327677e8c4a993708b411882568d5729543554c9984622312272c4e51f7d2f8640a8a988e8f1d1c7aa8adb1622139a127c24f17c2094264bc2811c152c3e4548b0e992b0a0433d465d8d1e1972649ced31dcd324679d8c8f9dfa312c7924c8d9de60dfc77a49db93b6312a60ccb411831322e5f4800514f91b6e70586da9913205c643cb99190b228454c4c83800a17a263cca791fee31e236dce151172387436d4c819e762ae263fcb41166531f65e28ed098f7392418c46ad8502382c70e409d813a1ab263ccfb51f8617cc4cb414b82962eaa2c8c29b0b2121862ca81750a3a117424845fb8bf60c3a32fc51d0279139e3ac8a7910c2197a272c4e509ce097a355c3d70d5531de3118934972b2e5c450897c836f23845a081b68c632e545cb404980ce038c024423385560bf20c2c2330309109614f84250b211866318861898eb290c4878a3c96ab2d545a78bac98e70f341fc4c7186f23b22637c4190bad1c26383870896332e845a28b1898db05dc433419183221c42632c1770f69318e5cc880b0d9d1abe0b686ae98bf18843a181a293d724144f54b47902a2d1a62dc78b0d51315e3138ae50a952e8e5cf8a6f1745315621d8a690c2d27f65cf8a1113f92d764098b5c984b1f8431087ae8e2f371c6128b9682cf059c38b47758f161dd25aec69916b9314e44c84c8984b0e4c6124c5187821a140984c3d8d761b2461e48d994ba29141fe476791b21d9a3e6c6890f9931363158c3994aa23844994c3195ba24145694c258502) (q (ReplayFast.packedGroup 6 0x173c68d40ff8b9e03fc22b8537158a03fc54183ea958b1414562850d0f852d9e17a8c9a81ff173c07f495d9112344a2dfc2f712ba0d8a1c1c2b7070503fe07f8b41191903fe64885bf01fd1e365b38b9e8b7f115c29b83eb0a0a143448787c287d7115c00381b1179e1e32071c0e3007903fe22b87d10a6e22241f58b93086201bc5fe80e50d060adc07f82fc87d7346c282850d0f86295431383eb121a244c01d85be9a372f3c406849c992322246204c8d9a2e293c5cf4c5d93361f4a627c3cd0e3d171653481c6884b08ac70a437789421cea1b8c5c508490a161b883770509289e15a82c8937b0bcc1b8836e838f26f40e3438182420e045c441f983521e040fc42939c5238ac1498be905120e0451346a791161a9a624c7bd07f530de441877d0f650a16145828497f30bdc2394111993a3124646811117d21c125e8c99b1696283c5e8478d97421e345a647db92de1f6a2a3c9630a8d2eee3f087b0974b2d1423f402d941e00b25a6cc9b19891f0e52a87c2966b001c5c9843114e12c8655a8a4a96370bcc12f4a71979e0e842ca83290fa22b9469783cd0f7a01b402f803d0cd218a449987ff0f5a152c47089d302ee124c13484ec94a70bdc25d4a318242023412f4a1394aa189c27949959112212249fc889166924e65d088151635248e0c58a709093287c36747ed8412097a3e2c065055d1a9e52986a68a8f0bdc2a3402d94160f04312802c8f3b19ac20047639742202c59042e7956e32447a840df81be0b9a353cb3d0d4d1b5e52a8d20800f2e7c0038ba1102a267c4ff8889143a1b3a340ccb5024d03ee07d80ae8b1717f40ea43e7855a0f9a27bc6d70d0112167d784c7127d09d613a8bac88ef11fc1e0858a875706c469140078652173c0034383831a1f140f6428f91061a0a145c28f0516097a1a3c7ed0bf9001e2ca8457068e14dc0038c010a0a06c45dd8231179e15ea003cb9f0706266c23b83ab1112115c0038b930a6e10c45e78d250a0911de364888908ae16541a3857b102e1b3a1c1cb9f08ae001c5c9834711c614dc21888890c4e29541c180c1169a34bc38f83a5179e34942824383886201bc29b83631a3a13cc62e893885f708b43ce42bd857a216c65042eb972601bc3b1838304650ba644d8682852304e4226415b830207e2016c02d0f5d04064248c4f109502661188098816f0ca442f40078b9e0d1c00380b70b2a0e9422b86bb1112317c471853706522f3c3e88b9f0a0a2b9c6008bb914aa189c2af8c57126213dc2a6822f03aa2e945b386ec816f165422b86bb1112173c2bd88a3016d037e17482fa817f248c51e40b7902e1b4a00dc8170991001e698815b068e228c19485cf173e1a6c29b8457179e141424284770a16346c572852707420e942ca88e30c1e34bc1e687bd00da00f45e68629000e2f3c22b8d2f079a01b419483a10f7a00f402f85370b9e141423b860f090a0e941d183971a36165447188170ac629c425d8d1f031a0bdc064825f10a20b9c053829105d6006c05b8b9f065228345098a31017e0ca45e6814d01f21e644b940bf81be02fc2188bfd0cd2041c498824b132a0aa205bc41708760ff4334810713ce279461b824a800f0a1c2be8b670b622eac0038bf9031a12dc17b809108e210ec5378a7307fa19a415781011262264c05b82770bf92fe64248901051201ca3ccc42f07f9056e2ca84571a62173c5cf834705862fe42bd8b67102e14dc1948d1b0b9e115c3e88617086210ec5cf869b01220bdc52588a3109a07644718ae50f32056c0e683f6935f189441989bd0ffe086436647998d4a2e7c4d781d905460f0441586251066106c498415b933a1a6c45183b70d9a26c430f82cd0bc21e640ad82bb04461ffa046c0a7011934c65cf899b0fa508160ed8205109123ee47d825e8bc3010403785e0821f0a5c08745118a2a0cda212c51108490af62f78ca1057a14d2166c8a3059934be0d7822d030e1aba695c2f70d4534a606480cf06dd02ee5c981330175349e06480cf06c9347e0c084c5096930d613d8d1e868f0d1c3648889102a1b3a1a3c457068d1c7e2188c34868f22242e783290a6e0d1c1cb83a5179e2e7c282871f172610c469243478b9e349c194880d1112238c29b843117b201bc1fc8a5d01de03b401486cf103e348419e836f068e030469185049a4f1c7c5c94d2595ce238c3e88c0114aa189c62b8cbb09e624c41118a4697770b645dd8d23835e095a690c62715ca2f5c4994d1f82e601ca68dc5cf08ae300428281b1035e0b6468d4d1d80de10c45b6898106dd346e3de83d09a33202c4418c409a2f267c5cf4c418d9e31043414d15910a344e36486ce9a2338cc1a74d0f90ca2e3414641499ab2355c0a38148958f11ac56344df823a147c6a141498282137c0a4482d9a1a0cec1a6882c9a1b0cec1a683fa99b3264466c477b82321dec1c84d0b8c461d0c38a4a398d8a28e2684c08f04bd341e35d859098c31a6c4264bdf98c22f7a682cf010e710c3e3828651061d1be618786f90ca21c12681c8e1027934065cd8edd0c5e1c2210bc8d1140a085a67fc41517b12d36359822d046219ac5a64cfd943e1642669c40b085a0ffa637cba904d22e0a5b2ca550c3a13ca535c9050d55299e34d86a4908b21141e448b397363b7c1bc8cac873f0e7c669469f94ce2d94459869e931b) (ReplayFast.packedGroup 6 0x22243138ae5103a137450f8a5909f61bca3c2cafd13d51db63c2876d11592c4e2d382db09f92bae25d8beb096d263e3b98b78915722ac40247d188ae1f422aacae50c4e15523c3cae506e91c56207840716d5174e21d8a6f00e22ffa2cec2e10a3515365c986390da216720a8c25917ae174c30e898f0a9a1c520a7cb9b06521e1a0a6c14f02a20534276460d9122183253ac815132929c65f08b988f0f14dc5b643758ede0dd22ebcb93086201bc04245c98b92175a3b4c7870ed11fe61eb890518ee1fe2533cc2b126d08460ff821094b3244c5bd47d393361f4a3cecd07173107d6218879c806f07d401b81ec87070e0c514cbed03dd27a615186c9080126be2088bfa931326245d04391973614f403783911701178e44485e293272e844d68989927231ac4ff495585ee25541b142cf85ea0b3a4bbc2b71732205454c493f95ba2b2237cc6a517f211c216bc6f905ae1c12188c3bb05060c421abc35704bd0fa612f82df07d124be502863c923b0a5c1448250895308544f4437b94b2128a05dc2ad01750a561bd8b8883f312a424b417f82fe07e2129c29504a513f60ba84fc86c30d845d04391980e0d92172c391130e0b9215ec5f5172e37246e882bc91fb382471188f884131f941048b9687871a2452a89e883070b8c1e1407f89da097c090818280f701ec03f83f891f7238c5b245d186b217d46e88ca11c1617445f18280913f3f0c443c5f3132d214e2088cee8fdb2e842ca84510af51e7e451889e8343066c0d08a168ecf1c2c3b3478d92fe2c4a397c5eb19ed02f65c980bd1835028605081788dff095c3b9858e8dcb295401d46d9889e13b446746af9d923402351c685053d195e5cf8a6914cd18f66ed8ddd0cce2e5c49787ec8c53107439781268c23205434e45e182ee0fda1f6ca49135a0fb22c5c8150845084610887ae8a8f223c59d861084eb180c13a4527972613b442180610556050c17e43198652221a140c3590bea3744650835b0502195c70085eb063230cc37f450b8032007400f85788857205c19a442985461bca213cbd70dca096220dc7a10a2a14121f5cb9f03b221da003c329000d0e46429898905c90e2602f82f306c90d862d983f486af13b4188c2f309750a7e52a86270e2105ce0b984c509250a2e16589ea800f001c4448aae8443240c66541cf986a28c20e3c50b0b920a7c1b0417982ea28a2083c10711f903e631387ae81e7295431380f911aa03ca07cc889143e07443d640f3844224ca071c0e3185d001e0038ba1102a28742de8b63173d038e1bd829280af29745ec4007800e222402b84570a6e173c3e880e30b9e22245e7880d155d038e2828ae70a1a189c52a8c5707ee00ec0e786d717ae235446d8195143e339a003c0571002001a045c5cf016d01660b68072800f022c2e7828b0a6e115c282850d121e290c5738007172610c42ca806f00ae205c40a857b074a2e7c02c82630db2187c48e83cd111a1ffc07982af0d5e05b41c481791a11022e1458457000e2e4c6098ae50862173c0728669072216540378057102e0c444098bd70116015c40985cf06222f5c22b800710da2cd2045c88d00b2098c30f879f079a1ffc357816d02f2023c02f89510b35017e1c4897680b3204c1888bd701162ad407183cc800f016402b88010b2a115c1c883a107460e9402b8817114620542be878d000e017c036808b04ad017e2a38aaf10fe222c00384570b2a015c40b88150afa1e3440985370516173c282850d06222f5c5cf869b15ce0e441d2805f17fa10c420d80f905ee109c5b640f983aa024453983eb0bfa2ad44c9842880bf22642c5842f000e115c2ca8057102e20542be878d102614dc14585cf0a0a14341888bd7173e1a6c4518ae707220e841d183a5087610ac1f28357038e09ac697805f04ae0dfc07c803c80bf14dc22b85cf0a0a142c2938d2f050e095c5d5805f11f5162e43f888b000e115c2ca8057102e20542be878d102614dc14585cf0a0a14341888bd715ce2e7c1c883a107460e942c58a7307d62ad404588d504ae1ef4036803d0cd22baa2c5cb9f0d36228c2f086a3059a0bdc4b18bee8a8f2e7c34d85370b162e7c21d82dd0bc2151c351458b855e0dbc5378d2a8853235445a4427936223a455a43eb973e187c3cf863d0ffe0bdc4c9858a800f115c2ca8057102e20542be878d102614dc14585cf0a0a14341888bd7173e1a6c4518ae70fa20e441d083a3074a001c151886d0116095c538806d007a10ec21886290d4608d4485854b135e09821c8c59500ae205c22b85cf102a15ea145c4570b9e2f3c02b88170b2a20542bd405780ae222436486ce81ff29d424840e391aa2bac07140f98c521ffa070c0e104ad03ce6468a4681c3326c070809c81bb1ddc1c8408b88ae34ba02ccc5d173d015e00383eb00ae173c1f580ff000e344c5c980b717fa16542058b9301ca10c4037853708ae173c282850b1a5e0f3402f858f01f20bf457182ab056a210c079897302e616b425d82f304be0a2c04540579112189c02b88a3127d015e52a8b93086214dc22b85cf0a0a142c28687d1131a34bc38f866b189e0e5c21183fd00be163c06e842700ae01642144423972601bc65a82fc8117022c2114d138d76228c19a4c91855e32360658362897b0bcc25e4ac5831a0d0a23cc47900e511ee482847a87d7))) (q (q (ReplayFast.packedGroup 6 0x326c050440f82a624144d78b9a87ff171c20783fe816b02d403945b9953616e4571482981a6124235ac22b11e10a860bb868b10520a82343cb930d9a32fa148cb970a7a062c49682ad00de28a2068c40b01a20a42178c68710ae284435a42d5889e0cc416a82f094c72e6435d886e945b189c0d949b9916626e464e49e1972e2dac0d48a2c8e0f26dc5d0436197421654228822b06c116162cc85cf08c2161221ccc9d1896309c38340af815a02ba164c4390a720b224c4cb4b0fee322a496cb9700de14f44f04027804e095a460c99f118124965d089b5131110265cc8409000e2e5a430c10901ee04145cc8a630129172600a85c88f1b08c464d85c985b221822d2ca550f190a6e2d2829b081e1722358c31f0b9e1412280c925125a1ac2237c06f0a0105a6237816884272e64364821289b32d8c26c869c8dd32e6440e86128c6318c462386e89a8b2bbc30f87ac9a7f2e844cf87629a7b0e944cf857a9a77295459341ed945207b2499c93315d7143c5754d399dbe2e6c399873718e2264269bc153127d34d616f825e89fb29e427e4c6b82de31aa699c37d052934c64448b988e7f190439f4c6196c63182065cb6d01960aba697c415062a2ff2695ca830bb12e065cd843117012e2e0998b8a8b372e6c0a78329086201bc065859a989b2e5c6e386671a11235e47e8ca286cf2b7446b836697df313401e4b0f961e2e5a53bca5d105514be0d48a768a4b14942978baa95d7115c5f747178e2e19ea019c62711121f0c3728bd6805f00cc0174605831a1814028446985e6130c57542fb88d20bea692c41118911cd62ca84510dd91cce3998735184e3baa691ca6f173d346e3c58b20884b38dc2128e209a3310c40728ab086b70d641ad4d158d361cfe537873e93cb238c4f2477b910a1a245ab877a98ef171c2e58baa98e7003c00b8c9a956323143c98c7288a722842298ab084e7231c13948dd87ae31dc46e49e1972e062c4f04d139c0208ac7048e3f1c2a387463d8c8b1c65217e0a98905121e217c5cd4d0f8ee6185a684cdd11941341e71f8ca29a0711ac2308ac88edb03f4082810d103a1db235bc31d0d6d34060118025003e164c2ce4cfd968a285a593c627164d1b4e5cc88a30da50d8e4878ae506c5337e18b8cde99ef388471b40f995ca03e2656c58d19152a9e5cd8edd0c5e32b21b1ca490c4e315c0ca8aa6805f00bc1b146478fee191a38ec6890e392e065cd82f5170109ce0c68273149517165c988a30d3617124fcc6fb0dea04c2177c8a30d360762169c2d305dd1f165cd83af0a7a1f144fc4cef875e0bcc15d4ce797ae2b22671cb9b1dbe2ea439b4b4396862e82269c62709a50fbe52a83ee99c306541304cdf8a1a275266ec1410fde320c31e49998a1a2662665c6270f59331616a82ee9557231c5b186ec9437267c4d187ba868f0f641a348ed8c3a2c8a401cb9308762aac40144d182da286a265c4611875017e5cd825f00be0bcc23942838506132c26888ec83bb07740f18834996b09643858cf4893b12745cc489f97321b5443744fd9f6a1d6c44f43e785b213f2033cb970362019c1f344bf8a4a12fc575484f82da005c64d8595011d02564508094833f213c0cf8846996704a408b81230b5616542d383c9133e2e82646c4511086125a2abc557172d31fe15483c119c20982635c22b00e50a3e400828e8c8f1fbc323863c8f330c543cc4c678f1622841548af096872a0c5a14c5d973e239c0484c5998b22e7a622cb9715fa18c2424c849173131060c0825e85c30b842618be69877145418b89d496872d0c33a4c318aea30c20b5c33306621dcc0c3816a92e30ccc4b84459885a101c5ff416b84ae11640b54c339742164c228836093f327e412f48c98e16232217cc5cf0652214a06fc0c101be0be2615cb9f0d2628445b1899f19c62c2a60dcb631835246648c8cdc8aff2e8466f857e9837267c5418c7e8b3b114412f84ed0b3930460c6818b108d301e46d893c97f3004400780410c8230443a64bf191420aca5bac1a303662dd25f7c8e31a05083e16588ca8343279c0d0820e90a70e5c42940558a1e0152533ca671275254e14c895297db017412b4beb835226624bacbb5180205ca3ddccc517411e8e48387a28e5f1aec3428a550e82189c444871c87bf16541ef8ba08c73096431c87ba861b0c346ed80e7058e36cc5f88ddc85031cbc140484594aa21122e8c22b12e90e2e1c585d08dff0eac37f4be399662e62088c11117352d365a68ba0932b26545cc4ab199fa2e6222ec45d17411dee09f877a94b70a8c55845d394ca174a1f3c3e7172d02ee05d8b928a8f296c2a34be19a322e624aec95d173108864cd8220859b0b345c94bc79a2a2e625dbc4691a5d144618b85108a5b14b45d04bad978e2e625c2c8a3176d2c166228b98850f0a1c5d049558a7e2c1233acba10d42319c33a431382a62552167c313059d2bc661d884e8c530adc31446a795e21a9a2dfc43b0b7d2abe5578b988f270cac3c94b3f90d2343a4e7cc4117310cbe19789ce8b9b2cfc2e64a8995122e824c6c46713192d764d08b5c87c729741f14b798b9e0c7c66a4b4b803e006431e43ad9f3e0eb259dcb8517312cd61b6803906c52cc640b85ab163a15ea456c889165918463088ba0874f2cc41d346f396962d445d646b39742326c35944fb9732) (ReplayFast.packedGroup 6 0x2d2c15b8885008236a403d86cf0b9e32e436486c50d823f2c71f8b930bae3d7432484310b2e1a0417e8b09030a032c0a98315017a0c0c7648d55057a3e7c6518d3917ca3ebc29e84c703da06040c38aa1118a341403e82491e36193c27e40cb856e221465c8da917362e4c21882fd0bae14f41b580cb048607b2124cba108a234042c9825f0afa01ac2578364848701ac62041858f0e189c5728bd704861eba03dc885139e09245cd8b930862369c5d087cb056e22140208dab0546175c340807b065614f40f68187118a0f3403e87ec80f71b245cd8431101a01ec1d08a25030936ae44286ce9b530a8c367430395ba15d456441858a7a07dc0658780817b02f40c288c484932e6c3e588850c4e2b946ca87af0606165c58482490f0e24344ca4249800e090e56582490485369e5cf8da70d8a1b045264da7910a2aba6d2c8390d51368e66c83ac9b43257c23241c59a3e0d5a0dcc1c5037207da5e0c94d12d62f02513c3611afd2556218871a80af33fc02b44358b6210d45134243848625526cfc6290fd136766768a568e273b4456c405780ae1c4a6cdc78d0f7533763c687ec8bdf325c66e85ee8e3f0b3c38f4d99994626445f284a1075a335c77989811de9365e4398baf01b936560b0815d0f5d364e5ae825895db325c57647319a861cc46a044fd99ae13f26c8c26b1541363e5c984ed028a149a6c6c77d07ed06d619481b49ad71dd44d3877295b3319c6b5471d94aa1c721f8c3f106ea287a4d5caf315b22b2a4ccc9ab1331057e0af815d0e392f0677a8edd19b1117e22f8bc085cb22941724b55914a226c5aa4d8b935a26626c4c5a70305361e573850f159114d627685349b0b32fc59940cf819e124a52bccd713e2295a122c245178913f679f873d1eaa2b6c58884fc9b0716c42d68baa9b0326e436d4d478a62351a6bfcd551c0223f2670cd3b19c135f62d5857e8e3b221438e4c9997420fe43c78c990f750e1602083849af72e8464d852c83c306a40f047b192de098431287b09af31dcc3ba4d7797362e7c65b4d7594ba0ff2182ca2d0609266652489fa8bf33b4c2fc4323864606c44cc43bd877a266260fc50f027912ce2598c1f096d2dbe4518b6e937b14f403784311379306652a8c1885670acc5cc4d73909a24241c1884a9ae30c7c67f4ba98a2a1ac2550cba9154135be5d089b313fd15766828c0b0e7115662ac855d0c2d35b63338cdb192935ae66b8a571817309c77342bb8576302c1b24d69972610c45204af7972603bc57b4d6780c207b2153c1770efa164c1534b81820a042440f899496fb2e6c00b8015118a2e0229ac44f17cd06d60a988ca8337066c0da810086b30d64650853516fa0d6a6b2c43b0dee30541fe4d4b973e1a6c6a54045808a0fa20f6c1ed172d1d964008764870f0e1c5334d6395da2f145fc8d61848a31ea5facca110b6047251fca3f147922ee57788ba870b01bc02842b391120aca14ac295070a04821c0cca31a710a5614a83808ccb19944b7456d973e0f045fa432797360c9c2b682569abf16cc11585849a972e7c53780909a6f0d6c64a4c7b9c2a3252604c8a1108d08ce20582329803125c600849281ff205419a40d7981203fc06b47678ece096208ec11d194214d45be8cda97df36cc66d4bdf9aba31323e6c8e116ae2f7c3e648d78e1a235a48fc67b15161c3c6aa891e8e9b1d345f7421f9aba087a52bcf0314ad2f767818bdc8e733c0c39c4a239e022f72399ca230e65319e5118eec93232644399434f9c6a0d3a5fcce3518f50c361868e0c96970c34707400b861a002a073c0e71c192a2e0738e0e8cf7039c005434b869619ea2f7c34b1c150d661ac85ee8beb0d642fa411d823a17ba2e2c5c5173d05ae0d4816a89b313645d0445388a62e624ccc44f133126861908bf8851f0a3c5cc48c9821a232204ac095173118e64048c6687171b3431c428187160a0237ccc590df1137e26f8b98881f2d2c5cf40c3921e103a060c0c30182129424c4803865234da318c631172d14be2978b9688df11bc5cb4169835605a2302c1870c091cd639a8ba089a3089c268477f8862200a2e8c4510ba1058e0d281628cef268433b421d843a2e4a178c69305e1172600885c88edb2a2c3b646958d2a204c3bf484f801e213a06fc0c901bd33d64838cf499f32e7c50688e5082d27ee48189fa93c700b44f14a37877211fa47cc31f0b9e33e226fc6c5146d0bb635d8d42857b38fc6e4830d1c2a352c26f82ed057a23e233ec9b50cf9235e38788d68f3724143cd491f99460bb246bc8d705d923e647c8ca28bab247c2ea4d5d823a17d231dc5750c15175631d85d49ab711845f54d559c2a194467b4d53891a27fa47cce0f1c4223e26a8c3fd05ba2e7a6a7cb9911461e726a6c30d1c02002c706870e9a97385400587190e1e19447008e0c9a93008c012801f118e0d5a6a3c44f08d132fe4cf8b9e8bd707340cf4163830e058a187c5eb061d0eb67cf873d15b6224c1d64c4b883a231c62c4c47945a1554593826096eb29545ba40bd972610c405e4b4b9422067462c4383972e0adc0c6838295c72284538471b862a1c6a51ac50f0f421412515c22b186928a621d8a35125b105418f83fc81f702b42cc80fa86f70bf421d837a81f708b451540f5877603d407d43d1863e0f4205ecb9300de02f2050c015001a)) (q (ReplayFast.packedGroup 6 0x16342ce43638d920d8a170c2e104bd1c7639786aa84db1d2c13646c79d922e6c76e862f19b11a764bf893c8cef3b4455346698ef61aaa207c7ef0fee103a32aca850189192676886099446302c5ee43379ab21d546ab416794aa0cdc0b345fb90122f1a2d2cd430bf5148e2ca852307d104ee09d8d7a88ff3b745cd8ced08fd162650e8588841f29641074597918a2fb22c4ca8f0596150c53f45839da63b9c4dc45458b2a25d2291c59517690ba643e82e889eb38ac4328e2889cf00940118aa08233045c08c8b82891b04a409f8b828033006400e8aa088ff18bc66b44399742202c5a1440f971a18f2203cc971c7e22e21fac2b703ed059654584251a0d05760b2815d12610fc65888ff709cd0f865b78b92870f14cc230838687b7054c334415982b221ea1cfca830c290bae77982eb1de90e1e0d48ba881bb046409f80dc86cb11445e7836486eb010429f87cf03d90d96299850d0d610cde2d2830b91aa287a153c04b079908061e685d083bb01040c687c703e507264718386838710e4792417f9ba22fd2076c17f04bd01ee19485cf0fa100ae4008b9f00562e845b18d3e805700ac2e7807b110a24140768add0d9e2b240afc6c50d8215d2076c8a3172601ec01580ed173e38fc60a8fcb0c5e3cc444286cf178e1b143608f5d1f5e193c52681c30f9600ac03d845101da0adc2c9843f120a01044a6815e83873c6c21f87310f9637246ae8dd117ea2d2c513800b0e1e328c1c68ff7098e11447cf82b7008214fc4b581ed1dba1cdc250873b15b61d644438fc31f6a29e45888f551e7e2f04764804b02ea16542e48c9b1802129c1fa415f95ca06e404d8491037e07240fb40ef8e0a1abc79340ed920a1e1c31384ab093a2b9450f8581042a253449e8a54805701ec5cf830b00562e7c0af87cd01da29543e582b70082115c3ba8d6b06620ccc1d18b4d08ae230460f40ed973e01ec1858451173e057c3e6807b112a24147e5868900561f2c15b80411146226c4528b9303ba080407683a307420e9451281f703fe0a9c07781c307c2021427681750b2a125c0e441c394aa163c0e18acb0cc2165456b88f70bfa2792185c8851742267c65b83db10910a9e1e68c7302c503b60af8fcb173e01ec015889b114a0774451891b1eba1f343278f1b0c5e3cc43e58dc900161cc46ae8dd117ea2d2c38782b70082289c19b8ff717260bec3dd82a71a0e03b4764838d13223b74185433782be2e7c3e687cb005601ec44d88a503ba3f2c3988dc91aba37445fa8b4b144e228c5c9891b0c9e3c6c3178f3100161c3c7fb8f5d05f61eec6838231071a0a9c764899109420eb466b8be51dba346440687c0861712846d142a780963372100c8a31726229444d807b173e246c7ae88950f9a193c78d802b0c5e3cc43e58dc900161cc46ae8dd117ea2d2c38782b7008214fc579896512be07b42fe818b082e35544d182011d92012c6cd420192d63b747fb87270e6e12841d68d071781077644a89050d122d144cf81dd154a285a0eeca551182327a0afc02b0f960adc020815f174207740d4846103ee228c5c98bc704020cc419986b2840314cc5d08435040207f423083971ab62f6428984071b0616242c1424786520cda0eec07b03ba2b74482888515922a1c5428a1f0d9d07760af8ba108a200ac03d890502be2e842c983970b062b943e582b700822b2c2a0894d03da026c253851a81db2e4c21888c501da091a0b0c90500b5057e0af8b9f0d821b14526415f910a1b3a09dc017002a28041cf409b91c60b8c533402b910a00ac5728d9480572e7c04d802b0aaa1e1c0b0402b973e026c0af86270f821c742aa83c115ca0adc39080411726039409d82fd0876128c20e8b9f00562e8422b8a550c4e01ec3e589a703ba246c47c41dd973e13d404886cb118e268c16141618d8a295450f83b711aa11da0afca550d12189c4428b45133e277c46a81dd174a05840af8ba70ede287a0eec77703ba1ed204dcae5173e026c15386c517420dd42468b63143a1a72183cc9d17b90a9e442809b18c62e82124ca5112f624d2123c07d024d06163648d8a81370e5c015862700f62e7c3e5888507ee15543c38ae5054e365404d8b910b76231c0c288a30d8a287c18385230caa215c34985450616212a0c2c885155d026e3c381851aee2652015c07b173e1f2c442855515ca365401588850f0e2b9404d888500f61e1c6c683f702ee09245728905072e091c35d8a1f172610fc2558215129a0d945334247872e164c03d8ae508a222145cf82491b2a15544828627056e010452a87c10e3a0f043908b93199a039409d843b0946107412389051b42032a123c583118e312c04889c3128624f204dcba108ea2122015ca5509fa2e845cf8555110a2b946ca8a5509fa225434486270f5e1e1c15b804108a20fc41d287d708fe11dc2d58b4f11aa287c38e8677081e1d3c12c88c7048e00ac13186ed079a026c0fb43f195ca36342288b9f0aaa22146ca8a5509fa0f041fb8177120a189c1f888850492295457289050c4e221421f8da9129a343449e88e311b61244659826087e30fc43ff860909ea1c744a4819d0d8e231c16144fd933e2e921b2c82d1785092636486ce830b01ec4b5895b000e032e5728aca817b1ef4663407b973e369c7fb8ba11dbe2e6c79887cb1b921cc46ae8dd117ea) (ReplayFast.packedGroup 6 0x2e62172c11d0bdd037644180dc8537172c21a42959a660a52141cb81173109de18a89bc84eb113c66f410982122322137c6c514fd07962fd8b98838b1d945cc41b995c62e620cac513053505a6116816882d7115426841639b3a11fa06fc0df173e201a09dc00307d228645738c6c81bf037c451879c827324142ad8260826f228c35d8634822b0c8409d40df81be2e7c08a861481bf2a2406f85cb0b8e0bc4228880117260394441828f0eca0adc0b58163086201bc21181b9026e04e4141814d0aa206546c1416382c6037c1478883155e173c5cf8b9b120a26ac5cd890515ca220c31387ff04921a2469d86e112fe2d5406e8c7e832b146424b416b82c63b2470a8d431aba19ec328871901be38fc27787651b9237445fa8a8b1aaa328c4c8828f114a200417482771106173c7e585cb182a171c17884c708a23ebc5c980e5173e193c7ae8f9f1b66336c0b58431084604dc09c82831e6215846c18ff704de024c2fe8c9711723b44633855d0e762b6c3ac88871f863ed453c8b111eaa3cfc3898f1b0186117c465416b82c6037c4418aaf15ca173c5cd80f30955045640084e1173d037e0b1880117260bc4441811502d601ec0d485330eca1a0c15b85ed032a0e5c06f419597260bc43ba833112e2165417d80e10db105ae08a888310022e4c072816b07460e84512819508622ac43038682832b05ac1cb8f1b173e268c7e5827705e2058c7648e151a86357433d86510e3220043278b9b1dba24143178443087e26ac57c8dc91ba22fd45458d550e4e1cdc2508e3f05d2328c2fe86c7075a1a2467e416b82d62e4c57280e5083e150421a8cd3022a0a9413b888308a2058c400843100de108c3408137050610744638d831ae609bc34182e5114a177a0b5cb9315ca039420f8acb11963f2c08a820304ee220c178845102c620045cf8b9b13562be40b58f1b0b2a0ba455789c9084a17f44cf8b4508ea30ac5478a17105e20940ab87ff0f6e25ec1eb81e504e905ae22885930f8227243904115822a0e5c5cf89a304ee220c4008683114a05aa0b8c53d038904560b18ae508a22e4c0728b9f083e04540458b9b02e23c6c2c987c113921c820b8ce151a86357433d86510e32058c7648db3023a2a2c6aa8727172604540458b9b0c5e3b7439b84a101ca334c44182f1098e3ebc4008b9f0c9e3d747cf8f310e762b6c3ac81c71c7e1d946518dc90d8e336c0b88615151e2a34424417188a23d74161874f1bb63774049820d1b0504565c980e5083e350c0b18db315ca0bc42288b9f1f9605c45c98541086a220c228880101ca2e7c218806f198e20ac53b84230d0210640ca8115083a0a0c4638c9909fa1f9c42a8915095105c65cd84f708863c6c6e485930f82336c4e48171133e30ac1cf83d710421afa0b8c4510b26272471f817089ef350c0b1811d1726039420f8801173e193c7ae8f310e6213dc7fb47319c2a350c6ae867b0ca21c647648a8b1aaa1c9c5cd8edd1f960bc471f8d988ab70f5c41044a9909606340f74163972612a42ad804b079a31cc0b1455b9726304c5cd8ae5120a12a41b28acb15f22e7c4d1839704ee1f1a254c2f11726114420a80e509522e4c609855b0b9e0a3c4528b9f04ee2e6c48289ab10020ba42fe845f0955156e5c98c13173624142288d7119fe0c8418d880109ee2d32254c51d00a6197c14c81750b2a0cfc5c58497009a13b222fcb9f0e620fdc3c3868914aa0edc41884a9132905ae5cf888315ca1d2a06fc3a308a2143c5f585330d5605ac0c3855b0ac612c406f845e8f8f220c572874b87ee15543448a551062278a2efc8210bbd1aae287877317d5109670a8d431aba19ec3288719173618bc26384511f5e3fdc400864f1eba3e7c3f6859513923cc42128dc90fce22843f886aa875b3fdc7ae8f3107591c8644186270d12284c3ff89c313b225fc6cb41719d923b745cd862f1aba047448f873715163d7439087ef0fee21cc4e18a12813f027c0b8454b9702083a27bcb9f11961386398874a873f220c313854a843f087c650432d89c22fea188ca5f147d0bc65cf84f7087220045ae82f1182a147c5c98add0f9a1cc4061857515910bc6442880114b62e7c21c82f102a61f344878b7685e322144008a5b173e10e43e6831108721f341cb8add110a200452d839f12360bc44388321063635ea188cb9b065a331a141c2830a7a0c440c084b48e8f128439e432d89ee2e7c19688010e6215d44878add159110967648edd1ba232845458165084a0e343638be513223cfc68287468f8310ec5328ccc8cef3b2433b46fd99b633d46e44669974e219c67544f7800e2e7c2e984f70cd1174e5d08b631a7d13de27b87cd173d13de5cd890509ee2e7c5cd838715ba0bc227bcb9b0f821df44418b9f11c210441cb85d316ae266c52184f70fea1bf23e0cb790f851bf66a28aef175e15d455988ba8cd32e4c451880111061a0a0c9c19310f21ffa178c66918721bf417847bd88c60e0c341476f96be21623aacb930daa0b323a7cfaf1d92131c7fb8f9f192e22e47688aa71e4a3d047aa8b1114f23ed47e189970ae612147d18ab71ea23cc479d474b943a19f41654743914a201231ac6350e863452398c88514b200ac0ac4721992e19146518721151222e2390cb9b0c5e3b745f28d051fee3b4455386090c9e3cc41d6459d8282))))) (q (q (q (ReplayFast.packedGroup 6 0x3b244c884a11c12387426382350f9614c43338ba108ae16547cf8dc71eba0ca45cf8f310c9e1cec56d82c507460e8451a8db30dda0b5c5fc8ed30db61c4c79288971e762c4455c84fd1f46122c4ab848506a50b162bf880d003501e61098b9705021f2c7988b9f0c9e3c6c2608d43172638543a08d2d0bea3804073874b11fa12a41c68e091b8e08d45d0859508ae25d429a83930cce38fc6b1873309421cec5cc8275062e131c7cf8f5d15b63ebc3ac8363074a01e46d982d71da62b6444b8b11181a3f0c1a984851f462ae479d8f25116636043dc8b95058a29f446d87b686c71e3c38f42178c4e29144448363121e2b9449941bd957a1eba088cbf9042e1bb2040ced1022101e60ba81bd07ce1e8404080788617222465d830b1459044676f8ee702210a060dc8b96846b2e643ca8235172e32242964235973e2e5c3ca8fcb1f3e3804696874b1c1217d407388fd09523c6c327837304261e545cf8a891c2a2e5c7988ba108a2131c7d78b5d14aa193c78d88a10b2a3f2c7cf87cb1eba15c42bf87351556286c1d0836f1d92222411a8afd1dbe0a046a1869b0d76157c62f87230e4a260c43b42819a5a17d470080e70e9623f425487271c1238743e5874113222f9425083471c7e1efa11ac571172e2e7c3ca8ba10b2a22242288a1b155629544508a930502350c34d86bb0e5e157c62f82610e4a08d2140cb971eba15c43e58b9f0f2a2e845ae87350b2a15fc1d0836f1d92222457286671a5a17d470080e70e9623f425487271c122a2470a8e1d1e62131c7d7864f1e363f2c7cf8dc70e82264425083470e260a0471f8216850336cc3768c2505010dce5c984db0fa63b7c2638a891eba3cc470a8e1d09f63ebc1a7838d1a7212841a381631c7e2fe21b7c451143610c452a8595062a0cfc1fb855515ca189c4448177184a1ebc6008717061e129424f83fd054619ac5dc8b7504ce275c5eb87b7127a262c5c3433f862a16c422884310b2a05d432f841318021c5c19f84a5093e0dbc0318045197a0dca2b8cf5d1c0234b43a58e090f2a2e7c5448e151c3a2e5c7988ba108a2131c7d787cb0862193c78d88a11f963e7c2fa80e711fa12a440b8231045a341c71f88c5071a15c4764899109420d1c3898bf911121bb43a88d43042d15c640b85950ae20fdc4448177124e1c5c1fe45718b2a05d43c6871719c913062b88ba0889b169c764437392ea300450c84c110862a6c2da837308991efe66b8a5709ce00645f48bc48f2b06e45cb471786920d3424846ed9b8e1f1c5cb44fb9a5a1bb2246c28311122b9407c847509f6127454c86c50f7e3292088ce011a5a3274088848d0e2e17a40a08d908b4f169c3ca455d9a0a15741bc89ec85af3804696835b192a0b5a3e5c5a517311f0662882608b4b2e6c2d28b97173e1d265ae8cf515fa30c210bce011a5a1d2c7048e151c3a371c10b8b968e833804696874b1c1238742fa80e711fa34441a783370e2d1bb65c98d410e921c5a2d2cb9f0f821f442d28a55172e2e6c67a89050ffa1bb44508b5d11121cfc3a0862711aa1a4c2418bb08ddb2e842e7845709fd1ac631888728b4b2e6c3e08ba1173e1f442e78f31172e136c22b864f0b2a3e7c76e8e011a5a1d2c70485f501ce23f42548dc712363d745bc84c709fe25d478d8e150a6a38747d785a50f822e843e885cf08ae2e5c28685951806322435845a59b66199c5ca87b906b61f2c64a838d0a32128439d8adb0eb21bb423f8897162230347e18353090a3e8c55c8f3b1e4a160c52a890515ca189c3ce88d10e5e1692376ce3f17f11ac65d086ed0afe127c5e586b08fa32e6c5cb84428f9734446b0834e8f8f36cc3338d36821323a408447318e623c923e0c1b9172d1ee65cb8afd0c61085e10b8393178a0cde19b8cac8a6b14340a0858d1a6a14d23dbca550c4e2b944828cbb0f3b0f5c6038260861f0f0442242d785ae046c18744d9859613623bbc8e115de284a3a0c90512fa22da39fcae5142504565d0811519a91a4635d88a90d210a061408cad140d1a4634887410e7d04965cb8b9b024a2e4a3b2c5e9069518fe2d0844284df18fc137475b872e17423a7c58d17d10c3e7008705195a0c3a10bce151c3a2f1410b8d628e9717d4626474595ca2b22004cb6100111cc62c186768c7b0fcc19c43c59bb63774049863d041a0f12390c8b1115d1c663238d088bdf17bc1ac470f9f9617ca386c0df17311b8620a882a86a715cc1a946bf920a23ba1a9c43506a519ee3178a22879718bc68243c5878a0f2c5d5438f8ebe0e3a338c94d127900b60168ae90bf918d645287b88c2b182444985519f3e3ebc26385508307164c0c140458a3a0112303c2b70d0517ee5c980e51ad1056e3c0815b04bd17de235845113fd17be42d8d088bbf109419c455b9e4a13da1a9c42506a513de2708f3b15b613dc2ad421f823a216c10f455b8eb22c4463c43f18d92266206fc21301bd0d1e39d889715b60fc2016c02d0eee0d1c5d3455189fa31e228ccedd173618bc39b451391d225b21c7cf51071d122e2458fb689fb29e43ad44f79e823d5a270cf3f0e89134633d8718895319ec387400b80161c3a22fc70d0e1d11567fa85f687e73fd41f944479fee17da21acff7088d10967fb83f287d31a2c338423397aa08ca1d6cd9b17410e7e6a98ba085d3200417442f197e2) (q (ReplayFast.packedGroup 6 0x3cc4101817508a216547e58d43098e18bc7cf84e314261afc2668d3b0a82238c4a78a7d053632a42498b0d1dba2f140a48be50cee0e4c682867b192a03bc27b407d914233d403e4187806a01844828b990aaa189c4448ae501f234ec5ba80f30955032e06583750a95056e22684aa828701845cc8035095628741a7406180f2050c0a2862717322954444803b02862e842ca844f172600d403c8a89120a0fdc2aa873f15ca0d8c0bb830511c6235413486a3090606743628a1f0922124c2768bb1095a13c4030821107e905165d08bb7089e173c3ba86ab06620ccc1d18b4c82872e7c5cc8079006a050c287844f1726051465b899f16ba27fc26c8939157e23ec1d84145835214cc2278595176e173c3ba86ab0f560e8c05c81b90db225dc2f6414394aa2e6401a8627111224142aa86bf099a2b946708305047603cc351819d15a6251c4a0846482831aec451865c824f2074367407782a6240c1fc406b9a862e4c69685f51c02039c47e8cf706a6087c27a8c82806b00d45cc86bb069d00d601a8077174216542288975173601e45c9806b02ea14742e482fb0ad6012c218866b0af21e342dc406b80ee2e842288079006a2e6c5cc8e3f17262e7c3278d430b2a25d41bc8edf1a5a17d470080e71b66001c1ac8fcb11fa235c651873715120c542858277086238543e28be9062e0504676834b1a0a1c144ed8ed30c12084c7ae806a80ef2e7c531899f173201e401a897700ee2e6c5c984310a1616542288975042e0e4203bcb99069e28744ff4035973200d435d834e80d73e7c39e8adb0aa22c447988896806b2e7c5cc80350d8a0d3a01ac03500f22e8403582fb030e069c5c98b99173611445be8c9b02b601bc218853d053619ac51283cd169a171c03b8b5d056e2a644088bd714aa2ad446a89ba80ef2e4c0ba8595024e0bf403b8145028623cc0dd8c8c830f01e4035815b173200d45cd8ba108a22d7417d8b9316fa19ac29e829b00f616542cb800d04620e8c143857d169a171c0c38c870332204452c87cf15ca33220cccb9916ba29546438a3b10222354690418783fe2e6c037853d0bda07cc15584af094e2db415d851b15ca054c0e4415b973200d403c8b9b174211440358b5d05f62e4c5be866b0a7a10c403781750b2a29540ad84ed02a2125c28d88e3037e2e6c5cc853d03f6321c4088d2082b72e4c21885d70b720adc40b8a9882a313b40c3825e80fb096455a878b15e101ae52a862715ca0dcc0358b9907ee222435d83e709a6228c2648913033101ae5cc8b9b00f222243138ae50f5e0dcc29e8b9300de10c41a786c5054603cc55a8a3b036a181c211836b1922175c1048662806b00d40d78b98806b01e401a815b173e2e6c29e8b99172601bc0ff843116fa05d44cf8151034a28944bb812705fa06e440a85f716c601dc03e806b16b20f7c12682bb037607e20d2cb9b0a7a07c20adc079006a2e7c5cd8b99172610c45be806f02ea14f44cf815102b628944bb85d7024e20542fb8b6309da01dc03e83df092e06ec126415b973614f45cc8b9300de2df40a8899f12ee2e6c5c9843100de05d429e85d709da056c69383b5102a17dc1ef8492830f349c28d41518cd625dc24540359732295431388890dca15545728373006a1aec0148150806b2e6444486271736001c57287af056614f45c9806f12ee2df4218848d05fa082411a8211006a061c0d242098302082211ac0850712097c11a84cd8c4e20620d7c8a314e106965728889173601945c984310cd6162c035836b065206d423a8a8f14e9061e1338187035e069423a82b3143e303c0f741f180ca25dc0dc81f0897b2e6c677825e891b0a8c1a7448b830e06e40f6448589da12f412f4389973602141c4444d943a0d3a1c8cb9b172601bc1c8808516350e261c4825e88270c540258c4e87df2f145028e011ac62f14468840e84a709e412943e791121aec6858c4686e724341f7436395ca315c67043538bea380407388fd19ee1d3c10f434f91122aba19bce011a8604747048e151c3a34b42fa80e711fa2e4c688834f066e0d2a18bce011a8604747048e1d172634b418b8bc517f200145f4858d0695082610481ee862f04747048d2d1c3a2f145fc84f50ec90b1653e8bc481071e4409780870106092a11ac1531921085e40a82a30939044607384a8810301043774079973e2e5c2668d43172608d471f8b97098e01e47e58a891c2a04447988faf0c9e085c1098f5d0102110a10bcb971732321c409881117ae22843e58b93086208d45d0821711122b9446582131e360d44151871b01e5085e69685f51c02039c3a588fd1c7e328c46b873309423f2c6a18b93046a3e7c6e38b971b66199c221821305ae3b7c7ae821680f308d45d085cf00f10ace5cc848c850320544508a98846b06e45cb40819a5a17d470080e70e96235c47e8ca31a723b7c6a18b931f3e1f2c0888ced0aba1cec56d85511622225c0b18081089a3c6a040cd43172638543a08edf17ca0444040421793b6058c2ad408181021922088ce011a5a1d2c7048e151c3a044203cc079046a1f2c5cb821703722e5a10bcb9911420c642968817056501e65cb807911622e6435d888906a101e61408079046a2e845cc8217050213045cb8b991142222471f8f1b1a5a17d470080e70e9623f42548d43172638543a0838d00f2) (ReplayFast.packedGroup 6 0xa45cc891915ba238452a84f3005e2d942d98735035e137437187030d9d01965cf802f0b6600a40198b9900b61cd452a88e11506151c0d78b41197e19fc4f38a0f00ca0a44036890d12262f5c26e8b690eda2a645b089a5113a188c1688ae080db200c56e893f1a0617446c3806b97962752032c1af0d162e4c35d8065121a244c26e88bf11e501965c986bb197e29544708b4113ce06bc33f8add1872187438186f508a2049c21382f713ea27bc5bf855680b71d6c017c0291732016c0358b9f00522e6402d806514aa238456e8b5d030e1fb41d28cbb01b6016c52a802911c22e64019806500f21fb41d28cbb07420e8c5ae8add014a0bec29e83cd144a2314131806d0156299c3a683e5005e274c17b8cd1084d029603c8b931732016c0148b5d030e228c35d8065172e17c43f683a5014a1f0a035cb9b173e2b744708b65120a29545ae891904b2334446e8cbb00d60e944cf8d7c81b7308c5b28cd10ecd02ae52a88e119762e4c45186bb16ba2b744868bd7156a334462980ef0fae1a2c47940a594aa238465d86b916ba228c35d890d17ae2ad46688c5318b60c3c0ce87d680f300a40198b9900b601940528b9f0e922e5c3f683a100f1029601480331732016c03280a516fa01e45cf40a5973e2e64014803300ca2d740c380a517322e5c4868913156a321a052c93f08c214c419487ed07460e8451a407985f62b7403c8c390fda18ac1d183cd118a28942c7407996ba19ac037843114aa23840a9890f17ae313c5f98cd1034e163c65d862b13a62b82032c81518362e7a02dc0650a5a00a456e8d2b005214b4032805b006600a45cc806500f22e4c4868913180901e629681b9172e0bec1cb8b7d0cd6107c02d4065973214b440a839700522b740198585118e2e7c0328b9b120a01e40198b9900ca16940d4853305f614b45cf80291736061424383970b0a16b42d888c7032a20542cc8add01560cc43b9866b014a0e6422c824f083a25dc5b589e103ee063408f884b17fe21944348a5d0ff102ae0198b9900ca1dd42d240799726050435d869b14de04dc45182ef10d619cc37d87f880cb11845cf83970b0a16b42d881950a5a1664298832900ca06e42964065972e0bec0d48065015606145ec80790e2a06ca055cb97065210c40a78b7d148e12bc67480db034901965cb81a90632231c40a8b9314960fb413988a305de318414e807900ca07f414481dd04aa093c2a7816f0156192a035ca1100d506ce155846e834b06945cb406580ca2e5a0d7ccbf1831069629b806f0a5e0ad44f0419d82ee2f4a0c3ca55150a2a1c12c815d97ae23b2032c1ff00ca07ca077c11b02ba153a03cc32906d2135c123403380522e641fb8771006501ae34289dc806b1dc44244029973e061c5cc8889102e068c0148ba1030e2e6403c8061006a08c41168a011112205c5c9806b0b9e30542e385690d061d4c54e889b095604445cc895d14aa24140ce89ab080210b45cc8ae5120a150431388890aaa0fdc07c817703a20c2407789950f06083410a82b9127a25fc3fd406b830e205c4ae806a83471aec369411180961e32035c02900c22e4c08a864f1e363d7403c8ba1030e3cc4263822b1c2a01ac69685f51c02044471f8ca3071a08c41168a0117323e7c0d18365074205547e5866b1b660c5c39984a11f5e0d1c23f8431033a0ff20d1c0291742061c5cc8061172608c41168a0117b20676228859506921c5c62185e0830f2e7c0c3819997321aec1a74187830e3c6c3278029174201e40308199173200d41a78a891c2a01ac69685f51c02044471f8ca3071a084c7ae85cf1f9630546a18b930b2a11442be8f311f3e110c6e485ef1c1238740d184510b2a0c5419f843107ee06744f441a39dba1464250873b15b61544588889702c60c5c1f78bc51b660e4c502858d008906760bb8716830f01840148ba1033238fc03c8035151238542d38db3062e2e4c1098b99069e0a8c4aa8edd00d6328c676859508a215f4798864f1eba173c7e586c1030e1b147cf8d2d0bea3804088838d0a320f2c39d8adb0aa22c4444b867b0b06350c46386270c7e29544828ae507ee15546e481d108fa0b5c50f87f7043627f43ce419980f200d40308029151238540358d4317262e842ca84510afa3cc40c384c71f3e34b42fa8e01022214b43f68f1b06ca0e941d08b9902aa193c7e5891b16ba36cc7ae83371c7e0e3418b873309423ebc1a3847f15b20dbc769862714aa0fdc2aa8dc903a20b5c18587f7120a2b943ce418780522e8401a81870b9e12aa0c3c03500c200a403c8ba10fda0d94255415585f60a9a0a4c3d90bf9050e5cf8a6f1366144a014cb9f1732267c2fb8143006a01845cc802914aa14740ba881516ba2d8c1ef849111c624143138ae509c619c4107414380f201840148b99070e2e7c4cf881513fe2874367888880532e6401a81490c4e2e6403080350a1a113c1418a55173e267c48283f70aaa2b9465b81770bfe00a43628a1d09ba26a424888e30d3a1eda014cae5120a29544448627034600a40a14149895628744448aae828706cc0aa879c81df165414d8843180101860308b9911462e6444486bb06a101865728143173201845cf8a891c2a380403c8d2d0bea00d448285211b9217bc7048e1d1f5e246c7ae81111d922e4c0c38ba11c7e13bc0358ca31322))) (q (q (ReplayFast.packedGroup 6 0x5145cb40dd805e2e64019819d034a02145cd8905110a205c3138ae513560924341868916aa03720d2cb99034a229444d8085173600cc5cf819d15ca138c0b78a6b1426225435f83c1138625044a384890d2628220d2c033173200bc44288170d0506760ca85cf033a00bc40b8c86833b06745cc8033007506760ca8b97005e1eac3ba4195973e2e6401985d2818b2e844828ae50e8a11d450e8a8f0cfa1e5c01580c482df2414266416795ca29aa0a7c35b05c9051e13482e0810b00cc042803b173102160a3802f04562e640178033110a2e7c28f814f05462e4c2188084829f205c3674147973e2e844cf8033173222140178817163228743374137855a2dcc22d40799a8634b41c98078824f111c2f985de81df3b9c6178c7c806700cc644802e80cb1e2c231403380662e5c0178b990052205c0778b9b0a7a2954093806f00c9049e0178b99102e2e4c35d86d311110196313812706ce2a1c03280a481df00a40198add005e205c48280ef024f19544ca403380662e6c0148776806b029450f4033972e2e64003402f973e00bc5d080350066049c5cd8137175a1e6a09bc02f17422e64019880b110a2e5c09b8035024e2e6c2554127805e2e840dc802f173200d4093803282832e844058b450d1228e469f899f0cea285c1658a1d13ee1fa2093cb971742202c4428b85172610c4037813717422e5c5c28b93024e2d8c40588850cea181c6d486810cc2107429f81ed031a09c44258901104600ac52c88371b4a354a09bca1d151e2a3433e825914b200ac43d4127901622143c38ae508ea36a450f81270f2e26d46cf412790161e1c3cb8bd70056083a019c033005e06e45d0403380662e6c01a802f174200a456e8d2a80672e7c0178ba1173220545cb803500522a0c56e80331ade24941cf8675159e14fc093806f12ee02940f6818d15521aa2093cbbd172502963b883f680c32e7c0308ba11016221422540618c4e2e844058885143a241457289eb01f219d41248af315f2081c3014035805e2e6401a806117422e7c4cf8b630ec500d65cc8035005e0a045d04035973e2e5c5cc802f0a66029401a8127173e2e640178136824f2e6c0378ba1102a2a0c6b78126826f2e845b1881515de22243138547150624144f5874314061a841248af311362c1a093ca8300c900d65cf8b99005e2e8440a8a831ade222401a83f6814b2e4c5cc86bb111200bc5d088150da500ee313888514aa28e401d80a4823f11442d983d5146d03163d1825880b709643858b7a805f016c0178b99173e01b651c8b5d1499016e0178b05018a30541b08b9f0c9e2e5c5cc80c50b9e016c2aa820304d600bc0368b9b023e049c7ae8edd0c5e38fc7648d2d0bea37242f78a8b095213bc39b8fcb1aaa1dec28f8ca31f3e2e4c6a18be51a0a04dc78d85930b3a0e4c7988c970e7622e456d8ed10cee185202dc05b018a30546198b9f005e1f3478d864f173203142e78b97023e01b45cd81271eba34b42fa8dc90bde2a2c7e58e3f182a289c65186c71f3e3b745cd862f1c7e3b2469685f5172e37242f78a8b095213bc39b84a10e7a2b6c2a88b111e62225a093c1e507e1016e0368b9b0c5e3b740628e3f1d9234b42fa8b971b9217bc54584a909de1cdc0178d5519462f94682851f1a862e642e7811f120a3f2c5cf864f024e016c5ae8f5d1f3e02941018f310e762b6c2a88b11112e288c33b88b9192e0e4c69d85e8826f3e7c363873d15b615445888f31112d047e44286c514b200ac1a840ef950e2b2202dca3900b503160368b9b120a047c5cc802f173e031426087e6818b047c0628b9f00da051c08f8b99005e03142d08a3914aa1a2422b8b9f110a01b45cd88a1026e03145cc80ef173d04de09b862302ce050438841478b422954017868908ae2e6c2d983d507722d241e4897f0c6e2bf446141418f162a0209bc3c101560edc69e86390b563072093c6c90441047e5cc8b9f018a2e5c077cb5d005e28e40a280a4818b2e7c0178b9900da2e6c48280ef15fa1ff456380c481df34b42fa8b971b9217bc54584a91e623f2c5cf8b9900da2e6c3178edd005e3b247d78451098e305c78d87cd0c9e246c7cf8f5d1c7e13bc39b84a1068e1b1c6518d550b661122062cc1717361fb41d284ff01571a2452a8b490fce18e45ae847711aa32d2036c02f14aa2e644428a39018a2e6401780ab00da22140dc880b0522273c5c940c58c4e00ec05240ab951201b2052c6270f0e2b941b9825880db00bc0368b99110a20040038b9711421a0a036c02f173222145578b9f17322d7401782a300da00bc28f8b9308622e7c042cb05172e14f428f8b9300de2e644008885112a29543448627053e2b94147860705d2108c0a388a5070618a40f6876f030211ec11a406d95ca03cc0364079964e17a2036c78715ca339a02dc90516ba0c0a019c913159100be0148add005e173c0198b9b0bb22e640148a85150e287c1a74033973200a40198a85150e287c1a74033805e173c0148085172e00a401785cf010a01e402d8033172601bc218853d05f62e645be866b014a054c486891319220dac55a806c814b00bc2e7802915ba2b22042cb99127e321c0628ca680f32b742ec406d95320adc04281ed04860bf2032cb9911121ef44ca405b805e173c0148add159224344898bbc805f2e7c02d80651736) (ReplayFast.packedGroup 6 0x454364803b0b3215fc40b849c805701b45828093172e00ec022802f04262de40308b9900da20041478b9f00f200ac1a786c109be0ba401b806d110a22543c384ab07ee016c01683b7042a20c41e1409397362e64022803b005e0e5c2068431062a27a41a740859bb63774049820d18ed01e602285a7005d01b6014803b008a00bc1cb85cf081a2e640308b9b08620c544f4834e80c32e641a7815f0c150116042804500fa2e7a022c0451731015e4cd8bf2808b01845cf808510022f1c5ae802f008a2e6c18a843111221a24054803b074a26745f9880d059e015c335861b12b101860308b9f010a02ac0368801178e02a404e4061972e2e7c0558085015213043f3806080db1dec306806d0c42267403c40ab973200bc04280c1172e01145cd80ab062a10c405488011142221449388d900762fcc05983fd0692310a059c6890166114a060c03b015202ac017804517362df417d841281672d5c1d940ab810a20045e34085815600a40548b9f005e01145cd8b99190e2044218831501822e640558c87102200a4054802f008a00ec04280b3069e195450f40c18bc60d3c56f88890d8a0a8c45683b711b226941e081310dc62aa43d640b397360c542308531187606b45e581ab17b2313c17a898d067a2e1a042c04517322e7c05588a1037202a449086c9111a0d440178b9b007602cc2308c3b035a2f2c04240b3911e22044cd8a45007632240148c69152204c434588f281572e5c0228b9b00de14f4054802f17320d3c10982a308620c54157834507f902a601d8045173600bc5cc80c1160a353c4008885172e14f4037850b08620c5460a836b015200ec060802f008a2c1460a80c5015502a61a786071b5227a41c8833d0682060410481ef016602a42478adf186d03165cc8801178d030601d8b990052030464388110b9e0d3c32a8a1e818301140178b9b172e01bc01d8b9908620c5460a836b069e0d144f440ab97362e5c0378431062a0dac5be82fb068a07d2028c96700a101160228b98813b00a401d802f013a02ac1d2855500c102ae017803b0052165422887bb0f1e08c41208a010e2e2f6204ec451009605541d6406580ca0962036c8010d1222245ab877d106a1dec56f8b5d12222bfc4e3857504b20aa41e0846311be277441c86eb0b21019e44486bb0baa2ad43694045973e2d744448045197e205404d8b63005228cc526858900da03740ac4045807602ac2ca8451005200bc5828b97008a3f2c2e783230a1a0d945a680670585011671f8b9f123602ac5448d2d0bea00a45828b971b9217bc5458d7f1946200454c802b056e0af41a78b851a8622246d4802f007611442ca8975098e3e7c7ae8b5d0c9e3cc478d8faf01962a2469685f5172e37242f78a8b1afe328c6a1803b0b2a11440148889005e305406088b9018a36cc088857d172e165422882fb009617240ba82571802027424f84a71ace0112060c03b182a172c2e384511f3e00bc39984a10e762b6c2a88b11112e11fc21883150846175c4f48d8f069a0302065c0cb074a05546d980c511721ccc250834708fe175c09d87870aaa016c46a87b681972a2469685f50bde2a2c6bf8ca3098e00a47cf8f5d00763ebc01786010fda10c40888edd0a3236cc25080c501960d1a06ec02b172d032e45c8162818b34b40a740c186922f9a055cb9f12322b7c48d8b5d111200ec017834f0d8a0a8c50f85750c7628ec55a8cd10ee2118c2e7831f172e2a6441c883f070e210443387ad07821b8c36e8c59168e2fcc21d8c5c813732fc5418b41149d02162288b4d05860b642ed84a5187d01f65cc8b5d110a200452680fd0206212203cc3c116ae2ca44fc8c7e80db221450e8c7480c322443448a550f0e03e45a4830b00c20982033c0c10bb501860bd8190807700ec0148b99173e2e845a0899f127101562a18b2e80772e645d0880b0076287424e403b97422e644058b9f0cea2d12019c7df0fc61992017c02f007608ac019403794da18d2019c085173e2e6401780370066205c0308b9b19ea2e8448285cd175a22ac02a86751676203c4748b390c06122453084f880c302145cd8b99005e2e5c01b80610aaa00ec0c58ba1102e00cc4428137120a032a030cb99005e00cc01d8ba1173e10e40a080370aaa2c4c114806717262f8202ac8850cde1b043b54037805e00ec115802f102e321c5cb8037173e2e640428b9b006600bc40b80c4806f00bc40b8b99006602145cd8061172e14cc0198b9f173210e4227802f102e00ec4428137031602145cd8141120a143c0d4805503da00dc020814707ae230c55e809b177d0186030849c80772e7c01980dd0f9a3e7c5cc864f1e3606543288d2d0bea38542688085173600bc764806d12363d7401d87e7098e2e5c6e48faf0bde2a2c6bf81650e4e264436384a10e7a2b6c3ac8079173e00cc5cc803b0fce051203ccfcb024e3f0c6068b111e62225a01dc085173e00cc06e8b99147200ec5cd890516ba1ff405583c1076e267431c807d104e307201dcb9f006603743e684c71f5e06747e58b99010a2e6c48d8f5d00da00ec4828f9f0c9e295478d81950ca234b42fa8e1509a200bc7648b971b92080c2f78a8b1afe059439389910d8e128439e8adb0eb2049c7e18c0d162232147928677080e2b9438e8078833b00cc5828145973e00cc5cc803b00da)) (q (ReplayFast.packedGroup 6 0x47a035cb9900520ca423085cf00f2143c03580b682132e6436884dd10da2c7c59285cf00aa0ca4115859508c216cc4788029000e2e5c06482a3179a26dc5cf8531021209a413e82c1024a23944b78ba6824b2e6436888d309b904260e38b9f065206ac08488d305ee239425f8b35087610bc4858b8f029d048602a8b93081103265cc8889088901ee0e0821c80ab2e6403d8029172e2e6c06480e505462e4c4548429172e2e643208afd142a184c37487a5164a207c02a40c980f603245c98b99172e2e6c090881d03e904865cd807b172e03245c9864117322e7c5378d77115204843668907024904865c98b99173629bc6bb86cd0d2e0962064c121173200a42e7818b0192334c216840b07460ff43b98d7704ce287a064c07b00522e645cb85b704562e6c2d984610b9e078413d827904fe165447881c712e61a341d18b891086149457e84bf097206340c4825d04b62c3c3b982570a0a00c425183bb0192121c24c41e180f600a40ee8b97045616545cc84610b66173c47883a30d1a016412b826303c2228454c418b80f603fc5cb412180f62e5c07680ff9732228407f407b8b9e01ec0088017040101ee5db85cf00f60034100407b81be00a4115818b0a6616cc23085cf07561dcc12b850500f6248c54b81210b2a11e2141c029001a004c07483d0850316fc2b64135826a2e4a103ca41040d06ce230850d0a4505a65cb816914f606340d942479112332a113cb9305de1712112ca0d0bc907866bb84dc80b3089c02c41ad8b2a27220c2c761074d04d609a8a2e825b3c6c327838e81db1b245cc40bb82420a646358a30810704b4276407980f22e5c40a8be280ff06b407589be80f301e45cf407b81d6017203cc99b00f62e842e780290d920bec230890f00fe03944b8803b079a0b0c2d6807914d21af203cca4913f628f45cd843b065201bc12384050a1201e203fcb9314d228f4521407b805201ec5c980e5102a07f406f8299013605d428783df03c206145cd843100de020c36c407b80fe20544518c6103fa26b401483df0176264c03d890f1736290c11240bb81be0a64287817503c2113c36a8277051a10ac039407f817601fc1158185174102ee014807f04562e8444f80ba80ff03b40148299050205d4287878103c201fa076c02901be27ca05dcb9b0a6e2e4c2fd80e50b3601bc15680bb01d90a065cc8a891a8e2e6c0c28b9e84ef143c0ba8829119d059e1868cf709ea23440b34273887609c65cf869b07822c2a12ac653049616ac40b8678849f1b2c35282f7118e13b42288042849b32441dd424997262e7c34d8687156a0faa122c7ff07b624c2121cbd7047509060868d1a84771fcc1c541db882a076a11ac8e91a95076e5378a9f165501d65cf869b0cae01d4352415b972e1de43ee88bb03b6056a092cb9717362bf4092423394a61b2a114c0071731087e5cb878910a2078c377421791522e6210acc2b1255084645b811b152a098455e8630841f231c5b18734841b2e5c39a88c7114225f43584209973e25e44a5894512a2105c50885c2840f351c0e74203858a24a20ffc273096d037e06f802883fb2d8c5cf40e381c60df414941fb823a2e5c6e3866702c907e65cc88a1066907de07388fd19ee24bc68441b189ea234445b405d866606c402e41f59732184c3ab878483e7134425486511c02039a05ac0e5171502862ca80a0816302c405a41f18e1a07145cb40d39806034c60f40df81be2e620f7ca550f8106be22b87ba82633034098411f8b9e047c57281ae837f058c6138cd6815302ac4f880a8826f371c0df8b96826304c447f813683db0ac416441eb972e2bf448c85c083a304c409bc13703a107966788f311e7507765cc80df160a2e5a0e8c4250671072664980c118e2323a0e1c43b14ca24b20a7c96f174d032e183814f02c2032a0dfcdb31ad906ee5cb87e1187906ce3f286e680a325a402841af8c4a1f8443181a882cb336c0b241ab8d860d5a0d4c6251775069e5ef8dc7172e36cc3338cdb0d59009e01386fe834b3b74676815e833b2f144c48164832b0c3400541919696002a0bfc13b16950596576824518f62fe20b0c8970c9d051658883a90289057e5cd862f0155055676e8b9b19260552065cadb1622032a0adc4d5172d050618380c515b61d643278140818317e40e1409381262ecc06040cb981a13f406541599dba1cc2065c0cb024e18f20aac62f060d01962ba8064826f3f0409b414f9e6203020a3ca891afd019655a8064805300a45c98b990d7601b20a2c4950eba037419c8425098e049a0a0c89701ba2c4419c8c0d024e109200ac011002a32ba09dcbdf1aba05fa09bcfc50ae504c67e18434824f3f0c38741119f4a3ec207cced318cd03767e5844681973f2c22a40c59a0a1382060c73909c102ce25084e08157341439d40a98e721cea04ecd050e79024e39c873c8103325c322407d856e07ac0404079883208ca036c34f1731016e4508b98808b1c845c9400994e6002201dc53b053500ae46b8518805300bc01d8045005200ac1098431160500ae0158213005e00ec0228b7917362e640ad403795f61a7a014c02b173220540148b9b1732011401d802f005615bc2068431062a27a424e402980562e7c03e803b005600a42e781608057011401d8397005500b63d084ca80572e64022802f0056) (ReplayFast.packedGroup 6 0xc320eec1dd005107861f980090849020e0048082816f002405b41d984e22e82098c009026107460fe8ba0839f00240e84145801205120a3c009028d037600480dc822b002408a41cd801232620e1c0091af50706004857e8373002435941b794e22e820d7c0090fd906ae0048b4c8317345c5d04189801214b20c0c009050d05b60048a8882d700245e4415b8eae2e820a9c0091629053e004839c829321bc5d04143943a2e82095c0090585049600485ba824300242be411f96b62e82084cb631741041e5468ba081ff2cdc5d040d1967a2e8205dc0090af502e65478ba0808b2e640038b97118e2e4c62a869b017203b43aa80450082024417b85488173001c5cb8b9318aa1a6c451882b0806024415182f705ba1fac0208548816f06bc5d0408f972e36cc71f8b9903f61a446a140839742023c0418365172d023e5d085cf04260a0c18f841507f603ac22e40839742023c2ca8082811f115c5d0408397362e842e7857b173e01c457e8b9b17420e942e78b9906ca0832038ca6f00e2070a03dc0b7173d00ce5c9868f00f62132004c009151e2a34592899480130024019890515ca2b22021c1811822020c12f4033973e2e6c0478b99102a00a401984c50986026c54c403388a22e6c047853d173200cc40a80290176023c5cd806f086214f40048ae51732010c43787570e5a2b24189896d133d010e5cd843108a2023c5cc8815005232ac0fe80b91a3e12d402182f301360eec67d8c1081772e4c451886f0eae0d0c0da818d096a12cc2b0856505ee267c62a896c817300245cc802915ca11d440a85610aca217c4658a8f1329023e047800905662e5a04dc2b711462e4c21880e500de3302047c0ff005202845cc8033102a2e6c047800303722e5c3c982fb0a7a01dc46282f516fa2e7c59a8b930f3e09ca047c08f03722e5a047c09b08a203fc01480a117361e4c17d853d00ee0f3446282f5198a2e6401988a301fe05d401485950532205404f825f011e159c2588ac5173d026e07f8b9b00522e4c04d81b9172d026e3c98b7d00ed00ce07f8b9b005208ac0838b930bf610c405c859500660a640ba8ad513e60a9405d825304fe114423484ed0a7214ac249829501a100ce004803305662e5a019c0ff0b2a00a41158c35020e2e4c0728b9b086201bc29e803302a6026a05cca83168202e2083c1091732228c083410997322222083cb99102a1a0a07fc0df03722e5a05ccb9903fa20546c240b79e62193c640409b9726002401480e508a2165451585b30bf604ac09983570a7e2b94565407781420bec12b4059839e385200ac3e90495002600480771732026c00481fd00b201dc5c98b991146205400a80b9179e037c01480e90132107460881d9108e02dc0038b9b136208c41328533197e2e7c6a58143174629bc17b8259000621e426784b30b2a073427687b511322b3200ac05901722f3c5cc8007173632fc03b8b93001220540fe83ab1a462e7c6a58c2b0d360bbc17b88a7002a1afa07acb9316e22e7a05cc0b9173201640038b9b197e01dc5c988a3102a07f42e78d77176e0ef46918a03119a2b9448286a710de21fc0a587570ed227ac5998af3166e12245ce85dd04da2a5205ccb9900b2001c5cd8029197e01dc5c98009114620540fe85cf01d20a0c1d18099083a24140ec8ae5173e08545d18a6f10f102de02c80290b9e032204dc81503fa2e7c4d6807880ef01dc02c8b99000d020e20e813480ef00a405b8457173e084c0048b9b185632fc0728b99102a01640fe85cf007616540e38bb70136032435380f5087629bc5308a6d00ee03d402c8bb7016e020c5cd868d07460f3437f890515ca098c31687ff128e0a2a03bccd300d60f8c68787ab013202e420e852718b2283c03b8ae715d230b424b8149173a319203bc0e500ee2a540ec889b0912189c3ff40f58b9e016401480c9197e2e6c5d78c2b016e04e42aa8b988193037c5db80a11af1026e5cf809b173102de014821300b2173c1b28d7081072e7c5ae8b9880f32e7c5c986d5044d01ae21d8a650c2d01660dc8b96801f003c00883331a4901564508334807b0cbc1e64009973200a402a83290a6216cc23085cf173e04840728431000e2e5c00481dd01da08ac2ca86b5186a03242fd8059079a01a411080328013048402a85cf005202dc34680090aee01ac283802906522ff420c8a5d01ca2f345cc8853000e2e5c2d981ed173e01e4278816b1712313c0348107007901660c4805904fa1212019c24d0255002601480550652173c0908853173201ac353846115ca2ff420c8a5d016e15dc218855901ca2f340038b97173e267c2d981ed00f2020c44c887f01ea002443f86a714ba2e5c5a08a830cb6179c11281b705422a440ad87b0801304245cb8009173228345488033142a1cac07f410982122c7458b86130e5a1ca4352410989d6285c471868b0932094413c884281eb020c44c80550b9e2e7c01483290242214c5cc8007172e01ac05b857717fa297403c84310ab20394103408380aa173c5cf8029065204844298b9908c2001c5cb806b016e15dc5fe8a5d00f214c4572868d086215644cf8c2501062e6402a812100d6001c5cb8217139e04241a8408381062cb448b408397fa10640728bcd086216cc0f685fb0106125c24c816d189e01a40958d2901e901e65cc888305fe)))) (q (q (q (ReplayFast.packedGroup 6 0x6e2019cb93072e173c014800f08222e642cc8077029e231c6af81c1173e205c11887ab11461bdc34d82ef131e0a8c1f0803304c23172008c3970052013c10985cf08c2003c00380110371013e0278213072e00a408480a910e1004616c8b9b08da0c7400b8011082a173c10983cd17b21adc0958b9305ee231c6a5404f842600d401480ad0b320e5c20a82e308a204246c48871080203642e585c700122f9c06b814d1086013c08740a98b9e0182004c5cf00c23cc45cf8e3f0a3a07747008db3058e039c2e585c70b9e00d40148421015a0e5c6c480a902da110c6e48d0911fa328c70a881b11ae3e7c28b82131eba18bc19d8faf098e0424200888901b22abc61781d9178a3254399870501f200246498edd182606645c940a98cce0f145cb403f807e273427940a591320bc2043c22d0462333a042c235173d018e2cc80ae80a71d1c5d980c4808f029409340358426011c6d982c70332350c08e8a8b038a380447e8a0500a600a45c986431eba38fc65188d700c62e6c76f8d3918263b245f2816d1c2a206c5e28f310152021432a803500d9021650280471b6606646a1811d1c02206c5e289291f5e0b1c54588fd19462f94029864304d23e7c56d80c31622225c18385551705018e031804704d2021c0238db3058e06646a1811d1516071470088fd00a638fc65188d7140a05b470a881b178a1ccc7d7802917263cc47ae80a70c86304c20a8edd034a33b40308f9f08862b6c6e480c319b62c4444b847f02aa3c6c38283970306045464a83c7079e0212043c4ab031610fa031c443172d014e444843d03a216f408380b91091011e04381dd008e00a414c80a7191223ca023c0471e3600a40318b9303ba2e7c0298a55010e3cc45cb8dc905f6034429e8793079a03845be82f5131a0c9448288e31a3a22d2068c6431d9238046a18d5d01ce117c71f84ef027623f4651899106ee09a45cd86c7112e3ebc5ae891b1eba2c4432c80c315ba23840c380da81873e7c06e40478052018c5c981dd00a60a640688a55010e03ec20883971716030c316804701c22c8c23382db027a074a068c0e50051021e5cf8807036e00a45cf8b010532018c5c98053087a05d40e889391956029c12a808701a203fc09982b7114a226c5688b9b091205ba031cb9f02f22c04031417983ba05e20d1cced03b505e62ca8029014e05e440b80b59112068a04cc3cd0132095a029c02900a60a6420a80b4840f193c661420196fa0bec12b41ff8e261d1a055cb9f1e6202aa0fccdb3058e04ec68481f91a8507f6183809283f31cbc20741f19aa204220f0c12116ce12ea063cb93173e1a6c2a688a102be02441db821b0491015602a8b98817701346d9405980520a645cf864f1e62165470089531e360ddc56d80c7181a2c4444b87bf19ae206c273801900b1006e3c988c51a320f3430b8b93017620343bf87010035076e49480088017037c6e3800b02fe353c6a140dd898e03720adc30702b502ae055864e83b30bb466d41c581be07145cb41cf98de190c173415381be1e4c64d8952823f2d4c06340cf8986033a07fc0ff023e19e200dc8a30035044608884c7039d03a652a8b5d0c4e167a04cc02901d20262024c5cf005201246b88c1300fe020a0a0cd430df901de00983970b32173c1168152809700a406f804b0b9201da017c245005d032601485cf0191032e5218d748013032c004814082cf37240b341c981be01da033c0671731057e07e8240815302a40af405780ae161c5d041a383462e62041c0830051058617c802882b705845cf4159839205620a4c1f1005102261d2870680c7056c0a44051805e01cc5cf8457173222845ca821104d21a4c5088c59118e14c45728d490ffe18b40ec84c509da076c2d4896700a225a45c986f1031a0eec03187e513a20d5404441db882e0bdc4b08963185212c20eccc59118e08cc61080508163253c10440a3814605a42a98563016106f67cf8ec90c5e24a4647807b098e04c20ddc8fd11ae0e020c5cabb0aaa29aa0adc1d102b505a60ff84ba82132e6401480e51726228c151810906a1049e5ae86d6821322245cc40dd981a031e3ac80dd024e078419c407f845a0f32039c3a50e0d00b60038b97001a22844448350801b00b4006800700b620044088b9f074a2e5c4508415063e0a8c51480ed10da2ff43cc8b930d361b3467c80c7173e001c5c9869b06e22e5c45087dd13062a4c298807f01222af417b87b3057e05dc1428072818f01fc03a890b078225bc43c81bd037501ce2ca807280b7016c0038b97153a21fc44580c7005a2e7c0038b97063e105402d80ed17fa2a74445887f17260a8c1d288a1152601fc5488074818f00b45cf8007172e0c7c20a80ed17fa2e4c15183a5114201fc03a83c1152206ea03fc20f173d016e0038b9711420cd2016c02d087a001c5cb82a303f100b65cf843d063e062c0038b97114210544ff8ac1005a2e4c5fe80ed066900b65498b9f03b606ec0ec400d97322e7c4d1800d018e016c1d1802c80b72e7c23581090c2100365cf89a3001a14445cb805b00a6145418f829900fe0e841e683a31796106c29f816880ff0c7c20a821317fa2e4c1078511172e2e6421e815b0c2500361098415063e0034008807f01d6106c1af83fc82b7056c30841f59b922e5c06f8d4c83db37245cb80df1c02) (ReplayFast.packedGroup 6 0x250c1bd403b8b9e1184013812b118e00345cd8b9f17322284482803b14de26c40af8085156a2c841db82ef0f9221d201dc5cf007a00a45cf8b9b00220034109802719a600243278f1b1e623b74024862f1c7e38540188db3058e07cc76484ef0e6e0ddc01d81dd1c02039c7ae84611f5e350c08e8d7f1036328c363889716220ea40268b9b001a084c01e80490eed01367cf81c7098e06bc27e81310f5601ec29480ef191d011646d8a12804f2e7c5cd800d005200f40188011173600a41098b9f00920e841d1807317322edc57286bf0ee61bfc013855514d6042c1e082690d263594127403d9736136c5cf403181920032011cb9f17261fac0af80850d9900360068083102e2e6445088890d0500461518cf2801b00345cd8776801b0034575873f173500362638f9f03ba2e7c5cd80090c9e3c6c7988edd0c5e38fc7008dc7032a3b24277873706ee3ebc5cc88a11c2a00146d98b95058e07dc65186c7112e0d743ac800d173e00fa006cf5d162204c46228afd120a01ec1e08c8f125207ec0278d4311ce236c4bc82370dbd00165cf8e3f000a077470080111b8e0c34006845701a636cc1638c4d11fa328c2ca8b9b003e008c2728f9f1f5e05ac0d98e15009900162ca800d08ae09dc002400f805200f40454005801a115c0088b971732084c0148329000a003c045843100e60e8c1d088a10a620bcc2618d4909660634180896f14221a4c62c86f9064e025c067400f801e2e645c986bb00222e5c5cc8b931152260c002854e805f3e7c27e8faf026100961518bd503e1003e0128041001e010419484310a623242012c011172e173c0148329042619044ad895117260394697808b0862032c028400f8022371c6d982c7189a064471f8b970cce2a2c6a08cdb0102328c1c68d391dbe003422b85cf042600a4194801f004613947cf8f5d0c86139c0ee85311c0207ec67680ab15b63ebc3ac80251e360e5c007807705a602f2012cedf1e62058c4498edf09ce008c012801f026201ec6478929097a3b22006c5cf005201c45cd8329001a01141d183a111c200bc072843101962e6c2188329173214c41798add19220db4193804106fe035449d84b315861812017c00d11c201c40088b97000a2e645c988a900622b740178045072e01cc002807e805f021c0068add17320044018843b172623840388b9b0652008c012801f0b9e14c4179805f06da0354259818d021200bc326408784c210ec5cd83290046009400f85cf0a62017c648804103ae2b0c08480cb127500be0bd802e80ff045c09181ee806307740b68071173611840088531008a2b7417988e109862e5c5c9869b173222a4039801f000a00a425d84b3118e158c2a9818d018e242c352810100622cfc13082c1040a078c42e8aad0dce2d445484031972e2e4c4548030808b084c2e7802900e22e6c5cc808b1726118429882f3098605a440b81ae8063133c326400d801a173c1098283005210540388b9b105603ac274812b004a008c1d78c1306520112006c0711736084c0148c131726009401183af065200445cb85cf173200c403f853105e60afc239800d059900c62e78071173600941948023075e0bcc2a4803104e901c60088213173200a43bb8071182607aa038c7770022084c00285cf0052020c0478d7101122e640088b970eee020c11588a1102e173c014807104260a0c004800501ca35c404383a115ba02743d08afd134224143fe88f50a021f0204ecbf708c22e6428682df0986126c0bb8246811f2e645cb822b1142205c5c9869b0c82087c3ea404f9732023c5ca8138809b38fc76480111b8e0644277899100123c6c5cb82131eba190c2738edd03ba1b1c5f28e01013a206c56d8f310eb2225c5888edd1d92139c002813100f6323c48287fd040500462308533009a0044198833308c2173c5db83cd035501361ee80cd0c1d00460278edd01be013479884611f5e002478d80291c02084c7ae801f0c86139c01185cf1c7e2e6470a80a91f3e034c0d981c7176e13942ca8db31d920b1c07381f309de1cdc1bb8adb0eb202b479880091e36139c76e8e3f1d920b1c0f984ef0e6e0ddc56d875901be3804073801f17320f3435f8263191633dc65186c7112e2c44098807b191e24a45e2881b023a00446a140ad825602dc16a85b1102e08c462483ab081614a435f8c2f19ee328c3638897162204c403d8c8f1252344c08e80b51a8502a6026891900ce01341098b9300921dda027cb99000d01361148b9a807f03b411040098012189c0198905099a2e640b686bf009a322c2288e1515ca18bc7648faf0b32084c7ae8e3f0882138c0a48dc903da07d44a3894f1282380467b84ef1dba328c39b8be5015600fc4948bc5103604ec6a189b10023004405a404d806600244828b9908a205b470a8ae50d7e18bc7648faf0052084c7ae80351c7e013c26689791302189c53e844109c605245cb8dc903da251c4a789411c0201340fc8cf71dba00ac40d8ca3178a2f9449481fd007f24143178f3102b62c440a283a900f6030c6478b23007e270420b404f973222245c989b10b3232e4008cb99102e2ad409088c7010900265cc8033001200445cb844280132e6418d83210386002418d83210152070a004c5a708a200242198ae502ee091a019c2130b9e0e5c0148411001e00cc5ec833108ae)) (q (ReplayFast.packedGroup 6 0x4e0018b970451003e5cc80331736001a006c003172e2e6400680830426205c0248b93016900365cc80068007173c5cf8003190e205c107400383ba00a45cc8005001a0ca401385cf08c2000c5c980e508622e7c02b800f15ca004c6d98e151a8635740f98e3f1b8e05fc5ef8d7f19460e347d780251e36193c79888a11c0204dc0fd873306ee0054510870501f206fc44b801701fa041408688110f1601940cf8f9f0a8a2e0c263835d1d921d640608f3b19e204c455c812d1eba1c2401f8ede802f00545108e0100522e64002800d0652009c29885cf08c2000c5c980e508622e7c02b800f15ca004c0658d43004a228400b8c130a8a03b4490803710c22f4405f835100aa0c444458b9d07a6203c57a85750dce1bc430c883d00820a0200bcb9f0c9e3cc40128f1b1c7e009c6d981fb1b8e05fc5ef8d7f1946385409b870501f206fc44b80210b9e118400683290a622b94218802901ca032c02b8faf1732228476480c11e7633c4018811919620f0434989fd0d4a0bdc2df8069002e12cc0c6817d033e066c08083cd1662072a00bc021003a13b200acb9f0c9e009478d8f311c7e009c6e380031a8605fc5ef8d7f194638546ae81f3071a003c6d98e0103f61ccc1bb813700522e64002800d0652173c5c980e50862015c57280131f5e31bc00a878b005a1e2c2e78431065200a407280cb173e015c5a4801717ae243448981970129005e2e78431065200a407280cb173e015c50688db13ce16ac094853115ca3c6c3278f311c7e2e6400b8979130a08bc11189d3047e3b7c34c883b107a0db40348fbf02c638ac17a88970e0a326c0ac81c100b63cec0f28ec904720ea43848427025a00ba016c5a30e0a03e40df8897005a00a41098c12805b3b2401680310182061200acb93005200141dd8b9f0c9e009478d8f311c7e009c6e38d4302fe2f7c6bf8ca31c2a35740f9838d1b6638040fd873306ee04dc5cc800d065214c42e780e50862015c5728013034e032c4508039083a1a4c09a8af7025e2b445f4825f070a01f43828afd15ea2bec56187e10fbe25bc07c8edf002a068446d87bf02b2225c79d8cf10752005c111823f130e0db47df86f305ea00bc04c884f15723d74076888c807310c41948b9f114230240808817102620445eb80150d4a11c437c82f70b7e00e4180825f051a1f8413480a704c21f5c111865311b623944468157127900c65cf864f1e62009478d8e3f004e07ec6e3817f17be35fc65180f9037e225c70a8d5d03e60e34399837707523b240608f3b005a1d7c09684950eba04441cd82131eb900b67648b990e123b7c67a80e8802f189c49e4015942228341e0896f0c4a1ebc444401397262e7c4508123027e09ac3c48a9313061f741dd8af515f60104180812f05ee107423881011416283c0ef8b9d0cd1003e2e7800d00062e4c194853108c2084c0078013002e28d2001c1dd006200340148b990b9e2e7c0018817005a204c0af824311aa049a001c03100e62e7c5cc815f0d3600342308029121200ec01e841514ba01140018b9f1732057c34d80150e5a1b3410c8090802b2e64450833480072b940028b990006063c3ec828d11c6235460f86cd0b2a06a4052823b02ee0052022c03b17322e7c525818d0d362424177803100e60034298846106522284002802907820fac0ea86f90e5a0bdc2df8039014a028c4e8828d04be154c2b1808c807b0ca40148437065900ee5cc8b9f149606341778031021201cc0af869b001a0ca429885cf08c2009c4508029007600f45cc8b9f02be24340a5403d95ca2e7c3278f311c7e00345cc80231dbe009478d8e011c2a009c6a08bdf1036371c0028d5d03ee328c01484151d922f943df8897061a06ec1bb803100e601e47ae8b110752106452e85cf02120ca45e68a4b031a1a6c48482ef02be14c423088a1007a01147648e3f02361f640c785a311c62f142ca84c702e624a40e7802e808b0f040ea86f905ee16fc01c80a302d2274412f80f10aa6158c053891d1b0500f65cf82ef0d36242c35283eb047a2354343403b80ea2cac1e080910d0e133c41988790c660864475866d077e158c016819280632e7c5cc815f0d36003419485cf004e22840148c55012200c42e78817016d00c6018800d005210dc04540318a9a0edc12483eb00f203d410582190c66133c419887905460efc3708936804b00341948b9f173222842e78029072e05845c9869b18aa1534012863300620e5c2e788c7024900c60af83b707d6205c0c4402784520032012cb99114200a42d7802516ed00367988b9f1732228470a80050b9e38fc0148b9b1dba07740048e011e36193c7d78461002200341098f5d006236cc33382c703e6039c01e80491d9218bc277873706ee009c09588c70076079c0f48045173e2284537869b1362057c0428ab5076e096417788bd07d61a9434a83d70c4a27144e58ae5126101166a1811d1afe206c65186c7112e2c441d4804500522e7c2e7850300d50116026899d0a060fec5728a5d009e2f1402285a2809f24a464789050d7e01ec0d884950eba04441cd875f0d5e1c1464a81410aaa091c0748a6b156a17aa026c62f1d923d740148b9f0022002478d8b99114200142e78e3f175e168c5e28929191e2bf435f850300f621cc1fd8495024609ac3c48a5d0eba06f41dd87db0226) (ReplayFast.packedGroup 5 0x1c4828b99000a2b9435f8b9f00122e5c5ca8afd11420f04000807301621ffc3d386f112c625a420b400180522e640b68b9f00122e5c008800108a2001410981ad039a10c4011400980022e6400485950052001c050800508a2084c17d801a8003000c5cc80090052001c0508ae5120a11440028c15088616045cb853f129e0bec3c981c90ffe231400082f5198a187c3d48ab5013e026c341400980062b9406f8441172d001e0ee8003173e193c006810d1b660b1c35f80091e3624140078f9f1f5e3b241098f5d1c7e38040b680e71c2a002c2778f3114aa06c467b8ca313220ddc56d80c31622225c3898bc51036110c003400d973e2b945cc800d020603a2006c16d1c7e36cc163890500422a2c0a38ca30c9e3b2470a81f309de29544c88027173224140064027972e037c700881b00061afc0048f1b120a003c7cf8faf1d92084c7ae8e3f03622f1479881ff0e262b6c44b80259622030a010cb99001a001a00ac00500520e540a9400f802a2e5c0018b9f001e00145cc853d006a00a4228859500420bec3c981c9079a0004192898d05ea2ad466284810966027c0b4809b03c22e4c46380e50862010a010c8e1008d003e07b800e802b005407b800e802f2e64001803500522a84551829700c5005600186551475002e22f800b1c01004e3c98200801f295407e815c800b2e6c0018061000900361378d92800b003440b8b9900062e6c2218b97000a02d46a1400d80062e6c006800308a216540908b9b0886231c5cd80051a860214033400d88862e5a002c1ed1b92000c5cf864f1e6200342638faf1f3e05b470a8b9b00123c6c0ee8e0104263d7471f813b1afe00ac40d8ca306ee2b6c0618b11112e1b1c002819d00962fba006c4510b2a2e6c5c9800d0242231c0428066801b2e4c5cc881711462a62003cdc90276019c6a1400580062e7c3278f311736002478d81dd1c02084c7ae8e3f005623f41bb8ca315b611fc08f400382da000c5cb8b99000a2e6c003400580062e5c5cf864f00123c6c06f8f311c7e07d40068ec909de380470a8167194626441bb8faf0c5e2414007822d0462205c1098f5d1b9200142e782291af2131c76e86c7112e2c441d48759002624a4647807b02621ddc7cf40139b660b1c71f8b9914aa2c9c05a86471a8634240b2400f80062e5c1098f5d1c7e07d40068ec909de037c7008dc91c2a00142e7800f1e36004c5cd8edd120a18bc0b38faf0e6e328c5cf86c71e62193c059889716220ea400a8db3058e2edc26381af0eb204241e6805d17d2005c0098b9b001a1dda00bcf9f026201ec6478929178a206c52a8b270e31005600180c9172d))) (q (q (ReplayFast.packedGroup 4 0x1e6a18d5d000a2e4c218802901ca00042288213000e38040738011000e380471f8ec902da38546a18d5d03e613bc0008edf1732000c01a85cb0b8e004c00e801f19c600245cc8003006a38fc764816d1c2a350c6ae81f309de000400e8ce300323b7c0078f9f1f5e00141098f5d0052002c6a18d5d1c02039c5c988fd19ee047407180ba8017328c5f28cd700a62b6c061800b162100266e381f719462f9400680088027350c6ae80071c02039c0078595000a2e4c218816d1c2a00040018b9908a200d471f8013194623f467b811d17be28846d9853d00de0542009c00f1732000c01a85c70b96001c71f8ec902da38546a18d5d03e613bc0028b93086200a407280011dbe11447cf8faf04263d744c88be5001200340b885ad05d602ac00d4011839a0e8c008811d17be004c6d9401180062e7c3278f3102da38540008edf001e3e7c7d78ec9000a084c7ae8e3f028e06ec40d8ca306ee2f9456d87bf0021006e66b8adb0023002c012400d9a8638040b68e1500023b7c001800f098e3e7c7d7800504263d7471f8b9717be322440d8bf900b204da005c207173d00260008edf1d922f9471f816d1c2a350c6ae81f309de26440078f9f00063ebc1098f5d12521c4c0498adb01862c445cf864f1e62225a003cb9901be20046438b968003) (ReplayFast.packedGroup 2 0x60ee80071e360e5c001800f000a2e4c0148213135e0cac1ca8c9b1e622e7c228818100023b7c7648e3f1a8600246e3817f17be051c6518be502da38546ae81f309de26442188bdb0b9603941ff84c71f3e3ebc7ae800d002e068a004c005000e3c6c1cb8b9300522e6410989af002a2b940da80f300d9)) (q (ReplayFast.packedGroup 1 0xc00080051112001c557400180020742003c0010285001600085bc800710f4000c029000a00041098c1303322e4a000cb990002228c35d8d3106a1) (ReplayFast.packedGroup 0 0x1732))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000840002020000080240020000000000000a0084000000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000840002020000080240020000000000000a0084000000420000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000840002020000080240020000000000000a0084000000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 86, 91, 101, 103, 157, 170, 173, 183, 205, 213, 230, 235, 250] 0x4000840002020000080240020000000000000a0084000000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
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
    exact (j3.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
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
    exact (j6.mp hpred)
