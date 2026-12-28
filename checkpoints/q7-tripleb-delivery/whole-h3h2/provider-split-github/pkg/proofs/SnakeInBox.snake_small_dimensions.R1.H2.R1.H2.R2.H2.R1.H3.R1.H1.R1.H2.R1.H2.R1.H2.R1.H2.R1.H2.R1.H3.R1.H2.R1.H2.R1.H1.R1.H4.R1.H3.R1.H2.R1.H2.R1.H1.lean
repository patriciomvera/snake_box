import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1111c7)) (.fork (leaf 0xee1bc34867) (leaf 0xce595242))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c629c51883) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c23646a859)) (.fork (leaf 0x1021e434859) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x7e0dc17827)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1a233464851)) (.fork (leaf 0xfe1bc35867) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1de2c4578ab) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1de39c71867)) (.fork (leaf 0x16626c49883) (leaf 0x11862926c))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1822f45d8b5) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1da3746688d)) (.fork (leaf 0x1d21a432849) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1d22a453889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e639c718c3)) (.fork (leaf 0x19a2b44688b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x2023c440871)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1d439855) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x6a054)) (.fork (leaf 0x1e22c457831) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23a4728c9)) (.fork (leaf 0x17627c4d893) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xbf57723a)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 4 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x19e3346584b)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1e638c69873)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be33c4f85f)) (.fork (leaf 0x14624c41803) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xbe15c27847)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b235469855)) (.fork (leaf 0x1e61d439853) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023fc778df)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x139842))) (.fork (.fork (leaf 0xce19431843) (leaf 0xb6565234)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1762bc5582b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19e2bc4780f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be35c4b857)) (.fork (leaf 0xfe1dc39857) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x15222414809)) (.fork (leaf 0x1762dc59893) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e23bc738af)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xc6d8623e)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 1 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b232462889)) (.fork (leaf 0x1ce1bc33847) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63dc79873)) (.fork (leaf 0x16a2b4528a3) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba3546685d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x105e04406))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1622b41882d)) (.fork (leaf 0x1ee2dc53837) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e635469853)) (.fork (leaf 0xde19c2782f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x104147) (leaf 0x2023f4768dd)) (.fork (leaf 0x1de2bc5582f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xb255d2b8)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1de344678c7)) (.fork (leaf 0xde1ac3184b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ea3545a875)) (.fork (leaf 0x15e2b4558a3) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1da3a4728a5)) (.fork (leaf 0x19e2444788b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b235c4b857)) (.fork (leaf 0x102175) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762d4598a3) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x106131) (leaf 0x1da394668ad)) (.fork (leaf 0x1be2844f81f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xc357f23c)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 0 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 2 (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 5 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1da344668c5)) (.fork (leaf 0x1d21c434867) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1922a444809) (leaf 0x133836))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xba16c2a853)) (.fork (leaf 0x1822e45b839) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b23544a855)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12c828))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x5)) (.fork (leaf 0x1622bc56831) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1b22644b889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xba56d236)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a233c66891)) (.fork (leaf 0x1da1b435865) (leaf 0x1288a0))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1da2c45682d) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1de3a473867)) (.fork (leaf 0x16228448889) (leaf 0x115623444))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x4207c0e81b)) (.fork (leaf 0x17a2d452895) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x114a27)) (.fork (leaf 0x1822844f891) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xca58d240)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 2 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 7 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1a232463889)) (.fork (leaf 0x1ce1dc33863) (leaf 0x122894))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ea3cc71873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1f23646a859)) (.fork (leaf 0x1021f43a85d) (leaf 0x131832))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ee2e45b897) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1141fb)) (.fork (leaf 0x1de2c45782f) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ce38c63867)) (.fork (leaf 0x1aa2644a893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1ee3cc738e3)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xde1b435863) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1722c454889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da39471865)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1da3345688d)) (.fork (leaf 0x1f22e45a839) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfa1d432855) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2102202402803004)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239454869)) (.fork (leaf 0x11719b) (leaf 0x128649276))) (.fork (.fork (leaf 0xea19431825) (leaf 0xc157b2f4)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(bitC h 12 1 5 (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(prev h 4 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1da374668cb)) (.fork (leaf 0xd219c32829) (leaf 0x124898))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023846f8a1)) (.fork (leaf 0x15224444809) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xbe16c2784b)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1e61cc31853) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023fc70881)) (.fork (leaf 0x1622bc568a9) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1f23a4738e5)) (.fork (leaf 0x115197) (leaf 0x12263d272))) (.fork (.fork (leaf 0xd619431823) (leaf 0xb8569236)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21b43582d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x17a2b45582d) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1a224447889) (leaf 0x114621440))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1f62ec5983b) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfe1dc33857) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e62ec598a3) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1de39c6786f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13065927a))) (.fork (.fork (leaf 0xea19422825) (leaf 0xc8589310)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(prev h 6 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d236464889)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x123896))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1c237c6789f)) (.fork (leaf 0x20220438841) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x1722dc1c837)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x10f1d3)) (.fork (leaf 0x10416f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1de2fc5782f) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xb4561234)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1de37c678cb)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1762b45588b) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ca31452865)) (.fork (leaf 0x15e27c4788b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x1da394568a5)) (.fork (leaf 0x1f62f45d83b) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ae34c63857)) (.fork (leaf 0xf21dc39837) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe615429843) (leaf 0x14620c11803)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x1be27c4d81f) (leaf 0x12c651278))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xc4d82302)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 1 2 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 5 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ba3446688d)) (.fork (leaf 0x1d21a433849) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1161a7) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1ce39471863)) (.fork (leaf 0x15623c45883) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x20238440861)) (.fork (leaf 0x1f22e45b839) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x4e01c)) (.fork (leaf 0x1822c457891) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c54869)) (.fork (leaf 0x1722844c889) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xbd5732e4)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1a233c64851)) (.fork (leaf 0xda1942682d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x109145) (leaf 0x2023e4748b9)) (.fork (leaf 0x1da2f45682d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1d239c638a7)) (.fork (leaf 0x12e25449883) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1be35c678c7)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b235c64859)) (.fork (leaf 0x1021e43b859) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023c4768e9)) (.fork (leaf 0x1c22844f821) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x121812)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 3 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1181c7)) (.fork (leaf 0x1ce1bc34867) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ee3d479873)) (.fork (leaf 0x1c62ac51883) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b235464859)) (.fork (leaf 0x102a03) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xee19c1b827)) (.fork (leaf 0x1722dc53897) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ae354698c3)) (.fork (leaf 0xde1ac3382f) (leaf 0x129822))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x10f1fb)) (.fork (leaf 0x1622bc5388f) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ee39c71867)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13783e))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1d239c728e3)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1722a452889) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1da3a4728e3)) (.fork (leaf 0x19a2b44888d) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x2023f44087d)) (.fork (leaf 0x1f22e45a899) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ea1d439865) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x73066)) (.fork (leaf 0x1e22c456891) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f23a472869)) (.fork (leaf 0x17626c4581b) (leaf 0x13b846))) (.fork (.fork (leaf 0x10a163) (leaf 0xc05792f0)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(prev h 4 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x19a32c6288d)) (.fork (leaf 0xf21a433865) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e634c59873)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023846f8d9)) (.fork (leaf 0x18628c41803) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xba16c2684b)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ba35469855)) (.fork (leaf 0x1e61dc39863) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023fc7e881)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16e27c4b817) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x11b806)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17a2b45588d) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x14224447889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1f62ec5989b) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee35c63857)) (.fork (leaf 0xee1cc33837) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xc758730c)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 6 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b234464889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1121dd)) (.fork (leaf 0x2022043c871) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e635c69893)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee39c53867)) (.fork (leaf 0x16e2644b893) (leaf 0x1388c0))) (.fork (.fork (leaf 0x10aa13) (leaf 0xb355f2bc)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1be33c658c7)) (.fork (leaf 0xde1ac2582b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15e2b45588b) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d239452865)) (.fork (leaf 0x19e27c4888f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x109159) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1f62f45d89b) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be35c69857)) (.fork (leaf 0xf21dc39867) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x11620c05803)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1be27c4d897) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xc3d802fe)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(bitC h 45 1 2 (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 103 [101, 99, 111] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 5 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1a23346284d)) (.fork (leaf 0xf21a433829) (leaf 0x12581a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1ce394718c3)) (.fork (leaf 0x13623445883) (leaf 0x10c611266))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xbe16c2b853)) (.fork (leaf 0x1722dc54839) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ba3544a855)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x7)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f23a473869)) (.fork (leaf 0x1722644a889) (leaf 0x125643274))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xbc5712e0)) (leaf 0x2023045e8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c2344678c9)) (.fork (leaf 0xda1ac2682d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x103145) (leaf 0x1161f7)) (.fork (leaf 0x1da2b45282d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1a22c448889) (leaf 0x1368bc))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1da394668c5)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b235c6a859)) (.fork (leaf 0x106a0b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xba16c0e81b)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023c4778d1)) (.fork (leaf 0x14227c48821) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xcb58f240)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 3 4 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 7 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d232463889)) (.fork (leaf 0x1ce1dc37867) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f63dc798e3)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x105603262))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ee2dc53897) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e6354698c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1de2bc558a7) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee3bc73867)) (.fork (leaf 0x16a25449815) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xb155b2b4)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xda1ac3184b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1d22e454889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x13e2444788b) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1de33c5788f)) (.fork (leaf 0x17e2f45d83b) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ee3646b897)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xae15429813) (leaf 0x2402803004003004)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1e23b4668ad)) (.fork (leaf 0x17e2844f89b) (leaf 0x12964b276))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x11e88c)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1da3346584d)) (.fork (leaf 0xe21a433849) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023846c8a1)) (.fork (leaf 0x15226444809) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822e45b8a9) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1b235462895)) (.fork (leaf 0x1e61cc29833) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023f460881)) (.fork (leaf 0x1622bc56891) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1d239c728a9)) (.fork (leaf 0x1422644b889) (leaf 0x12363f272))) (.fork (.fork (leaf 0xe619431843) (leaf 0xb956b236)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1c2344678cd)) (.fork (leaf 0xda1ac3284d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1622b45282d) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x16224446889) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1762ac4d83b) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1dc2b837) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x13e25c0f817)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1c22844f899) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x120890)) (leaf 0x19e32463847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 2 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x19e334658c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1be35c6789f)) (.fork (leaf 0x14622c41803) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x20230440841)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b2354698c5)) (.fork (leaf 0x1021c437831) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023fc7d8df)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16e27c4b893) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xb5563234)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1be33c6388f)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1762bc558a3) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13583a))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17e2ec5583b) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf21dc2b837) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x12222408809)) (.fork (leaf 0x1e62d459893) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1131ed)) (.fork (leaf 0x1be27c4b81f) (leaf 0x12d653278))) (.fork (.fork (leaf 0xd219422825) (leaf 0x11f88e)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 1 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1da3446684d)) (.fork (leaf 0x1d21c434865) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1622a453889) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e6394718a3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10d613424))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xea1cc32863)) (.fork (leaf 0x1822e45a899) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21d439855) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x5b036)) (.fork (leaf 0x1e22c457891) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1b22e44c889) (leaf 0x126645274))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x11d80a)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e234467891)) (.fork (leaf 0xe21bc3584f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1622bc558a7) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1d239c53867)) (.fork (leaf 0x1a625449883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021e43a859) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xda19416825)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x2023c4748d1)) (.fork (leaf 0x15629451883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xcd593242)) (leaf 0x38c3986b0c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 8 3 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1151c7)) (.fork (leaf 0xde1a433847) (leaf 0xced96242))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1662ac51883) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f23646a8c9)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xde19c17827)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1a233448851)) (.fork (leaf 0xde1ac3384f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3f43f87e0fb1d43685d07a)) (.fork (leaf 0x1622bc5582f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1a626c49883) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1822f45d8ad) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d21a432829) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1622a452889) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e639c718a3)) (.fork (leaf 0x19a2344580d) (leaf 0x10e615266))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x2023e440879)) (.fork (leaf 0x1722d454839) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xea1cc32855) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x72064)) (.fork (leaf 0x1822c456891) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23a4728a9)) (.fork (leaf 0x17627c4d88b) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xbfd782ee)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(low h 125 [126, 127, 117, 109, 93, 61] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(prev h 4 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da334658c5)) (.fork (leaf 0xe21a433865) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e638c59873)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x116a2b)) (.fork (leaf 0x18624c41803) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xee19c2b847)) (.fork (leaf 0x1822e45b8b5) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ba35469895)) (.fork (leaf 0x1e61d439833) (leaf 0x12b826))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1398c2))) (.fork (.fork (leaf 0xce19431823) (leaf 0xb6d66234)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1da2b4558a5) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x12223c46889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1622bc568ab)) (.fork (leaf 0x1762cc5583b) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee35c63897)) (.fork (leaf 0xee1cc33857) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x19222424809)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1e23bc678af)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xc758723e)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 6 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d232462889)) (.fork (leaf 0x1ce1bc33827) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x2022043f841) (leaf 0x106605262))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e635c698c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12a824))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023f4768bd)) (.fork (leaf 0x15e29c4782f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee39c63867)) (.fork (leaf 0x13e2644b893) (leaf 0x138840))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xb2d5e2ba)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1de37c688cf)) (.fork (leaf 0xde1ac3182b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1762bc568ab) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1da3a472865)) (.fork (leaf 0x15e27c4888f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17a2ec5583b) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be35c69897)) (.fork (leaf 0x108175) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762d459893) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1da3946686d)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13c848))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xc357f2fc)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 5 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1a23346288d)) (.fork (leaf 0xf21a433849) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16e2bc53827) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e639c728e3)) (.fork (leaf 0x11e23445883) (leaf 0x1338b6))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xea1cc2a853)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ba35462855)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x85)) (.fork (leaf 0x1822c4578a9) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e23a473869)) (.fork (leaf 0x1422644a889) (leaf 0x124e42274))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xbbd702de)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1a233c66851)) (.fork (leaf 0xfa1b43582d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x112a23)) (.fork (leaf 0x17a2b45288d) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1a228448889) (leaf 0x13683c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ba354668c5)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x130830))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023c4778e9)) (.fork (leaf 0x1c22844f891) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xcad8e240)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 3 3 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 7 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b232463889)) (.fork (leaf 0x1ce19c31847) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1b23544c859)) (.fork (leaf 0x1021f43685d) (leaf 0x1318b2))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ee2e45b837) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ae35469853)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x2023f47d8ed)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ce38c53867)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xb0d5a2b2)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xde1b43584b) (leaf 0x12689c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1d22c454889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ca38c628a5)) (.fork (leaf 0x11218d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b235c63857)) (.fork (leaf 0x1ea1d432855) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x610a212422843084)) (.fork (leaf 0x16e2d459893) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x14227c4d897) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x11e80c)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ba3346584d)) (.fork (leaf 0x1d21a433865) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023846e8a1)) (.fork (leaf 0x19224444809) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xde1ac2784b)) (.fork (leaf 0x1722dc5a839) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ba3646a855)) (.fork (leaf 0x1e61cc31833) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023fc60881)) (.fork (leaf 0x1822c4578ad) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1d239c728c9)) (.fork (leaf 0x13225c4a889) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xb8d6a236)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1a233c668c9)) (.fork (leaf 0xfa1b435865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1da2b45582d) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d239c718c7)) (.fork (leaf 0x14224446889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1f62ec5589b) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1dc33837) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xbe15c0f817)) (.fork (leaf 0x1e62ec59893) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1de39c5786f)) (.fork (leaf 0x1822844f899) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x120810)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x12622c41803) (leaf 0x132834))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x108a0f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xb4d62234)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1de37c678c7)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x12781e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1762b45582b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19e27c4788b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ee35c69857)) (.fork (leaf 0xf21dc33857) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x18620c21803)) (.fork (leaf 0x16a2cc51833) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x10f1ed)) (.fork (leaf 0x17e27c4b88f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x11f80e)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 1 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1da3446688d)) (.fork (leaf 0x1d21a433829) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15229c52889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e6394718c3)) (.fork (leaf 0x15626c45883) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xda1ac32863)) (.fork (leaf 0x1822e45a8a9) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21d439865) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x5a034)) (.fork (leaf 0x1822c457831) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1b22844c889) (leaf 0x125e44486))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xbdd742e6)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c234467891)) (.fork (leaf 0xe21bc35867) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x10c145) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d239c63867)) (.fork (leaf 0x13625449883) (leaf 0x11762744c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1de39c678c7)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021e43a869) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x14227c1081f)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023c4768b1)) (.fork (leaf 0x14e29451883) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x121892)) (leaf 0x1ce33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 3 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x19231c62889)) (.fork (leaf 0x1ce1bc33863) (leaf 0x122814))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1f63d479873)) (.fork (leaf 0x1c62cc51883) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1f23646a899)) (.fork (leaf 0x104a07) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x620bc1682b)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1de1bc35867) (leaf 0x1298a2))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x110a1f)) (.fork (leaf 0x1de2c4578a7) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ce38c638a7)) (.fork (leaf 0x16a2644a893) (leaf 0x1378be))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x1ea3cc728e3)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x104169) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1d22a452889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d2394718a5)) (.fork (leaf 0x19a2444680d) (leaf 0x134838))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722d44c839) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1be3646b857)) (.fork (leaf 0xf21d432855) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x79072)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d239464869)) (.fork (leaf 0x3343685d09c1362484501a) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd219431825) (leaf 0xc0d7a2f2)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 70 [72, 102, 6] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 77 [78, 73, 69, 93, 109, 13] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 4 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x19a32c6284d)) (.fork (leaf 0xd219c32849) (leaf 0x124818))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023846f8d1)) (.fork (leaf 0x13224444809) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xda1ac2684b)) (.fork (leaf 0x1722dc5a899) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1aa34c62895)) (.fork (leaf 0xe618c29833) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023fc78881)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1e23a4738e5)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd619431843) (leaf 0xb7d68236)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21b435865) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1da2f4568ab) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16224447889) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1762cc4d83b) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ae31c4b857)) (.fork (leaf 0xee1cc2b837) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xba1540e815)) (.fork (leaf 0x1e62dc59893) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1de39c678af)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xc7d8830e)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 6 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1d234464889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x123816))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x2022043c841) (leaf 0x107607262))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xee1cc1b833)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0x10116f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ce31c53867)) (.fork (leaf 0x16e27c4c897) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x11a804)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x19e32c6388f)) (.fork (leaf 0xd618c2582b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1762b4558a3) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1da39452865)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ae34c63897)) (.fork (leaf 0xf21dc39857) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x12620c09803)) (.fork (leaf 0x1762d459833) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1da3345686d)) (.fork (leaf 0x17e27c4d81f) (leaf 0x12be50278))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xc4581300)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 5 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1da374688cd)) (.fork (leaf 0x1d21e434867) (leaf 0x12589a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1ce394718a3)) (.fork (leaf 0x15623445883) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xee1cc2b853)) (.fork (leaf 0x1f22e45b899) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x87)) (.fork (leaf 0x1622bc54831) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d239c64869)) (.fork (leaf 0x1b22644a889) (leaf 0x125643484))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xbcd722e2)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e2344678c9)) (.fork (leaf 0xfa1b43282d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x107145) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17a2b44682d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1ee3a473867)) (.fork (leaf 0x340580a012223846010) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021e43b869) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023c4778b1)) (.fork (leaf 0x1822844f821) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xcbd9031e)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 3 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 7 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a232462889)) (.fork (leaf 0xde19c23827) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021fc3783f) (leaf 0x105e04262))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xde1ac1782b)) (.fork (leaf 0x16e29c4b837) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e635469893)) (.fork (leaf 0xfe1bc3382f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x101147) (leaf 0x2023f47d8bd)) (.fork (leaf 0x15e2ac5382f) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1de39c53867)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xb1d5c2b6)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1be344678c7)) (.fork (leaf 0xda1ac2582b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1ea3945a875)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1da3a4728c5)) (.fork (leaf 0x15e2444788b) (leaf 0x110619430))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ea3545a895)) (.fork (leaf 0x17a2ec5589b) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee3646b857)) (.fork (leaf 0x2e83d03e0780ea1c82a034) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x640a813024043084)) (.fork (leaf 0x16e2d459833) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1be2844f897) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xc2d7e23c)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 0 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(low h 58 [57, 60, 62, 42, 26, 122] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 5 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ba344668c5)) (.fork (leaf 0xe21a433829) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x202384688a1)) (.fork (leaf 0x19226444809) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb215c2a853)) (.fork (leaf 0x1822e45b899) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ea3646a895)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023e460881)) (.fork (leaf 0x1e22c4578ad) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1d239c72869)) (.fork (leaf 0x1722644b889) (leaf 0x13a844))) (.fork (.fork (leaf 0xe619431823) (leaf 0xb9d6c236)) (leaf 0x17e2bc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1e2344678cd)) (.fork (leaf 0xda1ac3282d) (leaf 0x128820))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1622b44682d) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1a224446889) (leaf 0x11562326a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1f62ec5583b) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xee19c2b837) (leaf 0x1005f925e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xee15c1b817)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1de33c5786f)) (.fork (leaf 0x14227c4c821) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xc9d8c240)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 2 6 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 7 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x19e3346588b)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ca2d452825) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1fe37c6789f)) (.fork (leaf 0x18622c41803) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xea1942a845)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b235469895)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xb5d64234)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1762bc5588b) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1de39c578a7)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe1dc39867) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1322240c809)) (.fork (leaf 0x1762dc598a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xc658523e)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 1 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 6 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1da3346288d)) (.fork (leaf 0x1d21e434865) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1722a453889) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e639471863)) (.fork (leaf 0x19a2444688b) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xde1ac33863)) (.fork (leaf 0x1822e45a839) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfa1d439865) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x5d03a)) (.fork (leaf 0x1622bc48831) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1e23a472869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x126645488))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x11d88a)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1a233c48851)) (.fork (leaf 0xe21bc3582f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1622bc5588f) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1de39c718a7)) (.fork (leaf 0x1a625c49883) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1a233c668cb)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c23646a899)) (.fork (leaf 0x1021e43a839) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x15a29416825)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x2023c4748b1)) (.fork (leaf 0x15629c51883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xcdd94242)) (leaf 0x1101c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 8 4 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd8218bc89303390c560808133034d0c4634d8b630d390c2e436886f15a50c261fa8b1f07ed0bfe0b481a683ff351c0ff8d4885f721845bf885e85df1f8451d895c853b0a7456042ed857e087a175c14503390b9e55e86e314ca1c52172c6e3158d01a6034859115810b6e24284870d350b660df86d90c22182216bc62d0d350b5619c833503450b4639d82bc859f218c5bd8866857f25044a1819c857b21c443581a6855f15144388848855b0e7c25c42ab87621394257429b91de0a6a153c37506c20a7e17482eb03310a760ad88bd053723cc0d342998c5a250c30442978d4a2d7c34f4295957a139c03f81f08527139c257428d8fbe26ac4af428b910a22240ce415b958222e40ad88bc850b0b54168819884f3018c066427185b60b640cc42659eea3e120f9c1f31b59098e0f98daa84bb07cc6d4425b83e6369a12cc1f31b49036606c8cbc84af036465d425581b232e2129c0d9196d094606c8cb483c7078c657424f83c632b2126c1e31955092e0f18ca8848f078c65341e583ca3242121c1e5191d08fe0f28c8c847b0794645423b83ca322211cc20f186108de1078c2e846b083c6164231841e30aa117c09d181d08261048bfe845b08245fe420b84162fc2108c20b17dd07ae5f0821103d62f4a115c211179d088e55a828c84432ac4138411b9562046a035cab100d5010655a8040843f298c3fb8998843b22441c4835e84371a945a686a284330b840cc42178c4e1a8a10ac5f10be62b4a109cac30fba26ac4b0420d8fba26ac40d42079b8a1fec6e341f39b4200046d141ed86f20d920f3c06300bd020e2d280831579079664281bf190d078e6518ca50c6907866498aff1929036665881d31965028e06c8c5a8017002c6358c5b03c2002c0f7820f18d6028c6108c311886002c6368c4b18a9078661a8af9186d028e62d8c1715da3062005c2130146083c61981ef184a083460a8209180a07940f181e703da07cc0f0800b1f063e045ca400b80162e8a0f0c1e1176107ce0f98bba83db07b45e441e783ce2f620f1c1e317d107961038bf68147083c0f7809d0412082c6238c49186e30c46108c23183230445ff8bf1042a07ac0f28bd117a62f345e080a3177d08565f085d317b9084e6258c58842308445de81ab177d08460f28bc0841f309c0e88c2883df02741068c12813b083c10881ef03d607945f18be517ba2f445e98bcd178202745df421184162fca107c20918010836106820b040e2fd2106c2091805082e5f5800317d908265fc81b117f5081e0f181ef17cd078e0f381e317ad079e0f681e7178d07b60f981ed177107ce0f982071f023dfc5c9420780162e820f9c1e1175d07be0f181eb17a9078e0f381e31789079e0f681e7176d07b60f681ef1efe3df45c841ef80162e7a0f6c1e1175907ae0f181e51785078e0f381e31769079e0f381eb1efa3dec5c741eb80162e720f3c1e1175507960f18bb303ca079c7bc8f771715079e0058b9883cb07845d341e383c607947bd8f79171907960058b9a83c72ea40f0cab51749002e5588b96801300245a3800a83bf00245a2800a83b300245a1800a83af00245a0800a83ab002459c800a800f002458e800a800b0014571800683a70014570800683a3001456f80068007001456e80068003000456d8002837f000456c80028363000456b80028357000456a8002834f2adc5598ace83472ad45588acc833b2acc55b8aca83332ac455a8ac8832f002c5568008830b002c555800882fb002c554800882f7002c553800882f3002c552800882ef2a84005417594f6002a0b9ca79001505c64fd800a82df24b4005416d9252002a0b4c819000d059e40b800682bf2054003415d9026001a0adc811000d055e407800682a32034003414d9016001a0a5c809000d05264038006828f1f2c00141458f92000a0a1c7c7000505063e28002827f1efc001413d8f6a002a09dc64d000d04e63258006826f192400341358c8e001a099c645000d04b632180068253190400341278c7e001a08fc63d000d043631d80068217180400141098bfa000a083c5fb000504162de8006820716ec00341018b72001a07fc5b7000d03f62da800681f716cc00340f38b62001a078c5af000d03b62d6800681d716ac00340e78b06000a070c57f000503762be800281b715ec00140d78af2000a064c575000d02fe2b98006817715c400340b98ade001a05bc56d000d02ce2b58006815f159c00340ab8aca001a053c5370005028e29a8002813b14cc0014097800e14c40024095800e14bc0024093800e14b40024091800e14ac002408f800e14a4002408d800e149c002408b8006149400040898006148c00040878006148400040858006147c00040778006147400040758006146c000406d8012145c00540658012144c005405d89fe002202dc4fd0011016624e800880af0a640024055852a0012029c2930009014612d8000809f094c004404d84960022025c141000901260868000808f042400040458206000201bc101000100be07f800080570234002402781160012012c0530001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xc061808ac0860f0c1c5604305860a2b022bdc1b100bd032e0658ab881ab035455c40cd819a2ae2067c0cf1571034e0698ab8805306ac01443f987f22b0a1fac3f515850fce1f98ac28af306fc30441f583ea2af20fbc1f7157907e60fc8abc8aeb2584561457392c62b0a2b8c965158515be0ef8a968adb28ac563456b945e2b1a2b4c77b157d159e37b8aba8acb256c5614563945a2b1a2a8ca29158d12c62588ac68a9706c42c245338efa2afa288c777157d08fe3b98abe846b0024288420b9586274421c8428814308fc0508c7918f631c46378c4b157203a462d8c5f189e082c61a80ad186d028611a8c5b0a662ae46258c4f041630d40508c368a932afc3ba8b670ef10ac615882b7033102d65638a650dc6111a058c0b5016206622a3c37906c5150e67986b119e90bbe1778ac28a7b0ea40cc453b8356207c2ae853c842f1aa410b4539852e047c35681a68a6f23fc4838ad28a1314245ef4235846a318a1a8c3511e9114d61a88f468a6708d463244f789ee302a270c4e1183514c60ac8161043114be55e8081048213d2296cac10fc2244445c452b9576163c55d87270df514a656083790a4f1f8446042c59c2e0b1470c45259a8e1cac6a445239cd223d47354521909600d455c451f8abe278c34d451d8d7e07240d3851b800a068a0f2cd8703ca361228ccd551aae351c6a48d3b163234ca28bce1710e6386228ac90115a5144e041807f0a1f1c5455e450b86be2bd41b444db8f421dca117c485045d0cce15e84db034d08de1638364845f11845938458841f23c44768ad283df12340aa846483cb1e9455f41e38c621a6a0f0c615157503660d5853c817b2aec37f8b5b0df5028e55d8a3d0c2a1bda028c04900a2066204ec33706662b42005c1e10a1603640f182091942079411b822f001602740f7820f190231bc6418c351896028c61a8c6f180e02f455c40a3981e308c0518c3718e2172c60c40a39862307c6178c4518aa028c633422f845e30fc6258c52846f312c11b8c5518d2002c641450b82c6332a0f0ccdd19b6142c0f08ccc8a17082464e824f04ae090e0b18cc88413090c285823518d2082411b8c568a1731fc11a8c6318b631f46388afb18dd08d61048c4b18a5082e0f58c3a841307ac1178c4083d708d4285850f0412082c28481ea8a1f13dc606450b89c23072284cbdb0ac22f72281cd93000e3652280cdd3000a375227fcde11042378a27ecea112423a8a27dc4fb15863c6c4e98f1889f73c642388f1a86a30d447a284391e850d4656183511e8a11147a1435186a22b1a27ccf6503be3d9a11ccf6d00123dba11bc22f188a08e427081ef184108be11b84f909ee08ba27cc4e1183d13de6038abb181201a455c4163997e058c66044f583e22af2278c61d0ded13a655e86310f361c72270cc170106306226fce111c4a389c70b8e191c162cb470142e7957a18c43cd82e689bb07440d1428385060ac412f44db8fb6213226ac90f121a2b4a268c445140a12da152c7270e4a0af2133c001054a099a267c87d15a5131642f88690aaa12cc0d3887715a512d62aa81a6896721d4250426784ce097a251c6fd157510f677c843d1df5128643d81a6893f2b042c7890b0921055e561816702ae257a24ecabb147e1be224bcabb024e043437c40c9957603240d3812d026e1be2249c69f023e03240d34491958211ac5c088be891f2b0c4b08b7712c5121e07981030bc111e622f873d061511ae45b8ac088cf1bd455d411f8d36047c34f445f8e821d1415e44538f5218ac34d444f9a8e35243a48aba889339a473583cf12122b02223cac7144e2e04517421985ba0862222c4c508722b0a21fc4b3158d01561928055065510ee086812d0d3910e65278aba886f11d40ac845a886b04bc0f84433877e0ef40cc443188d211cc568442f9102220c0d340ed8bc603b42ef442d91722b02215c4c3074a12e2214c95d1585109e77c89af1df5107e482890b034d107635c8ad288372b0c214811707e910662308b2b08b508166a382051a91105e55e831d0c62299415f8998882b0e444d1440f9e9613cc7a643519e863d141a88a411581102655f879d0dc61de2201ccf91a1d0ffe2cb871a87bf18bc1ef43fd969617a21fdcabf0ca61df21fbc8c115810e7e3fb89e705f50d9e1cf836687db0ec41f1c48508b10c7655e87a90b3a1b9c18e43e1887e2b421efca65057e0f764ce8b7b13410f6e32b86130c110f6622c8b3b08b90f5607580fb0bc9075e79681d71e5d0f4e5408aa285ff03cc17f43d1874a12da1e7ce69067639aa1e6cef91df626dc4dc81a68793069c1e3c7db11810f165158b7114610f0e71d8e5083ab3abc0ea8eb0872f3d3c1cb43c18fc22b0a1dcc2df06bd0ede1d884ae87371c7c55e4399874a12c219ec33d1eb10e5e19e8f5686070c0c56043959352269c56942d98ca218b416c439194ba294c569438d8f422afa1b3c4c3096d09b6136836686f71c9438f4371950229743d38aa286cf1f94561435993362e244cf431d863a2af2110cb1f15861f9411043558da21822181c303163e0c121a9cef908563bea1a8cf4309963d121a7c9ef08b10d364348b4d10cd0d0e4228b7f10850cf67a981d91ea90c8e3188998864320a441b8862863f1bac374819c863b29943188714862f225418b431b8eee2dc43be4319966a) (ReplayFast.packedGroup 6 0x1b7e3ca87a70729124e07685e3017e1a420a5c85f10c6052c24946dd8a82036236dc1d305a91b6607881010bc91b3e5618a4d0fc216421bdcabd0c520dea362c1a7057a1fac43446c3958615c42b987dd0d63186c0d3415d8ae6057421446a5926a24dc0ce46998fae168234bc46d0d191a562cb87270d270e6c5b085a88d2326ac4d681a68b0b164c2c2468d88b62c3c231453d874e14f2345c0830b3e0ca2344c02d0152054c0144687850e097a1b3c367158d1a160228037095d1a0656384e7095e19fe0ee81db033119f6134825e8cf71e543c0858c836f06cc0db82d48cf308a42c6412b825615f20c5c18b160e063233bc1b3036e068a335c4c30971132e21c84cb1585049655e8125040207d2334c5c10a950dfe1bf89111581199e15c82bb0331199649d893d0339198e49d87f10b41196e73b8e79079e397471f8e488ca32afc32987850ad1193e55c80d515ce033a2ecced31ddd175e7698ee884bb3b0c74b825c8ba739bc74145cd9c8a397a2e5ce451cb1172670e8e328b8f079470345c59be6381a27fcdf31c19096612c84fe8b7f35346b145bd9a9a35a228ec2711a6d141e6908d368a0b348469e425184a2343a0b1c16319d1140e6688ce88a03058c67144fb99a2338a27cc4f90bb239c227cc24d0bae396a126c24d0ba6391a126c2310b9a38d2118c2070a06387a103c1e50a0238220f2c207046209340f28db6840f081c6fa423189f208c42e58d7a89f3126c2e48d64893712642e38d4e893309c42e28d3884e309c42df8d2284e309442de8d1084a3091c1288cfa848f058c1238ce483cf06c4009827103cd058e11d816319a50f7e35b81c10a390f6e55f865f0f42170c3b943558cba24dc0df862d0c2a0d521a8c08700ee0f7a124c1bf127a1ba41ed406f849201ba13bc49b04ed010e24d80428523141c24c422b8a0e0a420e7c507039d0476282811c83d707ac62f822b09f631da11dc1eb047613e463041d783ae0d422fdc5fb06a117fe0eb85fe8c9b17ec2ff464b9dee3c22324cef51e11191e77b8f068c8b3bd478346439d963b82320cecb1dbd18fe74684e08c7b399c73e463b9cca39f231cce671cf518de7328e7a8c6738ec729462b9c2638a2310ce151c51187e70a8e2a8c1f096c6ff41f39ade07ca306cd7103e5182e6a28d588c13350c6ac46079a8a356a302cd171a59002e0058d068c07002c68241eb8c0607ac61e46039872314211ccf5d0471095e7ad8238849f3d747b042439eb63d82050c0a119d908b60508cea801702840058cf0841308b466a40a18c06090c12b824f0142082464f4603845a3362300c22d19ad08e67af8238867b3d4419e43519e820d422ffcf3f06a114d679e85348bfb3cec29a41d79e2e075a2fdcf1503ad1426789850889fb3c4428444f79e1a13da270ce9f09c1098e74e826283ab3a6c0ea84fd1d5107560ea8eb68bb3395c2ebce430ba738c42e6ce1b0a073814280c2071be1096e6e0825a84ab36f412a42539b72094a27fcdb50499081e0f284ff0a0236cc1038dc88a0314046eb44ff89fe37920f9cd8303e5092e6c0824a847b35f411e42599af208c20f2c5cb04b2140c6bb81e51b11140e2818d968b9735842e4cd4b0b8f34d42e2cd1f0b7f34342deccf704a33384123c163199d08ee63a822a82c713ec0b18251048e325c639823a82c7058c66144fb98ba13e661c8c4c84232f3410842659796084211cc265047213e47b5423984723dca132c26509f613e47b444fb84723dc20ebc1d71e5613ec79041d783ae3cd2284c5091e5213ec78f450983ae3cca27bc4f71e4e13ec78e44f783ae3cc2270c4e109fa3ab2270c1d51d75098e13184fd1d55098e0ea8eb884bb097427e8ea684bb075475a425b84b609741038dd084bb14046ef425b89fe37b212ac25504b6081c6e7425b8a02377212ac4ff1bd5094e1298255040e373212ac5011bb5094e27f8de8849b093412982071b95094e2808dd8849b13fc6f341f383e609340f28d90849b140c6cf424b84c6092c0f28d8e8497140c6ce423d84ba08f40f28d8c847b140c6cd423184b608c40f28d8a8463140c6cc422d845a09540508c9b049908b60b18cc6845708ac129824b047a3262115c1631989084611884e109ee08b4108822b0a1116ee30f8aba87570eac49c8ac2899f3c8c4f48f24898b24f430a86d90af112ce39187270e521c9426287eb034e155443184b3099d043e0df81650256043a28ace691cd6112428a452986e614a22c4c373158228ec2944585836216242c243a392420d92141c001050501ee0df83a30226043a02fc1b1013201ec02f43d1958e130c1e843d3836201fc02f42cd8362018c166805e801300241e9440d92420ee21b8c00906e107c655e840d082607c2106c00504190a660df829885570aac56345b98d6e07046388c6f0bde14740778ab88b6f0cac591832c8b6b2aec37f8b4f0df916ce2c781d10e8a241c2df430986122b0a16cc94305b10c6e18d8abe895f12bc56344b7896e2b1a2d8c71d157916be38c8abc8b5b1bec55d45ab8df22aea2d4c71b1579169e38b8abc8b4b001c3dd45a180021f322c8c95f158507660ec8a7c8a1b001440d41df83be1432068c0d1157116363bc8abe8b071dd455f458191762b0212fc00104bd15fe45e8ac08aef000c2bb43f187e22b0a2bec1bf021d))) (q (ReplayFast.packedGroup 6 0x69a280c6650d31133e4f1886f0f55094612884cf0f91094656184cf1de6192c428875e8423206466f8ab90422312c2808403102a09423b1c4cf0f1e206c7138e391c421d8a44bc4cf0ebd17ee26785fa8c7f1e3c31f425d90361e3c12e44f7899e13da0eac78f03a9180640c860084b3109412c41e5903210943cc81e51c19094e2128252893720643cc849b1ad1095621282548c1f1094307422d903208b2104c8190411058e3cc881902c5028640c80a0849b1e642128819049a3962103c819084a1e6410345c78f32206421285c68a3b20643cc851c893320643cc849884631e6440c8425046238ca44ac79910321402448c7991032126c6b1488b90321e64128424790321e64123423b90321e6411d41eb90321e640f5427190321e641388d3c8c0b002c302464d899e19320ebc4cf03ad17fe26785fe8a13133c28444fd899e13f2321c81b0c85190640d864084c71e3c13144e18f1e3a3c27047e390363b1a275c81b1d9109b63f1826d15810e3e2758481071e091411a4885825e15f226dc4db157d220e28c88819a3634923a1c7470e86069a43fcabb0d8e1c9c05e487d834e1a443f5899e81a727a422c40d181a62b94068487b8fe61eba2bfc58116e615fa43cc88d111e067243aca650fdb28ec3f6430395820b1c16a830290e712340b58458868f157c4f3885e867f0cfc1a38ad080d301a455d423786e608da42ecabd14ca18c42d8485b958239041e787c290b31a4449983dc90af24cc348857290a33c0c21348498fbe069a408cef910223bea423c45b167e1172421c2c51c1637bc6fb47c7899e3bcc3e3864b0bfe13f4420c33d0bfa0e5c40b45a78b4e2da4287483f92420e8c1b480a50ccd20f640e881f0339151e55c82dd166a1c542a34837855220c61ba831986320d8a411c7851575180e5618a3b0fb210a2005c8190c06002c3e08cde801708b4005481b9d7a0eac75f48199926206464981191929206656185bb19291e661088ab8884b10943cc8ac08f1f1e3c55c48179ec608e240ac5431999204e560858f121611aa073c0e701c2177a1b3cac709c60d9a408c9c9138e069a407c06704d6068a406c865023e0af2074cc7101d231ba400c8011341202e1b9836a90131f5c21447458e8a2af201ec03d005300b4014480795862aec30d85ab027616423a4cabd0b2e1d22402c38512420af43c186c490071214232447193a611c456141338ace04cc2d641278fe60672039c1270d3901860398060900305444cc47ff89ae1ff625d84b88bdb17b42f58ad28ff311bc22d47f585661fbe1c2850a8ecf162c2b346a9857a1d9c0d3421b8d52189410d477d857a1df23b1ce371c9e39843b147d38fa62af23f6c9330ad91f4e53287068fa3139425c407180e201823e7c0f1020217823e6c6a9034d1f2e0df819c8f933bcc325875f0f8f3c0c78283531dc63bb207dc0fb01d617823e2cabb0e4e163c1ff478d95761e3439185b48f87392472e8e7287ff2aec2d58b570b59099655e82bd054a0ffa0f5cc4b03d50846132803504210ce66fb8e0a80cf2b04033833906051f0667981bb19e91efe734834b1cd519de0d186770f7b00c438047bb8c4e268409c86a28f733b5c776427395821f8c55882728f6f090c12b40af83c618c405747b599e61afc67a47b39a3a34923d8c7b10735107e734841f1cd51ec607980eb0afd03fe1fb80ff08591ebe3ea85a08f5b11bc56187e113a602e23d5c86316f221923d2c55510c51e7e67986b719e91e666d7826d1b611e3e748837f1d2510966d787e31b61108e21284228f17351c3a18d48815f02bc35147839242155416747638c7a196c31f8e890c82098c3b1477f81060c923b8c7230ee11df60d383330fb62d24425477b9242157c43143c7920a0f1a3bcc61b135a1592383cabd0e4a1c1a3bbc58b033903be6388c6f01de03d40d147758af206723b9c13509451dc63948ad28edf398473b406180c215ea01fc03f0d111db615e81a70fd221a23b4c37306c11d9e3ee88488ec71914764875f1db61d867788f028ebf193427e833d0bfa090c1cb82568847108c568475d8e4e069a3acc36516520d823abcd251a751d4e4238b731091152e2c5854a8e9b157c1cf47498e4e16a23a2c7270b3616a23a0c91d0b46157c2ef473d885204d42b847398a7e036239bcabd0c4a1c942d84735827604a42d843c98fc202e642280b910990a76560829d0536163c1e4441988de10620f7c46f03dd1cce56087e1149a10b2398c5530d3e02ec2f1472f8b1616aa105cac30fc21874105452f8a5e1cbc31a89988e5f2af427781310a5d132e52884cb15811cb641a883d0ae103f62b380fd09451b0e56186910d851a5634a8abc8e3f1b9c192471d95822934296471b8f0a0fea38cc4af09ce2af238bc837105e15c238ac0a501520662389c9e908b9128625087430e8e1c42250c73f0e8e1d243a184a115a51c4643e81a683ef07d458081f68e1b067437980d88e1707740ed86668e132af42d885a90c4a165c15e47078c5216c2382c08300fa177a381cab9006203d40674701831e2bf40ca426b958209ac19a830687c705541f146ff93d2120c42f46fd87561bc237dc0f901ee2b4237cc661047d1bde5268aba8deb279c0f146f38cbe19740ce46f18cc2116a375c15903311b9e04180810bbd1b861c4809f06d5) (q (ReplayFast.packedGroup 6 0x3bc2500cac3135615c2375c1610dd516fe2df825893ff172c2e949fd8aba21924fdc7eb10c90cb61968aef065d27e66a382011a9127de1018d1b1a92349446649f592420e144f387eb116a059c43049f3823216421c5c38b013e0d8a4f8c47108b927be1d480b081d303a44f5cc35015a30da4efcd271a76255236bc6d7157d27764498e0e8477130c1d2823b162e12da4edc37313b3027c1b249d7833201fc19249d3967a10fa368c6d10da606724e4c47508b9271e4cf8b7d13410a7e0b08159053d1d7e1a289050ebd1e3e277878e93871fec4324549957e1b542a449bf847a35446b34047808e13d24dec325165e0c9a4cec85b03a9266e76b85351dda3bfc27b424b8d6e1a7203dc12f00f508f6321823c83e7190c21c8d4103e635543078d6b0c56092c1e188930c6e383c46e8e250c8a38e438f889684b3190c12c49958c86092a306c6430c19263e32181f2840f190c10345c78c86171a118c64304610a26144834c93072b0451f842c92ff0b1c1928329070e02724b7c1290d391d7e3af81a284fb0b2413e825e92d70cac19489210ff621a24b4cee304b63bc4128864b1dae225c76784271e05259626081de82bb24a40ae813b034d009e19780270649258e5638a3f110e15b24b0c2b312bf12341ec495d8a4639523d9cd550a3214943d9495b95760a942da4959857a0ccc2a2875292af1d0c55d478b8f162aea08fc55f0f42047a4aacd531a36141a4a9c4750de11d063d48740929f26645c2899a880b3b8c202494d8f5218c439048a19df23bec4dc88a08d5b155c356869e9297167c2ef442f9c2e10bc70c45798c5e15e24a4c4cb098615aa4a3c08107120c92321cd75045235ca050c6430142251467340a1814234024a2ccf319ea2c4c66f493f9c5e0b8c71648a19df2228477d49398cca1dd2498c2d30ed124be561861d0fc224b62b28b85085117be2f785f5034d24ae2ad819c84f32ae40cc871504f100f60b0803c813302640f34929958616445ba85728daf1b5c55d48498b82170c0ce41b9837206d456847e590420d8238fce4d1e0639847788e7711da22f21b7c2c7070a0dba36fcccd0a0633f467f87c119be13ea36dcee313290dbe150836e8c0f157c30346199ce639d4291860b9caa172a1b7c36f06d1181e3d481e282472b0c51d8691024622b430c88488873182c3038d471a9234fc6998b191a610c1e5618a3d0851084e3618ac30d2210e45ad8a4d0aea084c3f281a70db60c1a249c6df09251906561839515a629142c8463f89ce1c7a275c63f09d5138627084ea84a71384320423d847a094a116c22d1a01190e0508d0289d713ac321425b89d63b7212ac255084a096c70048e184aa37f2449c2551bf5098e745826290f70f3c560841f0d7a1ae428a422984522ae243ac08f11c11406044850090af0efc1d48ac310e9048e42b8ac281370444091403d813600f23f6c81d10f51e0e3f68ac68ef721d4563471b870a1dea38cc3850f051a5e38d8abe8cf71b5456386d70d8e1c62334c67b157d198e44986628a831b4c2c5866887430e84143867c899b0aa434b428d851a2b0a0f3c00d03cd054e26584cc807700ec0a9443d8a8210f2450c44311410a0e1d382c904d20a0a2bfc57f1581249e1d082dd050e099a222c6d30b26161c3344273888a281c21f4221844209ca137c26d156209ba035c06900d5140e30085028b4f169c55e492587660ed40cc49238daa154248ac25f0331244e219825e91f728ec56348f98fc2293446148f78cca15b247acac7110e298c3f648f188da116a476ce8904c523a62af869a91c3238456148e58f36052a471c887158d2386348861b0b21237e30a85788adf292c2b743ad875a0ebc0cc40ad815a2ae246ec63f0c81054e04d81530051236e123888b08061f0466f47e39ce607563f18e8703a921464df8efa83ef07dc55e47cd8d5a1f32010c021003e03bc55c481795863b3476b8ef30c96193419e8817072e17f442884fc91b3385c5968e188ba7174c12e48d78abe218a2d7c5a916ba16ba265c4cb157503460688ab891ab2af46988525119b34ec6a840e99572312c0744205958628f42b841ff840a07fc56848c98c4e279c34e8b670d4114666ab85191a6234ea462c2cb09ce10aa343c691134119561d98686887b195429d4435957a13bc21a43e19df23bec21e83e0838f351c3a18d488387070c0e38ad0918301f42bd40998132026c0cc48a18882068c4db88a0917f39dc7818e891de2098c45ec4eb1db522ee3c389cf0add22e601887888b772b0c2dd8564916f18d42be4115822604542c8430195820c1c5738300916b268c5af899c9167020419548ad958628ec49988ac80d301a455c48af8daa28fc51948ad8b222d642b848ab8dc6299451948a992161a44453c003068a068a452ca3f0acd228e041808105cd228600181a6913f28f451941f9957a07e457481f4843f279c10f480995860674332880891372afc3cd865091332aec08a81130ace28f4561481b823206423c4c7850f12063a091c12302b215f208cc1190b762b0a3e4c5171c41072642680b902be069a0e0ccf319ea07040e481a28f1f0204192404b831a012c0c743998abe178a166c07f059908ee56384c3073103a60f5823b01d2316a36ec2850ed119662e186590ab61b72093c9e705ae049c17d475f83a6) (ReplayFast.packedGroup 6 0x15fa25fc4cb098610b223bc62b078634c469f8abd0a4a35547678ac31dc6395469288d51ada26544498e0f1c4a290c7268e610c7a237454c8d671df23bec11e89b9088637dc4538e0b1cee388447687c283bf11dc25f8377044e077a095c0a902552bae2ce85408bef31c463785f70bf20e42574c6950e0e069a570ca3f158d125e55d8a3f092e268409a813b093929ce28b8a98815702ec055869c9337149469948419c1639dc71088ed108116e666685b889bb3be477d83cd0886110426e4701800a17ba0cac701032a0eb608c842882571c541d6812a872f07544cd83968943351c2508d488403351c6a4820114e51ac64d587eb134513d60478093092e21620a7c14f0255123e358848e833f067c27a4a4b871222ca028cac705be274c34081dd00a121f604b8091012a21f2420c4e10f87103c52887c303a9146e6998d5112aa2b840e342039a8e35240e382030402146a3e3cef10f8e192c76b8ecf084e21024ecc38913b106d60da8a4a95cf096c77844b38ee2246425948df883e07ca364c6c911bd099e1d6826695c71fcc1a34ae18f6a100a56fc7fb13791f263e48a5095bb382c41840f998e203e46374adb815a08fa558c38915612a5e7348e6b06830d041a48ad082cf380c28b8a96813b0b1c04e832e82a3059c0a845b9880610942dc8cf295b302c41184ad79ad6265256ac1b101b12b3e77c89af1df51d7e1a5875e959b33f452249d78432275a565c3df19e920c67108a5085430a844184ac983a617ba562c9a9134e1e842af85e301da2ade10a8690956b0b7c3f74ab380d21cca0e1ce691cd629ac1a4834103852ac603e8324951b2a3477d47999dae23b477688bd1dfe3bc427b8f0309fa1e62557c0b1118122fe71286371486237472686451cc222fa556c4031a4d2aae02a832504471fec1114aa989c207542074aa78f4223a2552c4030a0d14d629a8396954737e4705475f92161d7a550c7fb10c12a7e72e8a9d9c4229447244a019476280254dc691133d07466798cf50382074452d4a999caa34fc3d98d6b132a224c69d8d510c42383c6b38e25047a290c6fb8633152f382c3b148bf917e225a54ace5d0fc52a4e6b3823c9523100c6938d3a90833c0c27e8840951f191445e87618ec2225a546c4410886068a3edc29b0eda069c15e8b790fb6143210dc79b04352a2e3f08a3b01fd2a2604f88368f6f155c34f46199c96397430c87b71ce5292e112818e91bf18bc46f40d9909206742ad80d8927f156c076445f8b5a16ac114893e8257076c09542d188be0b42523ca4b148e2b4a543c8490a212a160ce85c78b3e1502288c7a109b62dac28842c58b0a0672103c5c7040e17241628dee950721240764a7d86ee2b423d8c7270f6129ee2e285c894f305340a483f6946b23cc2bf4923958e28fc491423b958e0b4c11d44f1957629342784a0d9a8e28346a445398c6a0c4210bc217034e154c29c43f587f20fd42658a3485270b7c149473f8e7e2b4a53bc7e108d5297e5b08a5e94eb2b0c0d38691025a123a530ccdf112a2982539ca0d034529c648f891907291e660eb85350f3129ae3df81a314cf39a41a28e6a94c3100c40a842494bf024404a8a54914f39a473587bf114e107a510c08f01262952090c121144128063f0842c8fbf2b0c3ef8a008fb31f643f985a08d6f1adc464415182a221a252dc6b70d7e069a52bc7f310c9295634889a307ba1fac31481a69413351c6a84467815602ec34f41378876119c039c13700e51ff649086e68bcb17940d344d989b21ff24f5c5c70b9126d673483411cd525a64d989b515a524fe08c819291b716741bd416982d205344cf486990ca2d2c43448198ba609743dbc3cf1c7d1e6619e83970f6d190e05b869c8bfb17f41cb44bb897612fc56844f985be1fd2020c5610081103e2078968884b28244f588da84bb24fc4f58a090c8609742128799103213e474141f3927e103c0f94817881e205a128c40f04a11f1e20787c68ec724fc2078762842327ac5048210912f103c44b45c9927e17220f2ca0913d6190c0f2449b93d6282424d4633927e18ca1e1c93f0785058e4f58162849b24fc4f58a090c8609322e3c9eb1412171a28ec9eb1412147224cc9eb1412126244ac9eb112922464f58a091121222e4f58a091115091e4f5824683d727ac0f544039412100a138ca0913d609c2302ca090c09002e504800b1a2e34ba19ec40f06790e5e207839694a324fc71b4a4f94123452522ca091a25290e49f8e388bcb1fac3628b4b10c90ff61fe85e4948324742aa876c90bf24742ad885e90ef12cc3f58b4b1232219443b877089af2b1c25d84d7096d10061fc8401096d11e63fb89a285a311e4168830a89632b1c25b8b17096128e61b08af706d11d76392875c946f044c2be4a358232159a118c3890771081e504893f13d6081c2e488d90461210620785ff108128c63688696945f001c5684a2d823224a2515ca3d157528a62af80ed029515362a687388b7b16f411e43e589960f943f08570944f044c0c64a21822215f246cc8d91c05103e2078f4b14de3d32207c40f1579284e6a085188ee704ec3b94a0d8e56080c55e43158ace0c542d6412b822604aa504cd090dae342a503c4750d19220e55e8d331a7e220a4e9cac705be139c56389d3095d281629e845a93eb157c4fa4a03917a)))) (q (q (ReplayFast.packedGroup 6 0x260048abb13d200da004c193157e120c240847b05be1bdc3f089e9009a157c16f870b0fa20ae415d868108aa208455f867b0906139c37b87e113d2002416f870b0fa20ae415d8681089611544108abf0cf6120c240847b09ce27a4490817505ea271c11b80ad0e2a1e8448e802706561fec041880d075e152c379417592421c2c240847b05be1bdc0ba873f010225ac1bb852900d2231c55788b3037a10d20bac92105720b7c15d86810e1611544108abf09ce1bdc3f089e90f42247420886c912660d544eb83251092221404181150bd225f417b400990c60bec15e87fb0c361e8408f800900e60cd417a84a306521d3c37340099042218c15e861b05f61fec38582df09ce1f843d0811f00e6197c32e833503ea0d6c19b83d30cce01ec44285010f42218c4368a1512761994004858b02e907d631f86c91091013632a850b1242157c17d851f103a013440e87a10abe1f840b080a908b624c418c847108de14b42c5883d0de6185437d82da809b01340ac8715033224c418c81dd164e0f4a026c7fb157e0b7c28583890f42157c49084e708b611cc1d68931015a1c5437385df03b604bc21a81f511ce013425d43ad88de11cc23882df0d021fec55f850b0f42157c490867b075a1e84273865d0de621240d8858b0a821b9c0cc857f0d16076c09789bd08690eb608f869f14f21c5456d81db110a28741d64a798632244453c8b250781147e3d0855f12421c6c0a582bd0de2186c238846f0a3d2cc61d78b2f8de62032596c7fb11960cba594c38911652c9e034852c964b02dc0d349bd868225be02681f48df7042c214451f8aca04e44b7433780d2127219ac6630b8e1bca17bc0ab0d2105d608c87a10e6615fc24e8899121e01cc0ba878105a212d456988650de6147c4cb41bd84660d020c9cab9157a27a455d803785be2afc59083550d922bac57d402786e6259416f84e3137a0cbc013809d01060cdc17a833505ee08942f486fb0972032c01b8031032606f40d140b3829a24240d382150166272c3a948e5949a163c4ed896b0afe03cc081855f0bd2178405683a28dff27a424182df16421e6c285892107122bac2af86ff11ca2c1e59180ed015a24c2472cb0711ca050c3794a358b1e28d2591c48701f615fa590c79b1042142c49083890abe2c842ce85c10bbd2c862af881d1641072607f81c907ed2abe15c8aaf0ccd2c1e3cd886311ca0af4378846f160d2c8641e86f308a52c4e15e86c50aaa0b3a503ce551e160554503845b1bde11bc6fb8b1284c739cc1314b1f9396269c2b84b1d8552281a370c2d306e61b8422884e705a60dcc1c486e111661c2c17a84b895531e845544b1b91c2383a02fc1dd00bd2c662ab8864962f1fc43794965844e2592579cabd0c4a1c945794b15939e0c2a589ce0b1d9a1d8a587c16d0bbd15663cd865f0ab2078a3bac6f30ee92c365a9839a961311c423a846f0ae210a409a81c8800f001c5694b078c4a10ec34e813912512b261e18a45159122ce27388b2960b0674352861508512bfe0d286f315fe063a581c6c70eba16d2528c61914a12c06282871e95f71bcc57d819c95ff08a450442ab83b60aaa57ec1dd05552bee2ae879b03c52be6318880088f3298c23c4af78486095a40dc81b0acd297e52f887c94132afc363879b0a6500160028a0888cf119c0d34af387362d4c39b4af182721592577c8d515252bb663885ef18dd2b9635986b515a52b2e2c787cf0b552ace0f584fa951b383c545ce251489035616f80d48c9f31c437d8c6e81ab138c25740cf81aa033c32780690e390fce1f98ac292ab398c73b451b99e6071467a40059a662af428d800512a92a1e5658cf294df3be44d78efa948733cc52d8cf48c1b0e141dc40998026005404c42558c1a09524c7c98f04a9183e306860e867b263c307424f867a093a121c33d048518ce5218632949f290c7274a4594863932116c22d149d02860508a4e932b35b44ca4a0199fe2912279ca6f09e62af23d8c7b1157921d65438abe88bf0ffc22f463d8c7a2b023ecca01158114462888abe8d9324d43ec465995162b021f2c47107c90f0623a847108de0f041a14501812621d21d7c0850a01053e1d7814e84fb24dc364426184c209f21d0c81f0cb1026e1da809a85930b241d0411b8232046a30cc61910b50fe603d83f9110909665598258945f1e0418549db86e61c724e3c2d313b5154e2a985e28a9f153c39c470198e231bc38080ee92d325a477d4623935a188c4e34891912209624efca8d1df126ce4d98efa912f357454947fd957a29b43cd8a2e8e7f0b7c4ec471f8ffa277a24dc6451c4a225c521871e847b126c11e444f9a8e3524227873e959318dc73088dd1cee23b4547cee315863b342138a8e8ec319143b0440388061412559cd1b11212aa62ac869a94a323b455445a3957a29b42d187a9145f18c42d349b5936a28bc28a419183262b940c846df8dbe29122d9c5b3061525fe7118a5092d71c744ec44b58a8211140418422827704ec55d4423857a21a44b587fb05ea0c942bf8921120a12d4431413b8c36159409d85aa87e7108c1f947fd9336354225dc97f0ffa02721f9c4bb07e527de03f8ab30af50016201800513ee07022dcc4030b7233d22b9cc7118de2b2407743f9823215ca1f9cac307f22bf41f947c3949a159a31ec58f1216) (q (ReplayFast.packedGroup 6 0x6f646e85051bee19146a88e0b132a20c44498e4909be39745228e731cc2075473b8798832729ac0e187bc82572afc4f4800915860e9455d848305be2af4590867b157a1ea42af804f130a262439b826510c904162658a3f0801013e55e8aeb0f361a543f682f680130414004804f075d041655c845113d20efc1de8abb0fc20e941d58a4d0a020cda027c485091a27a455d804f15722afc3fb891d0b8e0bec2aa855b0d4a1fb40ce81bf0c46041441082b90e16199c3b68715059a097a082c68d08e211bc31f404f95720b7c66682090142002c68d8d2908722aec58e8def1e161214213848d0a2e3b8c701848b08fe1f0473f87e113d22afc6ae833d0c56013c23f848b15760b7c55f867b09ce37bc242848d13d2112c15c82bb0e161a0425c8933020a2afc15c82df05761a0455d8a4d126622ac5408a7f14ca288441086c90cf6139c0aa87e115d604ac55d8a4d0b1e21fc39382290ea212ec2d5412b94aa0af4589880510d224643fd819306fe2afc3ce82b905be0aec3408a6512661c2c410867b09ce055415e8b13100a21a41d1883f0ff60294095810f064a2c7c08a80830ee225e4390419393ae212c0df8192820b04141bf873f0a2e380c66682090142002c68d8d290872357419e862b0f82316c0f58503159a220c56b88931c1e38943198d331a4a34ec16f84e70e1612e455d8e55084e3b8c73f8c4b03fe024c0468095083e071c31b8d51152637dc7058831149e398432d88ed09c219140de866b098212f4766864f117a10947788507048507fe1bf82b905be0aec34089330e16208455d8abf0cf6139c52687e103fe08141bf808f10e22c4c434883f12e615ba102c6910ade199c38a883f07a601fc589806903ee025c30d85bc83ff0ae416f82bb0d0224cc3858abb157e19ec52687e114661ac40ff8abf05720b7c15d868115020dfc486890f1266139c38584b910421b2452681550fc2023c43887190aaa05d4589886903da20fc3fd80a5025602b40df810f064a2c7c0ce811901061534320875b0be217a20ffc1a70a0213d40a780690a3d041641086c905760ae455d8a4d0fc2041404788710e3205d4434884b0ff614fc3e589d6820b07fc087856f02321a442c7810511f107fe15c86670e2a0b344fb404f8d1a142c238847308de24841c4838103fe316c0f58503159a34946a0851915ae224c7078e250c66013c28b8e03163a37bc66682090142002c68d8d2908720cf431587c10a160e2462d81eb0a062b346928d410a322b5c4498e0f1c4a18cc346846f124211c455d84271cfe1f84487837f06c202b412b8d331a7635445498a071e7224cc10283711589013e0278a4d0fc22bac12b84350b860e5a027cd331a7635445498a071e7224cc177820506e21fb430a8849009e2b12332c61b0ac918fe52687e1086a0e5a2e4c2df16510e5e3648b0484af1f8452687790f3a2bac21a86c9162624fc5824105820a16aa121cf030b7e13f42e281d70b92090c30c839704ad16f63a185aa8adf0454087451f8cce1c541e944bb823218540c6803501b112d64028236875f2ae40048abb13d20b7c25a8abd15760ebc00444b58d1a142c238846f157e1f845268779157a1b1c575879d0d2a201421ac81d103e2c121d7c8210d92112c0aa8abf15d60d540ce86f3109214ec01a8afe801300241d28451077e0ef41d589e9157629343f08501066e2ae21d6c7fb01060ca219bc2df157e1c5428583550f4224c418c871d11ca162c41e8804866b16742ef42fd923a1d3212fca4d146908f63fb891d068d07d62de899b0479064e29f819c81931e8432e86f31092252a059c787061500de48e855f006e171c58b82fa809f1e1c53f856e806f1e8448e855f0295002655c800903260b7c37b89e9157e1fd40fa82df157e1bdc3f089e91042115415c82bb0e161b243408933006e06f41b9873f15760d5433d84450abe1e8442486f301da1a6c490863506ca1c5456d85330afa29fc3c08a71022900de15c82df05761a0449984e70e1612e43fa88210d922afc37b87e1009e02cc3358abb06aa14045898037123a05d2059c55f157e2aec16f87f510421b241aa867b016625ac2c5803681670d5441086c905520b7c37b80370b160d5436488490e6615fc48780c90f42139c3fd88cb165a18fc192891f109e020c2a085e90de6047c05940c990ca21ac15e80c9119107d628589210712157c3d082fb073e1fec12f81f516462aec16f87f50a1624841c4855f05f61fcc55f84e70dee0d5442482fd107a162c4ed87330632243c05487150d0205640ed893306e2116c25c8ac507c90bf633d83551242157c17d87f30fd61c6c40280371192162c06442f78de6157c3d082d7006d07d616f850b1242139c4988715015a076c37384b905ea0ca20dec2df157e1e844728aba82eb162c25a404f92662484402871b135a189c2af87a106e2268434e843b14a61acc58a8966809b1fec3fb8946806f2124379819d023e1534013c2bd0bc9002655c8abb03262afc16f86f70012163c4ed873f0abe1e8447280270e7e163c16f8abf0cf6120423d848313d2208422a844b05720aec38589650d021f4417e84bd05ea00dc490835b07021f3c568845f009e034201bc58f046e02b438a80ed110a247448f811911320cb424e87870ff60b4443240278a160c6449080ad01d9) (ReplayFast.packedGroup 6 0x4d419941679c0623840b340b185c6184c51c82b901611d0608685908e6b1fec04e472b858e27620fac49903e91c6669988908dff25a477c4599923a166447546fb87560e942b646f7873a121423042579bde095a376c5ff0bfa2bda1bcc37915711a663f986988dc329942798abd01020152349c71506e60b1c1b0463f94ca165c3904623957628f42d5461790de278c432461387120d92307c0ad063517562ea8ac28af30afc2bc45f1878618da2f3c03d0331178638a836089e3162c27845bd8ee216c22b7c7cd0d4d05ae2f085e70b7a15bc4b083a902d608622b7cac7158628ec2b78aba8bcf1784159848d10e611640b282188bc32ae415987ee8bab29342b745bd85be1fd455c45b98c2e2c0a2c1cac313a21874177456f958627444974563958e1b5451f83f48aa3178c07684be8a33179c5aa85e089eb2b0c4e88613127a0bba26fc1db021d0a2e1458a8488bf05ac22f44d98f822b32267cf0b09f913064288ef8897f269c4d48ab6897b05544e444bb9a4a12d64668a9288ef26cc77c445f82ca06621b5c38506d5114617187ee884721c438c44139a3634945808aba880325043f643f58ac62e242a843f390e225cc43443f18b062d542b440b5958e24cc05a43af9aa226521d3c9a316c2267a1cdc10708510e5e4498a8c82cf383c72a816687071a4c55e4381806a1c321b6c36d07020d921a4cb1d106e0ef41df8714859b349416643378036006400e867685ef389431942db8b7e149455d424d849a20620b3cdef0a2e37dc712863302cd0b367018d31157a37bc53941f18a1e07c42d842958f3e1ed401342579c06145c53d41f181e207c2127c36d07060d92121ce6b069226d211ccd2511a9084610c88c0841f133c10741fb8712027c1b241f19342200439a81a6839b20dc15480a5015228120e1c2b9074e116a0dec2a912a506b653f87870ad106a62cb839a82eb316c2dc4143849e08e209bc0030d7e073201bcab9006e04dc24682fc826f0b7c01b8009158611bc1d2868d035a2afc0d481a502aa2aec33d8137029e08142738abb05721c2c333871500fe0a541e981fb00d2050a09bc03700122b0c23783a5090a1a34785848d13d204da0a1c72b08bd04de55d8abd0a4a333410480a11a3634a46988d3f1aaa20843e0800b08720aa415c8def0c1e03a42818acd157a1e6c56183a5157619ec28b8e031aba04dc42e82e70fa60a94393831d10d22c4c2f281bd0fe617542a68a09033a1bb414c413795860e942378d1b1a4a39fc55d8abd0a4a34c47718ecf1e7211dc54c8e3f1df23bec26183d113720fc427981130e921c5425a40518d7e1a72027c2bd163100de55f8ab905be00dc5958ab4806f0bf40048ac3074a2aec4f4867b006e132c51f84b1096e2af42798b2109d21c9c1528136806f002456183a508de2aec33d80371e163b8c4f48ecf009e139c028809f009a1b842e482310c7a208443481f10579014655d83a50cf611bc4f4855f0f4207c40288821020a1bc4285816102b20b5c490883d05f606c43fd891480a31e842af89e902861e842af84e7074a27a422a82b90576014438588c5097205d40de869b0c6a28dc38a866700fe0f4c034857f0846242c0e184868287142c4908b071009013e55d83a50cf6145c7018e7f199a082466f8ce70142002c68d8d29087211bc4f48abd1a621494590879b0c6234fc6aa804f013e0e2439f8837046e24446f787b10c1e03a427d8a011a4a084404787d3079a3ce40a14211957a2aec15e8136840b132c51f84b083ff295c37941f18f42157c55d8073023e1adc33086f108be0ae415d80510b1606f20e1c921065506f632f86f3057e1fb20a1cd5d153104de57588690fe60bda027cabd0a4a08240508d291a6234fc6aa879b0a2e380c66f8ce7001610e41d28c5b0abe2bac30385590d2a013c0f586f10de60afc27d82a902863ce45008def10ca34943078871079a2a646ae412b957a1e6c3638af2820b208422d40c98abe2474064874108a6212201bcab91e16002456181df05be138c240847b08de0e944f4812b157e00dc04f873f046224441b684550e160fcc25c807b155e08943338069018a06c425f818f0abe1e843ea81c50de61a7a01bc2df00122b0c1d2846f15762afc33d8105090627a42af87a1006e171c48e82fb0fd21fc447386f30bbe178408f82db0d3e212405d81071596069a01bc03702562afc3d0855f00122b0c0ef83a508de0b7c271848108f606f401b800915860e942378abb0256077c16f810509c6120423d845505721c2c462807b0e2a199c03f83d300d215fc09b41bd8caa142c378838105b60fcc31a845b02c205640cc81dd00fe25bc14a41378822104c0f889bd065100de0958abf00122b0c1d2846f15760b7c082848313d22c8437f870b118a04dc51a8036826f00244f48ac3074a11bc55d848302562afc16f867b020a1bfc15c82bb00a21c2c22a807b0e2a199c1e98069026e2bac20286070ab229941fa82bf0ea222ba09bc41b0902077c2af87a1037a2aec4538a6b038622e409b41bd918a38fc28b8e03199a08240508d1b1a52337c6738c5b03d613ec5008d251a8214640058439055237bc307862b078611ec26c864f0a4a0d4c73f8ecf1caa18dc10881bd1576149468d8ccd0412337c6738c5b03d613ec5008d25042214146a88a931ab9))) (q (q (ReplayFast.packedGroup 6 0x2e63fd87f7065902c608b81b30321028e56388791245009604a809315d9001e1d28ac30fc20eac51d85c7077e12ac1de84a90e2a009405880071042199c0d88699033a2afc18f80b914222a0453f845d15861f8451d85c700d2018c3ec8abb0146243430a87810c8102e651d83b91466079c2bd8a5d14a601a455d80a30fb21e0426a4007804a0b041df83bd0e2a0e945618a3b095612a449885e10a5a01a400381b1107a0f4c55e8abf0dca299422e4007804a0efc1de871512620e9456187e1147612a42f0835f124214b405883ab0332001c3fa82b70dd600a42b0807d0b221d0c55d400789521fd4003407d92e625b417d4007804a0efc1de871512620e9456187e1147612a42f0837f01fe0dd405c83ab074a2b0c51d87e1004a0efc1de8715126212a42f082b703320d7c490852d06ee01f40588abf0dd60c7c0148a330ac22a0453f82fd071a046c06d87550ed6001c093411b95862b142ef859101ae07840ce40b993a2048c1a1407d877e0ef438a8231077e199c01283bd0e2a0e945618a3b095612a44ec821100fa2c9a058c0b1035610cc01283bf077a1c5425584a9074a0eac40f82c105520f4c55e8a65104602e2058c1ab086600941df83bd0e2a0e9456187e1147612a41d5806900c62aec3ec852d0a02008c1b0875906ca20841c4816d0ab6097c15e82ce804b0efc1de8715074a2b0c3f08a3b076212ac25284a90756287c4438a25142e20dc3fa828f035610cc05c8069113e009455d88070baa05b4058838902362b62147c87909262afa0b6c3a5035610cc55d85d5157e009403484a90fea207c56187e1147612941d5855b0b8605b43fa83bf077a0ec41d28921081a046c1b2416d859e21b415e811d01da12443ca87a70e2e243c1ca411d820603cc28c411b9556115c22680c5018e0a3c025818d023a046a05ccac30fc228ec2e382110ab60f4c55e857b0106207c56187e1157e1e742e185a90e0a17a4011891f02da040405c89cf0ee22aea249c3a515860d5455d445d8af60f4c55e862f0f3a144a160c4a909560efc1de871505820e945618abf06c20dfc1b987d900d215ec041807f05cd0ee651d88ab00fe2af2160c3bf077a1c5425482c1077e0ef40cc81ab0e2a0e9456187e114760ec41d5888f144a21e4228888d142e087418c83b9106e0dfc49086eb00522afc2b082cf08ba20ec0f0842888bb00a42b082cf10da06ac56187e1147621141e089cf0e2607843a082fb06e224a415e839512f2124c3ca893901f61d3c3de42c186c20dd41bf83a515861f8416083bd0dd60dcc1bf83a515861f8451d80ff075614a458483bf077a1c542548abb0a02042422e883b13d21c6c1af42c190960e94561837f06e61f8451d80ff07562aec28082bc82472b0c4e88545024508b649082c105f504d61168cf3014208246668b1119e902e605c813482130dd408441f583ea2aea3bac0770ee909c644582708af301dc2bc404f811e013a108c00d042123365818aba827704ec561488990420d7a3bbc46f0eed1b8653186e08d3324d434c461385c6184a1bec37d12c91d9657e8ac68b8f2c7c56142ab85562b1a2d7ca351581035606a8ac6835b06b455f425f84be2b0224ac9e909290eee1dd81db110910062d78abc878b0f1456342b5957a2c342d8403f856a00fa1f8c3f1157d0ade4468400807b0adc01e43a39112171a011c3790745006600e80190381007e011801f03811b6607687cf0eaa1d942d64623947a2aea1eac6d907aa188a16ac2d50659118e22c8b0b08c51d0656189ad0e822682465cac3126628f436144d189e61342023c049008d230622f83ec87eb0fd456348b9904221420f7c3a503dd22be4388576914b1b5451e856a913f018c5158667126215aa43fc6d510e728f42b64861922606620afc14d02be2182431cabd0ee21b1c1c144f189e22aea42ec15508b92146238845a909f132c51e84b0909b198455f48238d9a2aea40cc7fb0fee0ca2400c9e7129d1fb673a81d48fd301a441185668f971b5444f47bd914a2aea2f3c61d060d0ac615885e681331e1c1ca407d80fa02623cccabd0f3a169a3bac62d0ee91dce07e8773034d1c7e69288831a821eca198c4ef066119ce08c8229006a19cc0c6427181d218046738acd1a4e09c438f8aba8ef30ed41d987148eef11c4177476d85c6027c1ba86128ddb3c0c332c4fd0dd9176e0aa846f038510d63308458875b2b0c55d87730cc9068603480630afd04363ca831a81d703ac079857e821324441b981c881a712141d88460800f0b7c2858389124205541f687ed06922b0c3f08007021a0b7c2858389124205543f68ac30fc22c7c1a480ad01520294219868d01a611c42148571135204243ce8795157a135418584e7109a2aec21a854b0d16176c5504109863604241a080ed0b0a24aa086c7690632244429680ff0eda11c422e868d0e2612941d6859107ba046408681070322201441e81a103621a2421943ad935a1a4425f82bd0aaa14641d688608edb2b0c3f084290ae20d0c348853f0e862aea003c74d05be142c1c4838712422b0c3f08155163e001c2948319015a02a405284330d1a116423880370ae20bcc4d483f70afe13543ca83d506831a4425f85550bc5001e48083411212001a121c2431cd11d360aa847f08d311a422e47438c2a1dda09ac4290ae2) (ReplayFast.packedGroup 6 0x1802308cabd1a6214943de40878d8e021c32b86110af126be0058d2b08711ece6958d3f0f6526ae6988abd0016182421c85251a3a34a24d0c9e9090a1a6a4cfca1f144a267c43c83da933f2afc5128a1f098a17e224cc65d093117e632e84da89331e8409142db89320b6a23ccc710bf231ba176c9e9090a0bb2094c12908f11f4638587d09337271c560471986ea0aa41b1429f82b20a7c11c42db85b61c624bfc2a9054d131655c84c512df0b7c3fa496b85be24c438588f292d32aec36a883d01b60afc21584b91586132c4048929139e15ec4d589a910d228bc3b94775823205540dd866d12d5131605685c11572170c15f896f063e21243ba862d0abe2d544f386f30d4e18b455c811912d205540dd866d032211bc56184c5157525ae237819092d32ae4056896912d625be40e82b715c62b04490823692d72d542e088490de6048a4b4c2b3156925961c4823692bf244439f8ab892af279c57d43438dd60d0a395c3730e55253e15b819c872b065c1ca4891949a29da3d7c385046d15be72a885a81230244046879b0c6215ba3c5c46f02aa11821cdcabd069a1e6c1cd406380d2018c4c18aba85d716fc448878b0f5d037606e82ea928f2b0c51e89331196069c5ba8500927f2af4363879d0d2924f60d886668cc319842304939957616ac2b3878705a120063188800925f005c0078013158e10cc47244f18da213c22e2c83112fe23642e247318f761cc40d348f38572199c38a806307a5225e29f884a9103298c43f47cb933a103a286c7dd0a1a241419d8ac08d8b0af416789e70aae1b12397c15503c109467668ed704a11bb60aa895e8da72b0c51d85c688cb0aa423244198a7a1062344c2bf158d0b2615c82c88c432b0c30a86ce88fb025c4ab433f9cd2240473541cb83960cfa234c8bd0dd9091623e8468831f2b040c78036846b091411a418f84da10b2019c155006611d408b81a5031d187e1c482dd06bd166666f8543125513ee38f8ad680972b0c025818d115227ca1a7cabb149a0d3a253c8f30b31108623d848115a1106e561839d08350a1e2428925050e1082252ca610a0d10561d584f3094a0f12209c39508290d3e55d86d30e5d098649987ca835f0dcc2f041758c3e188446c8e0e80af2aec44b8c5b03d61b7c2098ccd02ea055444b8c5b03d61b7c2098ab9199a0824050800b1a5610e425388d5122a095473f8769156a0b7c285855f069e24841c38c4b084a31c463780250bea03dc17d8f0b0692220434688510e9a0fb40d7847308de1a2454b87eb05fa232c02b85731caa3ce4130892e82eb337c27d8c4b02e924be71f85ba91ab346c38f489781d21b7c44b8ab91576346c69288d5013e199c118460793ce181a496c92105be08e245fc0e909f5114e32e8452912f003c00b80569103118c3b4c2b90576015a38ec2df128d07ce44081f28c1b224c3158e0f078622fa25dcac30fba26ac40344a7925a225c4968049157e0e9456184a709762aec006866706be24841b087a100220d5456c8ab90ed220f42af8ac101ce162c38e44bb894e24b40d583a5001a01243338abf06be24843d08ac300222b643068c5b068e07ac2af87eb0fe61b7c2118abb06aa071c19a8d331a36357425d4005800a2a4a496c0e90dbe0ef402b489781522ae211cc6670a15015e11c889680a7014c02b832e847319fc11c492b99ce2b3219ac849066a067248acad71ab9201e4038ac291ab077446a88968827104c5498d5c809b0b7c0264913925a2b0a47cc55f123e27b417d48eb86ca093c53e4193952e08940c948e7957e1e841fd48e5958e19fc14947bd9a7e3552360ce030a2e2b721b3cac705960d9a35accf319ea1aec3608ad28adf194c2b745758aea2b0a2f5c62713c21ad435342d5858e0b522ddcdef11263b3470185171c1e18ac3de44bd8dc615aa151c48d054612f20cbc1970bd612fa1dbc3b7158d15d608c85bb170e15d22a9c691097e154a0c5c1190315227e1498ac686e315541b8488b92661ac242ec48305661162422c1a70eba166c39040cb81ea032a411cabb0daa128a403c57116b615d23dece2515911ebe4fc87008f4b27a423042ad89860ab23cac4c30596139c25c475995820b1c135456593a21592278cabb0f0a13c2233c11f08cd0f7e67a8cf31a8e3524506874707bd1d5656084c3101d1d164d78928817f03b42f180bf034d1d0634889330b211c5e31785be8e272a4c6a8862f941a18ba376cef10c8e1bb2382c82106311bde4908364890f121c07d846a81ff03fc1fb8903034d0ab627182ac876f138c1db40f18b6203c4287466b85a619aa320c53d099918be29281c7157a000c4fc81a28c531a5438382650bc908e655d8d1b0471179e5268729120627040ec45a78ae211c442e457b88e227a42304561957a13cc31885a68a531d1415e45139242170c2e0855f024d0e6e15285b080770aec01d410b82160e6a255c4cb141612da254c82107d9124e23880d28923274412f445d815a0c641b98ab8877311bc37b438d88fe122c568437190e20b3a1a1c1990a7a28da196c2e3058e1dec56042c190e21e92144c7fb05110a3e41e87ae84bf179c5614211857a1a4431489a483cf1e6c1fd41e1890a0ec423041b389de275a0b6c3b508b1048e2af89e705ad036e4f280da82370db455c4117855212f206dc91f06e1)) (q (ReplayFast.packedGroup 6 0x21ac43882b71582130c25c84f3028a0adc3ca8ac0828b2af43ce8ae8813319fc55d8abf127e069c36b867f157e2af43ce87d28117051455e808b077e02645608413157102664a087f30112267c147408b957e1f5c0ee8145157a02644a087f3010a0224045881d0d9216845608a1705c6139c0aa83e70d922b04273842b03b6104c55c43e787ce11c42bd84930d1a268c385895112d10f9e40e86c91582051455e87d70fe625042d08a0b013210a408c8ab909be104a108cdf909fd07760a28abd013207741088ac107ce104c55c43e793d20efc0b281db021e11842bd811907ce1a643eb8a0b1225104e000871512d508464a087f30112267c14741dd903a1fcc4388868828b1a644cf8ac1028a077410884230002144438a8ab88423077434c899f1582289400084130422105c55f42118d32051453289410fe6279c1084511846e2ae220bc59714ca13143ce83fd1572040438a896b0b510846108886888271a641c48417157107762888b4b0d2a144404c81650d32051453289410fe623cc429886f10da084445a8885123e165c4e78493082607740cb87970bd2131455f48f38fe6279c43248b59242105c55c4885813205941df8699144a05145058a1f12821fcc48f886d10de214c5328abf098a1e742048abb0f0e1e043148a710826076c1fc46958d3205143f988710aaa279c43245118d3205143f9834683bb279c1d3409983ba02244f38abf0f4222d4262809907621fcc042808b056e20740278ac110d219ac169886b15862aec34c86d5128e287c34a85110df22ae44b488f30232221436c44ad85520dd42f041dd93ce157c55f84c50fe61b5c49a84ad0abe02641d887f300021c2c0ed81dd0dd62ae422c822d047124d655e82e7126a177417d493593ce157c3d089410fe62994318869d134a04e440e8869057a165c31f810107f923ce2af87f3086a08b42858ab8916b138c04c432394ca0c8a20bc99f133502664f387f3010a105c04c8ac3116a248416f8ab90a161c2c46282b7158122d64f3855f0fe60bea455cabf0daa1a5a04cc7f313ce157c4a0869905f623e450f8a17144a246445a8abb157e13143d0858d0cd20262364c99f0d9120065328800913f141c5528021150d206e4f389fc8cc71f5c3314805907a201240bc55f136a0e6240acef9138a3bea232c47508c91b7605286dc8b331f1c2cc8ccc8f9b337c4e446ed951626f422fc8d91c15085e3d08653042d0cae27382df06550fb655688150a050ac633383ec808f2ae416382e315760b7416f8ac715820b8422f86ed157a020455f8241147e123415982b108b2105402346ed858e0b8c16f8ac715761b3456082b30ef61bb456147c781d22b345008945117d1a9668d86a515751b8e3d0855f01f51a964df88f30a4a34cc55246a38f12206a0c5c2290315167e2658a3d087d0e4e4d686910536163c1c94581898a152229bc7c11599143e12d87c7102d09fe1c2801d04fe0b52286c7c115490b3655e8abb1a361494166440792da25d4351439b9476267c4554393958229342c042618cbe2aa211ecabf07260aec49983ab057208f44728abd158e035436b8abb05be0acc4108261010626244c5898513022e14027839b09d224843ae82a50a1a16da11ec3930566208411e439387262afc4c58981126a0eac1f186f3154d0e4e4998ac707262af42728261010626241d5859f05be118c208855f045a0c921c9c261080e2afc49b893500ea0e4c4ab44078b3a1a921c9c3ab07c50e4629b87cc86072294441426b957e197c2884261957e09841d584631266262c4c28abb0f320eac15d82b9158e19fc44f4235872608d2130c933075603544c4898b130a1b5c55f823f12662b1c0ed81dd158e0b7c1308239157109862af822c847f2af43cd850e830b214420389f080572b04163830304d600ac0d1417d957e1314371823e82f722641dd4179950205f40bd8179030a0e4413041eb83d62b3450089451565272632b8ce7140216644e3cccd156518162818aad0a86333227dc60509f51b7e36f88369367141445284390c2226ca4e0c505114a10e444189b282c7195c0b149bd9c4e29124d7ce27149d18ce713863291c33894527417591c205d24d5c8e11c21224e4498174932b354c4ca48f39aa62a4a09ac1351a5122ee09a8d2a801704d400540a1814234a2452c0a11a551416050800a884b10942824507884a141a281c4251a4d03a607485028c0303a430041eb83d6140a289c3850a251b6616388f2850f005414340fb81f61b62026c4e7009903fe07f8ac0851f022c147427194622afa0fac27103e917e62fc8abe91232244560429385262b1a43fc8a5158d0ab616582ac8f67292445d432d85be0cb2248c4911585046e056811a8ac3139c2b046e590fe2b1a2bcc6e50af1013e046804e832f06140cb422d93d208b234cc81d0d3111f6047847c8dbf3574056809f18b607ac30080a10f66027c62d81eb014a02a4056871913561b7c3c288e70dae26f456349ab813e316c0f58601014235744d78d2b131e235456b47b3957a34c44d586c70f3a263c56b87b30d2e1b7a4dec433052526d607684668e332afc38c86530f0a1e8430788368e33357466682090142002c68d8d290872263c56b871f0dbe07ac62d809f07121c6227dc43909f526ce56b898e89f713ec4c7465783d6) (ReplayFast.packedGroup 6 0x40c1a48ab88207064c5618a4d084e3b347718ccd041214140aa8f39158e2ae46ae8def0fc239fc27c82df1c06145c16684e7125e157c0818821103e20742858f0b0e9a24841c4838718b607ac452884108720eac1de833d0a021784349862b06ee38fc46a81f70f3a0d5419a41f79caa183473481fd062607da081c92f158e139c27c82df1cfe2b0c3f08a4d11d624bc56384f90a2e380c16f8e7f15861f846f78a4d084e3b3466682090a0a3ce472a870b0572199c36c82930e2a01fc0388e3f075611341e98d1b0a023c2c050810306f220fc1b282cf0f8e108c4358d25038e237a081c06915861f8452685011122148415e8813020603cc2e4832b12421462290cac30fc2148416782df12421bdc19580c7009523ae285892107120b3c47583ab077a14042f08693057a0dfc2c7811d112123ae6668c5b03d62b0c2138ecd1e162102166cd5d1bde33341048505157a14946988609067a2ae456384f91cfe064c56184271d9a3b8c79c8f0b0f8e229416648d5999a082479c8ac700ae23540b348418a2e380c6f78ccd041214144528439067a18ac79c8ac7095e346c02b871f15ae059a26bc81300fe0caa266c0030c5107be363879d0cf106d60d2819083272b1c0c98abd02aa274c38585a08327064c56383a50999064e56381550326274c38585a0832705542378ac7074a07bc28b8e0305be135c55c81df1bde14942098ccd0412141479c8d5d1caa34c4304833d0c5606d462d81eb114a184456b89dd05ee39fc785846108fe122c0c9864f0c6e346c6928aef1bee1b0422f88ed09c2103c0ea861904ae16fc6258506836b2b1c0f78e030a2e35746f78ccd041214142928d310c120cf431583a505be135c55c81df02aa104c2378f391caa027c1c48f0b08c21a3423f848b1a36064c050861115ae277417b86371cfe07ec11b824f11d638fc0dc81b5151606440628e610226210455743d1958e0b2c1e849b5861e21824d7c1eb1896140a0bdc15502f60ac23f3c86b0fce2192221c8dd0886145c41849a59e16059a3e5cf0b158239fc0aa869912c23cdc36087ca85cf1b5439b82e70bba1b124d1c35f13de1a32247cac3149a1f7c348848e83e72b0c2138ecd1bde3b8c72a8e030a2e07ca109cc7118de00942fa80f50425117e72a845e933b0e1401f89d68cb70fa40c8445f8cb6117c73048e19caa18ec31b8e61079e38fc376450d848e143222fc8e108be26ba4c5c449067e262a4cdc4c1102a2b4a389cd331c06145c6f78505014210e419e862b1caa1c7c692860d15ae34ec7348e6b02ce241438941fd952e07f4453442b82ea24e41e1842a932b29c42a847639c0637dc705889313ba0f0c7668e550a2e1d8a013cd471a9211f43a380268e2f1c5c12b4973857a27ec0d345bd933a0942221cee31caa392432d8e5d11da22f4207876103aa3be477d8e731372110c4534477957a3bec23b83cd10e20b04434891912e625e42de498b95ca21ea2dcc785011e025c2dc49399c062c6c49c498185be0b8c2b14975859e21944908ade92db1e7419a496990c62c3c2f448c19a76140c4608aac92c7223c57547c99bf2382c3e449518a2e27aa23ecd4908fa351a4a2c237014a08e2440cac71266220249cc5171515200e23a82a9106e1de440149378eb219da1cec485073a1e2a49acac714ca165a420c0570826064c6fb884088b311644f883d9075612ea48ac2570b9523ce5608e41079e27fa2b7cf39158215bc0ea825b081e0d9c12848d5914a235448a48119df23bec2608811138a17b20d4c58b1271067e39381a88337066c0cf489b8a06226c66640bd8b1e02f2460c01f0e0107ce1e78f0b1e7207ca232c3b108c922d628481d70b022bda3c8c7810f221c8c2d241e188e20782232c15508c908be0aa822e910b2b1c531896290ff05544b04621958624dc3104317958e24cc18b47dd8fba259a18bc317110121be55e8a650c510dae1b9871505660daa201c4030d49126e771842f1142126a2e2c5c51c91214e78583e7163a16ea1ffc08f07fd14de67385369087053c33385a085db2af4536870682531e2c4f382bf02520bb23fcc6d5158d11a669984688b53195c18187c10b51183618189c115ae18322cac7270b2a0e0a2d4caad0b5107be15981ee87cf0acc1f34797906226ba2d4cd331a7616a44ca44939636124a376cdf70dd911a655684688f2b2ab420146ed93561bb2364c5e107521a32236c46d03991a661d286630b411a5656388790ac5198e38587948ca3223c2b145a99a362a92117c3b1045d16861d287f8896f2b1c27183b1096d165e563893310fd160629a8f0b09ed1596047809307ff025c4a3418b9e72131479b40bd9576293405e83ff031616aa28dc81d0cc50e6e16f836887331e841cc40b592660e6c05a45118f42194466687c687db337c3e6889507d9111e223899f146513fe1d283b115362b0a26fc581157d124e5458843137911a669d86a48857398431c8e7711ba23b423444198a46395472e44178026003c0ac8418882711bc05841cb99e633d428d81cb03810fee3088d1d0e3d0f9e246846286c71594561421b815a0fea0eec66711810516329821a821f0de41b1408b8fe6207404589e710d10266007867f021d022e15b8ac105a6022c56183a5000221c44358abb157e051404c800f057606bc55c41458daa))))) (q (q (q (ReplayFast.packedGroup 6 0x27745458e611cee23b445e864706e624cc0aa80b103c2084c7858d1b1a4a2bbc6fb86c110b6075476b8ef31e0613f40eb8af70a6a13dc77f85d90ba6172c12b85bf18961432081cf371e1609440ea885b0d8237dc5778d1b1a4903a61ce80b0816b015c55e8a6502aa02c436a8ab9147e0ee45618933016a1f845408a7f0a021b4c3cd832d0e92258c3fa82bd056e040a058c057157a02c4043893f0f3a2ae40748ac102620b3406d83a102d62ae402b8abd016203a45608785058e0dcc3fa86d50f3a1f4c532826508de176c364882103ce02b42af86f7059d05ae5618a3d126618744e889351252232c4048a7f134e15542e0859d12d104c602b8abd01621e1436a84c503cd03a604389630742253a058c0570daa2af43ce87d3127e299455c80b101d22b0c499813101620d2455c4131926a1b9441b8a89150229fc08b82e3055202b44f4850b1242157c073834106a22012074cab90162055423640b181622b0c2138ee31cfe03a456083cf1caa390449f80570daa2af43ce87d3085e2ae416387f51c0637bc6ae8ccd04120b3462d81eb114a184456b89dd1516398473b88ed1d9a22f47788f030a4a34c42828609067a18ac1e1863709c2191478584fd03ae2bdc29a84f71dfe3bb476b81d510b61b046fb8aef1a363492058c0e915820f3c72a8e41127e015c36a8abd0f3a1f4c2178ab9058e1fd47018def1aba333410482cd18b607ac452861115ae27745458e611cee149469885050c120cf431583c30c6e39fc47684e106e60554532846f01623c2c2ed86c9104204c45608373058e1d544f384cc82633cdc20781d510b61b046fb8aef1a363492074c0570daa2af43ce87d314ca2ae44b1813100ae2af478581551cfe35742928d31199a082428286091bde0cf43e0893f0daa1e743e9842f1572395423780b10e02229c43f8e030c5605ac6ae8abd0a4a34c466682090a0a18246f7833d127e015c36a879d0fa610bc55c815510fe380c3158a6504ca036c23780b1114e1c0473f8ee31caa267c00389e708c204143148b1310d200dc62580e909b222943088ad713ba0bdc31b817114fe11dc0bb893f157a1e7453282e682ef316c2818aef1bee1b0422f88ed09c219140bb8ccd048e1f0430c82570b7e346c552417783aa096c7788f03116a3bfc7768ed71d9e0fbc0d2819082e324642aa84c5157a29943ce86d50fa6099406d8963147e111c0be8409057e261c3c380a70f3216c43b887530b9e05c42bb416b9e6e05ac55e893f0f3a299404f8177043a2084173417788de2af451f893f0f3a299436a86fb020a0b9a0b5cc5b03d622943088ad713ba0bdc31b8e031bde08240f588a50c222b5c4ee8abd0a4a34c46258503048e2bbc6fb819304ae16fc68d8aa482632b0c49980b50fc20cb45408a7f0da61fd415b826502071bcc13e819d107a21242ad854d059e0c6c57489190f02179c56940cd8eea1a9a02bc057020605ac56083671586187456382cb096e132c06682ab09c62ae44b58715158604c40088287047a1d120b5c0570baa2b1c08180cd05be1d9415584b70262138c06a81dd00220a1c1eb8654819b0334081822f158d033656382df157a1b1c563810300ae1e1455c84b7099605ac5608367158618743f483730e5e06240c388e7015a03320b5cabd158e040c1d884b709961b1c02b878502d616e42958177073a040a0bbcac30c3a1f842af84a30f1a0d8c394817710420f8a0bbc7e113a20af44ac82af034e05444dd82cf02ee1352081c103158e0d2455c410380ae2b1c55c810303fa2b0c2ea861d13a22b04165892f06e625144b580a9014a0d6c219867b109e244c3f4826d136a0c120fecac702060e9406a846f0d1907ce5068747114e126a0c9ce550d82117c5284103957a14946988def1e722b1c55c8d5d1caa040c5608e41079e064c73f84f9059a316c32b85050c120cf478585bb15ae184468d80a083272b1c0818ac1157a1e7449f81550d8e015c55c83a508de0f4427c84f30e0e04143d28b130c522d2c0484103957a24fc0aa8057158e05ac2ea83a508de04143d286c70f0a16e415e8b130bca247c2a2875313aa273433a84b30b69015e5638103090a1194563810302aa015c16f892f0eca0ac206acac70e16274a02bcdef158e040c1d88ccd041214146ae8abd1a621494304833d03e6380c28b862b03fa3b3473f80d51a36015c0508df70c221b0456b89dd05ee117c470825311da0cd40fe8ecd1cfe37bc56381030762035402b8df703e61b047018d5d199a082468d80a10c222b5c4ee845f11da22f472a85170a0a34c455e85250c120cf431582f711c2094c0aa81e109523ce455c8f0b04a2075430c82570b7e0c4c5618ac712be0f240c9431398b60c4c7348e6b14ce24142b98c4b0a190c4e7398e5d1c9238fc62d8ac71a360b7c1b98312866b3c2c2b74313958634c411e821318961432166c09f12c907f60818155077107ce56384f91571064e561893f047a123a081c10315720d245634103958e064c0818ac1079e390466682090a0a3ce455c8d5d1caa37bc0f98d1b014210e419e8e7f0e5624bc62d896b03d602a4052871f08662b5c42941f383fa2b1c0818ac1059639040c98ccd0412141455c8d5d157a149473f837303f6316c0f588a503e507f655c8ac702062b0416587f483ef11cc1be4103958e) (q (ReplayFast.packedGroup 6 0x39dc47688bd0f961d846fb88a108060094625824681eb33343e340e39caa351c6a4847d03e503367018def1bee382c28b862b0786395408188e11cc2110a058c46f02aa139c4cf800705be1684421878b0e1601fc0cd80370cb612e204cc1551586258428b8e031572104c66682090f8237bc0438d5d1caa0f3c166869918b63cdc0f588a51a36349438f84fb15ae18ac4ee82f70c6e02c40aa805700562b0c4b08e030a2e33341048ab9059a316c0f588a51aba021c2ed846f06e60b1c3648d1b09f618ac38f8ad71a4a208434c8f37056e28fc2098ecf1e1629fc5408e7f0f823b8c36a8a650f36258c379853304521e0419b8c4b0132059c201824708f21c044f386310abe1c942f586a715a61dd409c81d911621272058cd331a7602c423489bf08fa1c0462582468163055456189611c0637bc6ae8ccd041207ac452871f15ae277428b84fb0c562ae42098ecf1e1639fc7718df702ce064c77c8efb04ae11044db80ef0c5e16fc625850c81331bfc26e891906e100ae73f8ccd041214146f78ee300ae1b546ae8e550a22229421c833d019a109c0718ac11c820f3c0158ecd01ea380c28b862b078618dc46e8645013213140c5893506062b5c0818e611cee23b445e8ef11e063c2c33240999dc60334213802b1d9a39fc0718ac1079e39547208d5d1bde3334104850500ae1b5428888a508720cf407a85171c0618ac1e1863711ba19141638ab906e607ec62d87c101320c0c56b81031cc239dc47688bd1de23c0c62580b108d237dc360885b03aa3b5c7768eff0a12075c0a185351e1613da058c933048e31c4637802509b6279c34780b08133015c36a866901b60b1c55c837303f624cc51e808714ca24d43ce84090abe1e1c4ca892907ba046438785df12420e6c4a282b9077e026207ac0e315820b1c3fa8ab8816321f41ff85ee8057038c56082c715720dcc0fd8c5b079e39040668d5d1bde3334104850500ae1b5428888a508720cf473f81550f823b8c0438e55082602c40988e031e6e24d428b862b06063c2c1e18ad70c6e040c7308e7711da138428781d510b61b046fb84691896091c6388c6f01f203dc07a802b0796131c264838d0f15038e0668057056e038c1aa884881c7015c08d82b7019a1f8449980e30da61b5451e844714ba294c0aa866909aa1ecc1858ad3123205c432880b482e31f8402b89331572001c2af807d059e22e4403411b93021fd455c40e380ae033415b80e306aa2122071c0570daa038c32882b7016903366ae8def199a082428280570daa14444528439067a39fc7718087157239545618ecf019a2b0472083cf058e0dcc0fd806718b6145c0588e030c560f0c31b88dd02623cdc785817100ae046c56183ab0f16122c23f8943128221247858ab90daa021c06681311e6e35746f78ccd0412141428888a508720cf40aa841315820b1c1b980670a2e02c4701862b03f6316c7678e7f1dc614940f78c4b066e203c4ef84c70992346c3278d250e3e109456b89bf02cd05c6699830315ae040c7308e7711da22f4778864b02e1046e55c80570daa021c56180cd02623cdc7678e7f15820f3c72a8e411aba37bc66682090a0a14444528439067a0b1c1b980670a2e02c4701862b078618dc46e81fb18b61f047718c4b02fa03345608ab902ee02b411b838718960b1c08d80570daa021c56181311e6e35746f78ccd0412141428888a508720cf40aa841306e6019c28b80b11c0618ac0fd8c5b1d9e39fc3e08ee314ca25243ac80ef0cee226c1238225044e346c50983e108062b5c4d2417d86062b5c0818e611cee23b445e8ef10c963c2c56083cf1caa3904104830315ae040c7308e7711da37bc771850f0cca0754781885b11421b040128df7048e11a20bbcab900ae1b540438ac3019a04c479b8ecf1cfe2b041e78e551c8235746f78ccd0412141428888a508720cf40aa8413058e0dcc03385170162380c31583c30c6e23740fd8c5b1dc605dc56082c706e6019c36a8a6503de252449b41779a660c0c56b81031cc239dc47688bd1de2192c78581719bde3b8c6ae8e550a1e19940ea8f0310b63be477d88a10d8211044db80251bee18bc4d784b482632b040aa869881632b0405880ad0f5d033602b8ac301c6194415b8ab90daa04c45aa884913ce157c37980cc829f157c066c2990c5a0332098c0570daa2b0c0718651056e02d2071c98108de055404380571572139c4cf8007029e077c2d0878b0bb61c2c24580370e2a1ffc25c836d0372196a05ac6f309b500e604080e30072027c1c480de81632b040aa841306e60b1c13f80670cee1e8433c4087816a015c098861d147a2af44e883a1010e0e74058408782e21704404808682e32af43c286d503cd05ae2608815042a2042098c0b1073a2b0a081cdef1c06145c1cb403f807e08643fa40e9858e21741c282b30ef2202a05ac15501622ae44018057157a14946988ccd0412141430486d51572357472a8def067a02d45608e41079e03a45618ecd0f3a24fc3e9842f1cfe0b341968c5b0fea07ac70188a50c5618441e18ad70c6e277446e8a8b1cc239dc47688bd020639fc0748ecd016a2b041e78e551c82357455e85251a62333410485050c1237bc19e80570daa1e743e9893f085e2b0c55c832d0fea380c31583c30c6e237421382cd18b607ac452861115ae) (ReplayFast.packedGroup 6 0x194405a40b180562ae423a8155039902860158ac302aa11b455c4049947a1b54411877305a2259c53f882f0f6500ee3f5886b041900ae024803b1582015c0158ab9014202b422e82371042248416c8098814300ac3c280570daa239a04ccae31091019e5608373058e0e9426188c50cc6076c1cd86930cfa09a41878300809300ec5608ab9058e1fd2023c283058e25840b2836a8077015c01582b700760b64424403b80ae00ac3c286d511cd00e600584391a3604d2015cab900ce00ec56082c706e61fd41aa802b015a0122015c02b157200ec56082c70fea0b3462d8ccd1caa35743e080571e16019c213803903d608244528def0a0a10e419e804713ce3b8c7668e7f079e390470185170c560f0c31b88dd0c8a0dcc53f8a810132157c3d0893314ca18c41ee8551132a1bdc3c081970f221a0c30740999a660c0c3068ad71e6e040c5088e61111639dc47688bd1de23c0c27e81d715ee14d427b8eff1dda3b5c0ea885b0d8237dc68d8d251a7626fc23e8aed1896091a024c8490dee1f9457140479dc63b3473f8ac1079e390416387f51c06145c31583c30c6e23743228def155a284c56b81031cc239dc47688bd1de23c0c27e81d715ee14d427b8eff1dda3b5c0ea885b0d8237dc68d84028077019c02b82b701f2015c01c806712661f843698a3d0a0200ac53f87c1199a357462587c713ce028462d804700923b8c033842700723b3473f8e55013238fc01d8e030a2e35746f78ccd0412141402b802b147a1f8462587c7114a10e419e862b07860284023830315ae040c730863b11ba19144ee8d3318b6279c49985011e161f046fb87630d823cdc22f8e49142223b472e888b117a2bb477882471e0613f40eb8af70a6a13dc77f8eed1dae0754739861914ce095c31785bf1a362a92050c03b13ce333402b802b00ce02643e38e3f0a2e380c01c89331d9a109c7858e7f041237bc77180871572357472a809f01420e2404f8355056e1f8449986d514ca0cb44b188010c6207b4379819d107a02e41ee854d093e1a42050c0a109ce284402682310e1614ba050cf370c1a299c68d87128133015c01c806712661f843698a3d0a0200ac53f87c1199a2ae46ae82cd18b607ac4f38c4b008e01241e78e550076145c7018d5d1bde33341048505157200ac1668c5b03d6229421c833d0c56015c033804706062b5c4ee82f70c6e34cc01c8933147a1f842808c4b13ce1b4c76684271e1629fc5408e7f1dc637dc360816708be3cdc4768253142222f4322888b1de2346c5768f030a1a13f40eb8af70a6a13dc77f8eed1dae075430c82570b7e113c0e389190be60e62024c469048e2bb42fb888a808f157c3d082b7126629fc54086d514ca258c31886f307ba14cc3c089948077015c01c806712661f843698a3d0a023b340158f0b14fe2a0473f8ccd041205543e08def0daa2ae46ae8e55091a1fd44b7803f05660f9c22c82c705c6011c1968f370b4e10540248aed1c7e316c62581eb048e27042d4846911261bb41e18e6111c2237454788ed0f4239dc734833f114e14544c5830d072a04943c085a48073015c03389331cfe3334104850502aa37bc04386d51572357472a841308de25842ed8e030a2e346c0508439067a18ac098805700ce0adc07c815500ae00ac4b085171c0635746f78ccd0412141455c80870bb6346c0508439067a18ac23780f50e3e2b5c4ee82f71caa2a0453f80670826038c31b8d251e1639fc3e080991a6602c469d8f3700722ae402b80870056019c04c80b11e6e346c0aa896101ea34946998d3b0a2e380c6ae8def199a082428280a108720cf4315871f15ae277417b8e55150229fc20980e30c6e3c2c73f87c1059a00ec55c80570056019c04385db013234cc3f08d1b02aa25842378413126628f453f8a81199a35741638373059a1b2462d88211896279c06680270b7e141c63880250e0212fc30d862712ce21644e585f68077316c12b81931bee312c20189bf01ee091a01cce3f0206398473b88ed09c2103c0ea8e731cba39243608df7080626fc6a4847d05a21c04625824718b60d541208389007600e4100820302720b8410c853d022606d43c54139813e1f8449989a303da1b84410884b0dca14fc43c4131958239041e782c706e60b341e186370d92316c41081eb1a4a1c7c56b81031cc239dc47684e10f9637dc3d089e7019a009c4df8d3b1a6629943188a5f14aa046e3ae863e81f30d5442440f788fa1c02071c7e1126628f47348e6b0f7e299c45388a90cee186c4b382291396208c39d8514819b000c211804f017b1fec16a4099856e11bc49986d514ca258c379827d033a20f406c854d006a279c4458a550eba02f2033cf0b1cfe3334104850502aa1f046f78ee3010e2ae46ae8e5515863b3c4b08e030a2e346c0508439067a18ac033805700562b0c36a8ab9056e02645aa876b1092279c0a7409982aa015c56189610a2e380c6ae8def199a08242828ab9010e346c0508439067a18ac07a871f15ae277417b8d2508263b3c7858e7f1caa0264066805702aa2b0c15b8ab908de1b543cd89630de614cc4f386310abe1a9c3ba81bb0af21e2441e8380819b38fc69980b1020634ec79b8e61019a18ec4df88dd01c5019e5608e41079e0b1c1b982cd0d320f0c31b806718b63cdc46e81eb1a4a1c7c56b81031cc2))) (q (ReplayFast.packedGroup 6 0x8de11b8aba836b0b7c0da4047808e18120cdc25503350a6627d819a851f0be401b428788ea1bac4234283958e1b34439422787da2254113427f8d561abc1c84047808e06ea13ece55079e1dba0f4c4ef03d20c92134ce5511e5096e378831a84a31fc402240f7891203da125c355062d09265638a63126628ec44383c4848f2b0451d8526848311a419c42378c3601cc251411b8c62299457c811b0d0d025604a811b8d9a046a11ac3df0b7d04a6201854307be3334094422f957a166c3938400823718c43d4811a844f34ec0024215884e2b0a109c3cf12a908360968af083e32af43cd863113ce07c2101c555115d0806410835e8043008407a41fd9cba145c54e41f38f461e4c28a41df8f7e077a0f7c5151316278c34f416b82d6266c48c839883db1f2472441e793ce0b5c4a741e193ce18c418841df94ce07020eec6270495062e76c818a83b310c4210846083af380c4a841d593ce0c8a0e6c30b10c901462ab8050837718042cc41b99176220a0dbcefb07e60f320d9ce3f020505564908236825303d44df40c1842a069a043c7c11255011e3e080c08057021c561802b008e0e8c1ce846f02aa1b545318887147e1bec43f868d0f1620844f487f710be01142538129148105560aa8087158606cc56380d50b4106d615c870b0a3d011e0da80871586011c56041b585fa00aa0d9c02b0b4506964888360833f058c57b41879dae061a0cdce030a2e18aa0cbc5d71e01064e12d86468317096c7794189917a191a0c3c8bd1de505f67318e7882f7398431d41779cc239e2005c00b0c1105c6005843882cf3cdc32641659e6e17fa0b1cf370bf9053e79c864c82873ce42ff41399e7217f2098c7ab12e904961d584fe822f0e4c56040b5816a2afa086c0130db903ee1d887d080af015c55f40b181622afa07cc19f15790226044828e81ef13b411a40f581c61092074c4931271038e3e3850281a71f143be40cd938e11a2060c163159902e634887dd034d02861e18638810f00ac04380b909f2028205ccac70daa23d2058c78102190286015891d0abe0e7a043c02b01420acc0588087077a0efc56082d306d60282058c88105c61fba050c2fd0055021e1f3802b0fee279c2af804480af2a043d3858c80931c2c3354045923a0bea01fcabd14da0bb4294403b88e21182019c2b90c3d00ae019803b0c3a1e1402b8933147a00ac36a81550772124449487d712fa092442488e68077015c0198a3d1572011401f8ac1058e0dcc05081fb0fea00ec0568b550abe1bdc3f282cf01f60ffc15e403b807e2b0416380a11572015c015837303f601140aa8033126628f404384ef0daa01241da83b308161de44a281af0dee1f94211844d0cce01fc19481b70676064401d8119128e24a43b9874b07a9012602b80a11cfe0114766803f15820f3c72a8e410056121408b82c715721fd428b8e031aba37bc66682090a0a0dcc0fd8c5b03d6229421c833d0c560f0c31b88dd1e1629fc54081550f8200cc499846107c611c425d82131a36349438f8ad70206398473b88ed117a02e455c8087005620840aa8057006624cc51e855f0e161b641dd83f9023225ec4b880b110d21e04438804881733cdc12881d510b61b046fb84031896091a050cab9007e2b041b982c702aa00cc015805701d2157c05c80c1015a131405040c180ae1b543348ab90056055401f8ac101d2036c043872b18b6121408b8def1e1633341048511114a0dcc16383cf1c82011476687c1006624cc51e8d5d1caa11841f184711042084c73f8d1b0e3e2b5c0818e611cee23b445e80c112f625c44d4886906161e1c2a440c195820f3c7208d5d199a08242828511114a10e419e8e030a2e18ac1e186371d9a39fc46e89af1a3624a440381190fae02d462581b1048e199c20183bb1bee3cdc36085bc81730ec43bc80a18b2e1bdc4c9898d05f500fe022803300ae028405c8ab900ae00ac019848514fe1f840aa8933147a1e043a8855f01820ed401f82b70162164440386210b4e11c441086670ce62b52060c155090a11841f384710162201a05cc0b906aa0adc42440b99572015c043802b006612143f08045126628f43d083550636197c43c80b9000e0ed43728977056e169c49e86f2817312141aa865f10f2055449986d508c211c43bb8807056e25dc37987430dca06c40bd40b192f625c453882fa81432ae401987e1008a055402b8933147a021c01584ef090a1b542238977132626342c888070c2a11c423080d3076a0ecc20580a3133a06ac2ad81b312420bea022c39d005500ce561839d0057015c55c802b006620dc1ba82a901520294320804515820dbc16383691242157c5618933092220d441382ce808b2ae40158033106e02a405286410ba900ce55c802b0dbe3b8c6ae8e55199a1f040aa82090142109c0228ac11c820f3c1b78e7f1e160d24544883708da3cdc62d8ecd03d6312c45280b1199a091c63780c1006502c65568a1315ae10ac68d8402808b00ac55c8045015a20da022c02b1572015c23a82a9016202840aa80b9022e0a8c5448837163a02a42af80cd1242142c10c8045034a0642066ca7f15021f844998a3d158a1cb4403882d059d02e602b80b1014224cc3f086d3147a055436a8669088e294c52e84d50f662b4c05c8ab900560aa44c087ee81730adc185891902e2) (q (ReplayFast.packedGroup 6 0x16e4878b730342157c15e82350512219c4f189ed0652053448480c080871ccc2168ac304da1f5423786f3016a106c18d81ad0162052c540822913c62b4c38189090082068a018c20d15760b7c55f86d50786004c00080fb0e160ae44108a3f133e157c27283b10cce1bac0df812f077628dc08c8ac30fc20eb40218ac305720aa44108abb147e267c2af8abf0daa1a5c55c82df06f20ddc1ab85890a5a162c01889e9001209bc13b84d302a6016c5968b3080871bdc2f1804313ce235c190805d057a162c09d405d8abe0e7c19082c080872b0c3f08a3f133e1ccc03480d10bea1d02020c281065100c6230803b07821ddc40480a70771004e1068abb15720f0c16f84e5059a027c39f8389010208c40198ac106f20ddc15d870b01f6267c0ec8013025e01741a1806d044a08cc0728ac302a6037c26980cf008600c402041d98abe28fc4cf870b05760b7c04f838904022afc36a8aaf033206c403181a10faa1bcc05a81ad01622a04107871d0b921fec484890106c5017655c8abb059a2b044cf82df013e08c407d870b05760e24100873f06ee0de4127803301020e3c55f86d5078613941d88013025e05641a181d91586016c02e85890cb2172419881f9118e233c46888ef051221c417c43c38f422afa1dcca1d1446136a1dacabf123a022c424894b03390bbe56189d105dd0bce55c800d002602944bf420d80562aea000c3b11572118c4f48001041a248416f850a841b157c17d8996821320f441480d7118500061d8800113d2118a000cabf000204240158aba8003139455f83b1133e2b0c51d800100562aea000cab904c22a9c2af87a1109a194c32e84350d3a214401b87e1041a0b7c2858921045a1fec55d80010b8211142a0858b07321a2c05d82f307690426553884d0b41000616f8ac30fc228ec4cf8809107a067408c810900020eec2f043b5834e057c2bf43b392a62a9a155c6e90bf100a60b080a9005107f613e81fc8367145c7018def1caa2774155817b079e06ca1b3c367061a240c35a430d86ce0c321d6cb23004619620d2c1a5090d0e761ce8ac6873f1bcc3828a2882db120c0b6439d94ca12f21cdcac7147621e447b402b80562ae21cbc36b06810e4e16387f487030b8455843379c060cda065c03101950cde6f7862b066d05be48c816f07310d9e47e88ff14850cd65608e3f03de24e42f883348043333401042a1859a38fc04f89390dda0a846f7402b80562afa07ac43d01e901261d280491261063e0c7866085b323b41b5838681d303a446c8a8a800b34cc7018757000a0ce41b341f585b207d41c04391957e1e843078836871b0efc21b436f84fa0dba1c3cae707190afe15f8386871b0b5c3dc82bf1dfe0e1e2c08af6866b23743b7864511da059c501833515ed07ce735898b03e6241448588c90e210e0609c8af681c72afc0158cdf199a316c55987cd1aba038a1becab3008e0ce41b3437185ae04a40c3436f867207f2071cd3301c50d361e38ac0856b107c43d87b6853b165455e425181e20cca117c7a1145100fe56086c713ce18c453687f70ffa0ad401f822f009e1c8c394834d108a1f6c48b891b11a626c452384d50539032612880c886c7185c56943378672145c2f881030ede0cda0e0c1c112ba1f8a101c1a7104a080a175c2a911e10b06561893b0c0509062af89e716262b8c5414237958608dc2bd83ac830b06144bb8570846b018c0d0802305822c8c0af81a683831f8c3f68e691cd6299c2e589050e2d03062f680c082ef39543b781770f7e299c72e81c1048103d6278819c804326fc01080f5137d081e699836d157a337c11a82ea81eb09741b780f483fb395471f81fd02ed04b67348e6b083e241409688cc81c70d8c002401f840e038c00f879f0e010dbe0128a8686db337c55984a5004a227a1b1c3630f3e2a42199c2bd06661d4c2ab864286d739541e78a9486cf145c54e417d92aa10640be436398b607ac4604215879e39543cb827d11da138454e821486c32b1c43c877a86a3380c58d82b08693223c4468956866f23b454e833684c70abc72e876f11ba1f8c1318341830e067a10ace5d0fc60bb20cfc2ed033e3b8c1a98214866f39743f184e105d90cd616b8162833f064c0cf42ed95ce19240b38af702c60b5c17683170f71067e0b382d7033d04a668d812915750cb647681df94060b5a094c7e303be04a218bc4271d9d05c61878170862704d40b84311917605c2187c08711750bde17b88ba84bb1e5435241518ede084c291815083a3074412e42b18a2e0aaa0abce031546055a108c2110b8909061208a9c85470a8c4ae82b0825339543f187ed1cd239ac53385cb120a18bc094430d8d6a241c52141ed9c0607b2182cabd0d96236a180c99f051d055e28b879682a3390454e414982a2055c2c8814910d10be63ae81a70c4a1c820faceff05cd079605d85e8812b07d416d8df903c90236046809484cf004400a8266821b003408640878c02021c0dd42f78f9a195c29b41659e0a05920a1cf0502850bb678284ce85cf3c1428442d99e06050a16bcf03099d0b5676c8eec859f3b5c2ec42cb9bf226aa0a7cf0b029d059e7858166857f3c2c2fd417b85ee05ea158c63302f50abe1e1817a85570bdc31b42a38c6618e2071c0e31425081e5568a1283af20c47254129840e075a023c0470251) (ReplayFast.packedGroup 6 0x45445b835880af199c02f895f00c5014e0ac82b30e162084009803b0fc2001c0218a3b133e000449987f700a615f455d8119022a045c3bb87a5009d014e31a821e80932ae404f8230808f001c00989d100761f844998a3704be2aea003c03b000e2ae2021cabb15720dcc01d899f002624cc55f84c50daa05e400387e10086022c4f384e70e7e1e842af80471422294c26f8669016a1be43c3830b132a152c34c8807010622e409840478086000455c83730e7e0bf455f87a10076022c0098007098a0d5407a84e7133e05e436a82d3147624cc2238a7f008e248448c850b128a1c2c0ac84b906020bd4230832b07ca020c1ca83fc808f00ac4f386b10abe1e8427383550fc20b4c56288170dce177c17d83dd109a20643138699067609040848806808713e455c403b807600ac55d403b957213e400089e719be010c6668ab915820b4c0078e411cfe004c49984271aba2afc7718e03011600ec56082d315720dcc0fd403b98b61f3417b8ab3008e0c4437981b100ce10cc76681bd1576346c6f7871f0a2e0bf456b819b0366040c46e827d0c8a23b401d838706720dac12e80050f6a046a023c55f157e1e8400089e7002624cc2628aa706361a7c31a813d008e2ae40338ac105a6004c4998abf1242142c4a2870b077e2aec31181590daa06b42be8a711459011e02086b11432284426d40418f42205a007c00f00220102021cabf098a1e844558aba80830aec0d7403b9582390413e8a9d05b1004e009803b05f9004e56183a515722afc0098abb09f2019c166895f011601044cf8a3f0ca61bcc2c5846f031d004e55d801309ce2b0c1d28ab900022afc262802b09f2019c3d082df133e28fc45589e70932157c175846f0b421a640e1810508c20aec385803709720fa40c880590d6e09044908053044209d40e7822b0522088c24a89d7065e0194090863d026e25ca009cab91586000455f84c5109a004c55c84f9109a010455d4013957600ac36a84f900ce1e841dc84db0116267c51f81231422279c3dd81590026005414f892d13ea205a009c16102b22ae427c855f13ce0b7c42684e715861c54375867f009206c41e9807f107a06740d0854f002625ca020cab915862afc0158067059a257c4f385c905be0e2404f804d133e28fc31e834d1112013c08f81a68003000455c82b3156900ee27c8ab8806316845614013957e16bc31e811d12420caa000cabf098a083455c8abb07860b7c1d880130abe00040338ac3147a00c44f48043006227a455d8ab90002019c5618a3d157e1b541e18ac10026157c1d888210e161b6422a81bf01360eec08c803b00ea0ed40238001041a004c5608ab915760f0c2af870b0db200ec0338031157e0ec422a83bb104227a45618a3d139e2dd4020878101b608f44ca811480832aec5618b75139e272c08c8a3d0abe2afc36a854900ae22644118237143a035c08a814900820ff2023c047158628f42af87810f0e036c11e899507f1011e2a48057104603f453f8a1d05a20574432871b000602f2021c50b124208b407685e3008621344d0899680872b0c428823d132e02ac361404182e6030201dc20d15722aec00080671582004c38586d9006211541dd8119090211ec1e181f7037e112c41089e909ca00ec020855f157e2ae432f853b063608bc34f803510761e24490891d10ca071439a4041833a022a01dcac3147a157c55f8ab91012197c29d831b077208bc34f80350f1210a4490891d038a20cc4e1809c80632aec55c800100ce2b0c51e8ac10026157c55f86d507860ec4231870b0db206fc0ac83bb0076046402080011582004c55f8abb0daa2ae41e183b108c61c2c36c8159077604640338ac30076208451e80430b0e164c01885aa80872b0c51e89e7047a159405c83f912f6013a020c8090cbe09ac0d680b107722a041fc8994806304041fe400180262afc55d86d515720f0c34b82df0762267c51f80010e1603ec01882ad0db20a3c561815908c200ec3f083bb030605fc0c08575032a2e12018cabf1576083455c801300021c2c15c8821147e0ec401880a50e2a1bac0df812f077628dc08c80410746247404580430de627a4117404180822ae455d8abf0daa0f0c34b801300020ae4018871507621c2c09780a50dd628dc56183bb0232026c0df835b15ea0aa451f899f0abe0b7c27280830dce01e42a583fd123a010c004826f00a609ec0d1806f00d6032c11480fd15762b0c3f08a3f133e002402981a300061d02020c20d15722aec1e1801300020ae40188715014a1bac1dd811906b6208451f899f0abe0b7c272832506561fec31e88f913ce2aec16f83250ff628fc55f86d5008206a44324043957e118401d87771012197c1dc404185be2afc192808b0ff62cba018cabf15761b541068ab907861a5c00980010552357468d8cdf026a316c3e6871f15ae38fc0818e031bde27743858821147e267c14c8ccd1566157c16f8e7f09ca00c40d8807107a601fc03481a100820de429680c3085a056c5618ecf189631bc3ea835306fa011c37980b502fa0ce40d680b1150223b4151830d03de13840c482db04ae17343f1818705ae0afc77f82cf0ba60bf43054041957e2ae455d8a3f034205bc03481b10abe1b5437b80ed0bc6177c4688043157628fc0d0806900b6023c099822903a61c0c0d1875f0081)))) (q (q (ReplayFast.packedGroup 6 0xdcc73f87f90a2e380c4f380a70fe62b8c720804f124205542f8815d128a0da405681590552036c6f78103199a00844ee833904fa060c54e88ed0ef20dac13184eb033e062c766826908de01ec12b846102ce10440f440079aba00ac66f8c4b061e06ec68d871f15ae0a6455c83731cfe2afc04c87f90a2e380c003807700ea06ac40f865f13ce255c05d8c5b0f42170c1d082fd01b228a42998ccd004239541e782c7006a2484114816716360d441b48aa301660aa4476825709d6075c1b582ed06823b8c0268ecc81770b3455c404d88de0b2413c8159144d001e68d815701ae248448f8181033a06c455c82c7001e02640158abf059a1e8442480db199a380c6ae8cdf18960c3c0dd871f15ae008458d8299079e39541a8837306d20aa46f783390306249473f85170f2e052447684eb104225140ac855f18b601343fc89e7000e014c27780ed04ae059c0908631073a167434e8049129a0ff405d88770eb903b61638abf03ae0dac1a0819f1d9a062c237826908c201e42a084110efd035e0158ab9059a026455f87a1030221240ce855f009a1fe407385e30bbe03b406b89e707ea014c17d86e50fd6264423380ab0ea20c520c1ce7f0a2e39543cb814911da13ac0c08ab9059a316c6258abf01321fe46ae8ee3042a0bb4720836b06c2075c0b3825683032afc1aa417985520a1a0abcabf0132092a010cc5b0056337c66688bf1aba038c29280208167380c0ab8aa3029102661698ab906e62afc0158099157a1e6c36389e70c620b342af893f09321a7404d892102aa247c4a28369015a0efc41080e512ae1fcc434804f054a0af4314843b0d66134452c80b30945039655f802b157a1e6c318855f0d3a24fc182859d03ca25ca04dcabf0056156424c855f05f61fcc4b6409981320b4c55c800f157e279c2af87a109ce033c4a2896b12420d6c05282fb0dce10cc3fd881901360bc4430409981ca2b0c1698ab906e62afc056893106ca2084490835501322afa040c49904810156040838900a904761d88ee302f1000616a811d00020c5c0cb82e682e7380c6f781b306de23740b9417f8c8a05e20b9c64502e505e60ef810882e70cb4084416f83260b5c0844167957200ac1034165819e06d455c41158cf62afa000c001022a0592084c0010212059a0b5c90b120a069c35e8901121210720b1c1a5158105764378ac682a726140c2401f83d6007a0a8cabf05562b1a0a7c947158d00a615d802881c7038c55c414d8b062b1a0a4c15104f9050e0908282827b0ba413340b181622b1a09dc1ad158d04e62b28ac6826f2ae438c8ac680e30b8c16f8ac1026e0d7455f82e50ef601c4561813900562aea09cc60708de1bc209bc715157100060008af6826b05ac19a41339a362aec0158cdf062504c668d8abb0056337c09a400182c6000409c40178002005a003c007158d04be1778ac682432994563411d800207d208dc391158d045e1a48ac6822b00040a141098002053a080c25b158d03f61238ac681f7075456340f583ce2b1a06ac00101a90396000823a81bf146c56340db91562b1a068c323158d033e000892e8197000421f40c3882a2b1a060c00111c902f600083b68173228c56340b589ea2b1a053c2b7158d02763ec8ac681370004258408b93062b1a03fc8ad158d01f644c8ac680f321e4563407190ae2b1a037c0010d0901b6000868080d70004257406794a62b1a032c93b158d018e50d8ac680bf283c563405d911e2b1a02dc21d158d016652e8ac680af2234563405392662b1a026ca3d158d012653f8ac6808f2a04563404396e22b1a01dc943158d00be55f87a105e60aa421982a7037a02b440b4017802e2afc0de8293157a181c0158aba802f2b1c1548375077a0efc38a831880273b3c131400989320b12000c00100562aea000cabf00022ae427c808b000f126455e831d12ad00060038043002600ec51d899f12662afc26287e1009201340ed815900ae208415482df01b6139c25c80590f42157c00089e708e211bc3bb83e50e7a07243ef86d3023226a448784d50afa030431a83fd0d3a03ac35c8a7480032afc02b82a900260acc003804d00b201243d081db05be014c27384b90002036c045882102b2005c0df803b15721f840218a3b133e24cc26287a508c2002402680590abe2afc3d0815903b614e4023400980120fac369826f04ea08ac02d855f0f4224cc31a802f10fa2a9c130869d03221bcc18f858514b5016e2be8abb023204542b2828d060e26a412089cf018224841fe8083155501660158aba809b013402bc0571422286455c82df0a16248427c801300761f840038a3b12662afc26287a10abe1be403e88510b4215c202bcab905be142c49080010092001c0218013007628ec4cf8933157e131423180570f42157c591805900922afc3d08ab905be142c49084f901b6022c009803b0fc2001c51d8933098a213432f88510b420c7c2b8844714fe154a02cc9e913ea1cc202bc02b15750136024801300762ae43f08a3b000224cc41082b905661c2c16f86670e2a022c0d8899f157e13141e98abb00d2018c36a8023016a1b8c36289e71422125a024c01300762ae43f0899f00920b7c02b80490e162084009803b15721f8400380431476267c000893302b2048402985c90e7e257c02685890cb20d2c58488a90f4a) (q (ReplayFast.packedGroup 6 0x50430b8147027e2afc55e86c70f360b7c0038ac10fce013c432875d034e21b42c78021000e2b042c78abf157a1b1c3cd82df0762138c25585ad08d61e1c0798862804307c41d3838309e60bfc448846b00422b0a025c6f30362038411c856100de18c414e869d12e61eb435f819080772b0c766842703120472013cab9013e08c415d803307120b7c560895f0e7e035427380cf0e16059445980c11586199c065859f00c201a406380c50756115c22687e11122082c0254021874a12aa009cabf157a00ac3cd86f4801f279c0038ac1004e01740158abf00ae1bcc08f800f000e2b0401382e300ae017455c876d03f60e2457a820106fe37bc0158abf0de639fc6ae8cdf0042003c0038ac1004e238c171805700ba2ae43b681fb07122bd4100837f06ee37bc0158abf0de62b843fc8e7f1aba0e3c277878f149601543fd8d1b026204cc0e5804f067a00ec38f8ad700260974031802b19be034c66688be80c734cc3ab89bf1a8e35243a3855f0f422032010cabd1a6214943cd800b067a06ec1878021005634c40dd8d1b0ead00861fd83af137e02bc0038ac111c60e241718abf002616dc05c4013800e38fc08185171c0618ac560841f1bde238c72a8339153a0084009405f9aba00ac66f822680b7001c71f81030056145c7018d5d1bde337c01d8311067a18ac567817280b3243407e4027800e003c55f8ac115c2009c0038ac1014e00ac4f38ae1157e157c24c884905f617742a086f3033a20f43868059023e206c39c8839106603fa01dc02b19be021a013c99313120f12007c00715822b8455f87f900562ae4053800f004e158c01d884d0ca61d6c379876b0ea206c42c5854b01d6017c0298ac308de0404082866700fa016c0c8405f957e00ec0038ac1004e158c023804915c2029c379858b0afe1fe43b5854b010622141e284f300ce023202dc55f0bba1adc362403b957e001c56080270056279c570805b157e001c56080270ac6012402380a70056279c01d805f00a62b0c237803b001e2ae404f8821020a20f40d8861f0dd5017e2af87a110922a9c0588987068e21a440685d10bba16ca02dc3c500b62644553405b80ce016655f80071582158c0248047014e00ac4f3855f0932212417d80b10bba0c2c2a0883d10d1009e0038ac1157e029c02e86f3004e018c01d8874804f001c5608abf15c21fe401380071582029c55f805d0de61fe4024878707e1009e013804700b215aa013cd5d000e2b0455c876d1bde00ac66f8abf00ba01dc188833d014e1bcc04f805b1042184c1bf88e31caa279c7718e7f1c7e145c02f86270c6218b469981b9033a2b5c013855d13ce39a473582b503e6107c44e8896804f0cdc0408027137e346c3ab405f800e2b040158abf00ba029c37989e7154d003e0038ac1157e1fe41d5888501722b8400782e313020f1406180470092019c02f858b011a15fa02fc067000e2b04053802b13ce2afc379855f0f4223a424c884901ea264441e80b10109003e0038ac1157e0e2455c80a70056279c28582bb001e04e429e81b10de6047a007c00715822afc3fc83ab110a0e2455c809f040202e40538ae11cfe003c3fd87eb064a030c02e86f3010200ac55f8007158201dc1d58ab90ff222145448def1caa3b8c71f8d5d0a2e107c0e38d1b026204cc19e871f15ae0cdc4df87570c0e34ca007c00715822afc3fc83ab110a0e2455c809f06ca0dfc1008a8913ce2b8473f804f01f6107c55e800f09e6292c03a8ab9000e2b0455f83ab0712027c0158e7f151208044f3804f083e003c053805d00be1bcc24c80071582029c43a4039957e012402387f9000e2b044428e5513ce3b8c0b480991aba00ac3e6865706062b5c0038ac106ce37bc66f8039067a38fc28b898b04fe033419b4099957e00ac34e875b0d4102360038ac1157e0e2401589e70abe1e842a085dd05f61fec4c883270d3a2404572816a810b0c2c40d40818056155c55f87a10932036405b829680ef337c0434075869a18f40d3402193ce001c5608ae1157e1f841aa881300f215744b9400f9aba37bc0158cdf01f600e419e8d33157e1fe40038ac1110a395405389e71dc62b8471f8517078a15ac4cc805d008e0124316819d103621ac25081bb061e1ef456b8337137e346c3ab4007805602640038abf0f0a194c3fc8ab90abe1e841d088e7043617040aa8126800f2ae41668007109a05840ac828500562afc3d0855f1572279c4a289210a2601ec17d40078056312c6668c5b0376346c010800f1c0635740158cdf189622fc55c830f003e2b5c58d81710336001c7678ac31cfe026428b82fd00ea023456340759caa059c1e7846d05622a8c12b80b311ba075c4768396801f333468d8c4b005606ec0108077000e2b0c4f3846f0386380c6ae8cdf117e2ae41878c5b003e2b5c58d817103362afc3d0855f1d9e39fc28b82fd058e11b40078def00ea066429e8339022611843cb81910612077420282bd12e605cc434805112f23bea03dc7eb008101de01580071586279c23781c315722afc3d0855f001a06c4052807502aa0bec03b814b0de61fca03bc02b157e1e84049808080eb11bc55c8821021a14f43758104809b2afc015845312d9001e0158abf1572026400380df059a1e8462d82c7079e395440e80851aba337c625830f0376346c38f8ad70532) (ReplayFast.packedGroup 6 0x2b5c081801501c60ce454e826280471bf442383c501463b8c090876b014e06e44e0800915ae066c14a81b70be211a449c83370ede11b44768ecd09d605fa00acabf0cba197c03c87f902422bac1cd400f9cd2001c5608e6b121624140158abf042e3334007401392420052007c2fd1caa380c6ae802b19be002c62d87cd000e2b04000800f03722b5c7348e6b12161efc5438ab308d22c6c188819b0a2e38fc49c817b1a66299c482862f157215cc73f8d1b154a16fc0f6817d1cba23b42758013106e0294625812905da0d047718ecd124e05e2009c02b19be2acc55280071c7e2b046ae85171c0637bc011400585fa395455f80011cfe00ac66f800b18b61f3418882f70f42001c71f8ac11aba145c55c8e03055237bc19e862b00262b5c08181b31a36029c24c800f109234cc06d8ccd156605dc00288ed1cba13ac0138e691cd61efc533890512162a1c2b9862f154a008a013cd5d1bde00ac62d87cd000e38fc560800f19be2afc3d080a70932212406d8ccd1566001472e87e3033e062c62585d302ce2452011c1c1033e062c625824c801f2afc0158499014e003a009cd1b0e3d003e08b8aeb12ad00064f3801302320b7c0158abf00161e842af800715822ae421d8001074a0ef41df800f15861c5417e8499048229343f080230dee2484206892d08ae11340d880270fe6219415e84d7127d009e55f802b09322ae401886f301b2059401a80c703190006005801305be001c5608ab9004e005c28582bb0572030401880010fe500c60158abf0abe2af4229884901ca255a000c2df1572002c00980071582009c00b850b0552145c7018d5d18b6195c01587cd05760ae406089b30c56337c17b83fb15ae2af401881b31caa38fc08185251a6237bc08a8abf0f42157c21d8e7f10ca013c15e8265083e03e427986db0ede312c03588ed1a361f143b484eb199a0ce454f8000806300ac2af80c9157d005e0158abf0f42157c21d800712421c6c17d886b017e0af42e08b2302821bcc4248107154d00560158abf0f42157c003814b045e02b40b140019bde316c0038e3f1582357428b802b19be2ae4701836d0b7e070412b8ae70b96192400085d31cd239ac53389050ae60742009c2df1cfe00ac66f800b18b61f341888abf0f42001c71f8ac11aba2ae417e849900261b5c3638115002e02f40dc83ab074a003c7718ad703362b0c76686cf199a040c52687e1084e05cc4d68ab3122611a412089cf19e633d435d8a708027002c01582fd1caa279c16f8e7f19be316c3e6831105ee2afc3d0855f000e38fc5608d5d157200cc3c287870f02312c6668ab3003e2b5c0cd80150dea026c318874f1242246448f869d0a16262c15d82b9055217c4081876f11da13ac00980c101ca1bcc3f9861710ca1dc45698a590e1100560158cdf0016316c3e683111aba2afc6258ab90f0a333417b8ab3003e2b5c0cd82fd1caa0b7c73f80071c7e2b0428b8e03157a038c0678b1b127205ec68d816703da05f447684eb006224b40068015002601b2018cabf001600ac24c89e70f42157c0038ac104822b8c08f80730de621340d8834f0cce00c2019cabf001600ac24c89e70f42157c0038ac100660b7c0038ac1157e2ae44908919123e142c01b803b02ca035403487c3158500ee55e893f00562afc3d089e70abe18c434e8007158216d44ad87250e46179443286bd0fe6291c3b386f2806f0b7c0158abf0f42181c2b48abd0e160594273806904e6159a019c24100e616d2013c115157e1bbc10284d109d1008655f87a1109209c2007c3a50ba9002e55c800f013e001c5608abf0056257c1188a891042002c7348e6b0a46242c0138abd0f36008420f88a7057a155c3d689e70c62078c048886500a2213432e87f30322255c088893c8043003c0038ac10016148c0138abf157a1b1c3cd84490e6e157c047833f157e00ac53488c915ca1e1c096400b801e2ae404f82310576208401980071582257c55f800b13ce1fdc0278021012604ac31381250181008641089e70fee013c0038ac10536008406a8165158601a44484021800e2afc55e879b007d002e2af800a80270e9401d400b80162afc003800f004e2af4363802b0f362ae404f8231057620845448ac112be004c279873713ce078c0f0863109d21a740788251054a25cc2388865016e1fcc42586f304da06c401b84330cc1004e0058abf000e003c0138abd0d8e00ac3cd8ab9013e08c4410838905be2b044af89e703c618c432e869d002600ac55e8631157e1b1c3cd8ac10f620a74078895709a21fcc1d580888027004c04780970e6e0dec21d86b314b229a404188cd064a1e1c3fd81cc802700ac4f38abf000e009c55e879b0c621a740f1884d03c22ae404f823110420e2454482df1582257c15e833312e6219423886bf0ff606441c0806f0471002e0038e3f1caa145c7018d5d1572003c5448def004e2af4292802b19be34c4005833d0c5617c455f8e7f0026051404780930f3e33341048d1b026224ac3ab8611075e26fc08183390ede2a744768e5d09d61f8c45f8aa50b7e095c2e585d303160f340b74013800e2ae40078a89004e027c11883891582257c2af8821002600844f68abf157a1b1c3188a6909d208fc15280e103fd008641082df000e2b0455f802b15722af43cd86c70026213432989e70096))) (q (q (ReplayFast.packedGroup 6 0x2c62d805305420e2c0048377000e090c3b7400b9cfe00cc55c805b15822aec002800f00220acc0148ac3157e013c3fa82190a6205b4011802b08a200940168049007201643f085c70016004c2fb8ac6801700340288ccd0412357466f8087004e27040dc8ad702ea34cc6258e3f04b20b2c0748009000e002c0fe89f91a360252008cabf002e00a456183db00960d52007c029158600ba006c029158600bc560800d15722b040148051199a2b0c01682b3157e35740158cdf004a008c2288087004e012401c88bf00b211a2006c029157e005c561804507b601041aa40059572016c0148abb15820acc55f81ab007a00140068ac300a2011c01b8020801b114402e4005957202a41598385000a0b8c1af400580522b0c0178e7f157200a45618abb00b6312c55f8ac1004e38fc0158cdf001a004401a8311000a357445d8d1b0e3e2b5c0ba803b1bde1bb4004803d18b600b41598051009233340b38211002a001c241800f12ed01760138c4b01c500ee55c80a9106d00d601581ba80632afc0188029158600d401d405b87262ae2014cab90566105c3fa82190a6200a416183d8805700ac55d405381ee00ca01acab905661142019cabb157200040198393158100ce55c8001157e0acc55e8451004f00cc00082b3005600c4029802715d60eac23189e90ab200d202cc01306ce016435a40058026001202bc013025d0156009815080a7004c090405180260532027c0130491013600986948097004c051404980260f12023c0130169011600989228087004c03f4041802601e201fc0130f0500ee009877a8073004c03340378026019201ac0130d1100ce0098ae08063004c172402f8026014a016c01311f5009e009856c804b004c02440238026011a00fc0130085005e00987f8802b05f41098ac080272ae455d84f90001003e3f086eb13e215c2005ce5514d61dba004c2af12ba0282003cecd11da094c7718ac31d9a109c0bf40059aba0cf409b8dee8003279c00088211cfe00ac005855f000e2b0455f8ab9000a002400a846f000e2b040048ae113ce000440e8abf103e1b44410802b0abe2ae400b800110422ae440e8abf103e1b44004800715822b84237800b0abe279c42a804d0026003c23782e30a62041437d8990801f142c3f5800110aa11bc0038ac100122b844f3881f1042002c55f802b003e0eac24c8991001d007e0158abf0f421bc40208512802f0bec490850b05c614c41708105108e14f41d583a901a200b42a38499002620f401086270b1611142a086a30116056c2e78a5b0405005600b82fb1242142c171801508a62bac41e40159586001c625802b0abe005c0228e5505f623e47668ac115c2145c7018d5d19be316c3e683111bde0cf4315881d103e38fc55f8d330372005456b883d0042040c0d9858b0a82333407188dd0afe02742e7833906de243c6388a9d11da0d9c28e8e5d03820d0200bc0071582207455f881f00561e8442a801700ba01e43798122802f001c6ae802b19be316c3e6881f0abe207402681b915ae3b345618ac115c22afc36887a11646312c00a883d05160084424858b01c60e642bf815f029e001c560802b0156007c02d401580562afc3d0865d0245004e0038ac100122b8400289e70002207440f88211cfe00ac55f800b0f42157c62d869b109a197437986fd108e01e4051858b007215fa007c0790789002600289e7000220840158abf00161e842af8ab905be142c49082fb001211bc1d286f10a2601ea004c0071c7e35740158cdf0016316c3e68001103e157c4f3881d10422ae416f850b124201340dc8ad702062af42738d3305f61fec28b8e03062237bc19e862b1cfe2afc5608ac31d9a2934004881f0056157c40e8abf0f42039c37981268013312c004802b157e1e8432e8122801320f414580210b1615043458e5503663334071857f120a0d1446e833906de15cc5378a9d11da062472e8371021100164f38001103a207c410802b0016157c0038ac1157e2ae4415882d104e00141c682df095a0bcc4968011077a0bec026802f07661fec55e815f027a081423583f702160372002c81d103e00ac55f87a10abe2b04002805d0de603d2002c81f103a20ac4138ac100562afc3d0855f0116162c37980f48003279c0028007158200045708abf0ff200ac00587a10abe2ae400a800f002611bc171853105c200ac55f8aa7000e2b0457087f90f42157c22d86fb0a7a029c24c899103562124004880c8027142c49080170296163c3e7849d158d003e0058abf00021fe401580151896157c3d0869f154e047c002800715822b8462d87cd19be2ae456187e100260b8c298801f001e0b7459a82e315821f845708ab9028601c41d58837021e21440e4400f9a6606e400780e300be1e14356866f0ce2009408d86a8801f35740158cdf0016316c3e6831115ae263c0cd8001157e2b0c76687a10ff2005409d800f05fa395473f855f000e38fc28b8ab9066e20dc08d80ad15b61e040238134803f1b6c3c140139572004c2854015801e001417e8e55000e2b040008ae1157e1fe473f802b19be002c62d87cd0622195c71f8d5d0a2e2ae442686530cba197c66680791566008c0058c5b0056337c55f8653199a2acc3e6831105ee001c71f8ac11aba145c55c8e0308de11d45618ecd1bde0cf4625862b003e) (ReplayFast.packedGroup 3 0x6e46ae8ad704aa05d40068aba800f17c4003876f001e003455d400f9572003c6668d5d001200ac66f8393158200c40dc8ad71a6638fc002801b003a03bc28b801915160a841658c5b18960962007cab900522b0c005839315821f843fa82e3157e007c01f802f00561e843298057008619b4203400b801e002c056805515762afc00b83db0099003e56083931571002e55c8abb00522b0c3d78ac1002200ba004c02b0375001655c8e7f157e35740148ac30056337c159805b158238fc0168abb0fc20014006800f00a233341048011004a008c2288087004e06e44e08ad702ea013c2e38e550fea0864298824502da)) (q (ReplayFast.packedGroup 1 0xa45618393158200b41718e3f0566013c01f8e550fc214c40a9800700520014001841f1576004c09c4007800e2ae40158cdf00120c441c98ac10062) (ReplayFast.packedGroup 0 0x2aec0008ab91cfe002c3fa8abf003e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4800400a000000080009000000004000800088000000410200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4800400a000000080009000000004000800088000000410200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4800400a000000080009000000004000800088000000410200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 58, 87, 91, 107, 122, 156, 159, 175, 205, 207, 218, 231, 234] 0x4800400a000000080009000000004000800088000000410200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j2.mp hpred)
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
