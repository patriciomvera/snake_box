import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1722dc53897)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x18624c41803) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1be33c4784f)) (.fork (leaf 0xde1ac3184b) (leaf 0x1308b0))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1822fc5b8af)) (.fork (leaf 0xe61ac33863) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16e27c4c897) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1b235464859)) (.fork (leaf 0xf21d439855) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1be36c678cb)) (leaf 0x1da2c4568ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1722dc4c839)) (.fork (leaf 0x1b21642a849) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1f63dc798d3)) (.fork (leaf 0x19e2bc4780f) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e636c69853)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10d613266))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xea1cc2a853)) (.fork (leaf 0x1c22844e821) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0xee19c31827) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2102202402803004)) (.fork (leaf 0x17627c4d88b) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13b846))) (.fork (.fork (leaf 0xe214427811) (leaf 0x11d80a)) (leaf 0x1622bc48831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 91 [92, 83, 75] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xc21642b855) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1121ef)) (.fork (leaf 0x15a2744688b) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1b43584d) (leaf 0x106e06262))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x14227c4e891) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x19631c61883)) (.fork (leaf 0x1ca1b432845) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1b22844c889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f636c6589b)) (.fork (leaf 0xea1942a835) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xb5563234)) (leaf 0x17e2bc4782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1be17c2b84f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16a2644a893) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61d439853) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ba3544e895)) (.fork (leaf 0x16e2bc53827) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b633c6584b)) (.fork (leaf 0xe21a433849) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ba2844e88d) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021f43a83d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x11f88e)) (leaf 0x1762dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x16e2cc4b837)) (.fork (leaf 0x1ae1dc2b853) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239454869)) (.fork (leaf 0x11e23445883) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e2344678c9)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x103e00260))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x7e0dc17827)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1ca1d432863) (leaf 0x129822))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fe3ec798db)) (.fork (leaf 0x13225c4a889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba36c698cb)) (.fork (leaf 0xea1cc2a835) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb155b2b4)) (leaf 0x3b05e0b015a2904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1ba1742a84d) (leaf 0x12689c))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1e638c698b3)) (.fork (leaf 0x16228448889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ea3746a895)) (.fork (leaf 0x1021c437831) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023c440871)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b232462889)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x14620c11803)) (.fork (leaf 0x1422744d895) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x11e88c)) (leaf 0x16e2d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 0 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xf21642b849) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19e27c4888f) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21bc3584f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xca15426845) (leaf 0xbe15c27847)) (.fork (leaf 0x1c22844f891) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ca354648c5)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x4f01e)) (.fork (leaf 0x1762744d893) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1c23746d89d)) (.fork (leaf 0xf21dc33857) (leaf 0x13a844))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb956b236)) (leaf 0x1822c4578ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1822f45a8ad)) (.fork (leaf 0xe619c32863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1aa2d44c895) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1b235c6a899)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x114e22442))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1da394568a5)) (leaf 0x3a05c0b015229852028)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x19e32c6388f)) (.fork (leaf 0xe21a432849) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x13a2540e815)) (.fork (leaf 0x1ba2744a81d) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ca38c52865)) (.fork (leaf 0x2022043e879) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xea15422815) (leaf 0x120890)) (leaf 0x17a2e45a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ee2e45b837)) (.fork (leaf 0xee17c2b853) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23a4728c9)) (.fork (leaf 0x19224444809) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x7a0d416825)) (.fork (leaf 0x14227c4d897) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe619c31843) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xfa1d439835) (leaf 0x1378be))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2c45682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1722d44c839)) (.fork (leaf 0xc21742a81d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ee3cc69873)) (.fork (leaf 0x14224447889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ba3646a855)) (.fork (leaf 0x1de1bc3384f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xda1ac32863)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1a232463889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b627c4d81b) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021e434839) (leaf 0x12964b276))) (.fork (.fork (leaf 0xc214426811) (leaf 0xc05792f0)) (leaf 0x1822c456831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 43 [41, 47, 59] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b21642b855) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x2023c4778e9)) (.fork (leaf 0x10e18d) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b635469893)) (.fork (leaf 0xe21b42682d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xca15422843) (leaf 0x20230440841)) (.fork (leaf 0x1822844f899) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x85)) (.fork (leaf 0x13e2744d88b) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x10c175) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x11b806)) (leaf 0x3b8580af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1021842f851) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61ec39853) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x14227c4e89b)) (leaf 0x1d22a452889)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1be344678c7)) (.fork (leaf 0xf21a433829) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xde13c1780f)) (.fork (leaf 0x1ba2844e81d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d2394718a5)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xc758730c)) (leaf 0x1e62dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee2dc53897)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1e23bc678af)) (.fork (leaf 0x1962ac45883) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1e234467891)) (.fork (leaf 0xfa1b435865) (leaf 0x105603262))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1622bc1882f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x2023045f8a1)) (.fork (leaf 0x1ca1b434865) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1422644a889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f637c6d8cb)) (.fork (leaf 0xf21d42a835) (leaf 0x11de34270))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xb355f2bc)) (leaf 0x3b05e0b015a2a85202c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1f62ec5983b)) (.fork (leaf 0xc217c2b81f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x12e25449883) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd214424809) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1d236464889)) (.fork (leaf 0xf21a433865) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x15222414809)) (.fork (leaf 0x13a26c4681d) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x116a2b)) (.fork (leaf 0x1f61ec3983b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xc3d802fe)) (leaf 0x1762d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 0 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1b21642b819) (leaf 0x12581a))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1ee3d479873)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1bc35867) (leaf 0x133836))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xda1ac2684b)) (.fork (leaf 0x1422744c821) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x19e324638c3)) (.fork (leaf 0xee1bc34867) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x6a054)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3746d89d)) (.fork (leaf 0xee1cc2b837) (leaf 0x125643484))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbc5712e0)) (leaf 0x1622bc54831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1fa2f45689d)) (.fork (leaf 0xd619431843) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1368bc))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x19e32c4784f)) (.fork (leaf 0xf61bc3686b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xee15c1b817)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x12622c41803) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xcb58f240)) (leaf 0x1722dc598a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 7 6 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ee2e45b897)) (.fork (leaf 0xbe1642b817) (leaf 0xce595242))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13224444809) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf61ac3184b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1422741081d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1822fc5789f)) (.fork (leaf 0xd619c31823) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x112a23)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23646a859)) (.fork (leaf 0xfa1d439865) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1ea3cc6a8d3)) (leaf 0x1da2b45582d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1822e45a899)) (.fork (leaf 0x1b21e42c855) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x10d18f) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1aa34c62855)) (.fork (leaf 0xde1ac2782f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x20238440861)) (.fork (leaf 0x1c62ac51883) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1151c7)) (.fork (leaf 0xee1bc33827) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2402803004003004)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021e43a869) (leaf 0x128649276))) (.fork (.fork (leaf 0xe214426849) (leaf 0xbf57723a)) (leaf 0x1822c4568a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xf21642b855) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1161ef)) (.fork (leaf 0x15a2744680d) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1b6354698c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1722d41c835)) (.fork (leaf 0x1c22844f89d) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1c631c61883)) (.fork (leaf 0x1ca1d432845) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1ea1d432835) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb6565234)) (leaf 0x3b85f0b015e2984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1822f45d89d)) (.fork (leaf 0x1be17c2b81f) (leaf 0x12781e))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16a2744a893) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1e61dc39853) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1be35c4f897)) (.fork (leaf 0x1722a453889) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1121cb)) (.fork (leaf 0x1d21c434867) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1021fc3d877) (leaf 0x13065927a))) (.fork (.fork (leaf 0xea15429845) (leaf 0xc6d8623e)) (leaf 0x1e62ec5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 1 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(bitC h 36 1 2 (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19623445883) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1c234467891)) (.fork (leaf 0xe21b435865) (leaf 0x131832))) (.fork (.fork (leaf 0xa611421803) (leaf 0xee19c1b827)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1ca19431825) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1722644b889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f63746d89b)) (.fork (leaf 0xf21d432855) (leaf 0x138840))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xb255d2b8)) (leaf 0x3b05e0b015a2a84602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xfa1742681d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1a22c448889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba3544a855)) (.fork (leaf 0x1021c434851) (leaf 0x110619430))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023f44087d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1b234464889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x12222408809)) (.fork (leaf 0x1ba2744d895) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1fe37c6789f)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xc357f23c)) (leaf 0x1e62dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 0 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xf21642b819) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x15e27c4788b) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b635c69893)) (.fork (leaf 0xe21bc3384f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xee19c2b847)) (.fork (leaf 0x1822844f821) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x5702e)) (.fork (leaf 0x1762744d88b) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xee1cc33857) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xba56d236)) (leaf 0x1e22c4578ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17a2d45689d)) (.fork (leaf 0xce19431823) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1aa2744a815) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b235c64859)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x115623444))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1622bc568ab)) (leaf 0x1762bc568ab)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be33c6588f)) (.fork (leaf 0x1d21a432849) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xbe15c0f817)) (.fork (leaf 0x17a2744681d) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x2022043c861) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xca58d240)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 7 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x16e2cc53897)) (.fork (leaf 0x1ae17c2b853) (leaf 0x122894))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f23a472869)) (.fork (leaf 0x19226444809) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x10210418821) (leaf 0x15a29416825)) (.fork (leaf 0x17e27c4b81f) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17e2ec5789f)) (.fork (leaf 0xe61ac31843) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1141d9)) (.fork (leaf 0xea1cc32835) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3cc728e3)) (leaf 0x1622b44682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f62f45d83b)) (.fork (leaf 0xfa1742a84d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1f63cc71873)) (.fork (leaf 0x14224446889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xfe1bc2782f) (leaf 0x134838))) (.fork (.fork (leaf 0xb212423809) (leaf 0xee1cc33863)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d232463889)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x11620c05803)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe214426811) (leaf 0xc157b2f4)) (leaf 0x1e22c456831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xc21642b819) (leaf 0x124898))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023c4778b1)) (.fork (leaf 0x19e2444788b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e6354698c3)) (.fork (leaf 0x1da1b42682d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xca13424845) (leaf 0xda19426845)) (.fork (leaf 0x14227c4c821) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ca324628c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x87)) (.fork (leaf 0x1b627c4e89b) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf21dc39857) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xb8569236)) (leaf 0x2f8580af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17a2ec5683d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16a2744c895) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61cc31833) (leaf 0x114621440))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1be36c4f89b)) (leaf 0x1d22c454889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1de37c688cf)) (.fork (leaf 0x1d21a433849) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ba2f44e895) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1da39471865)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xc8589310)) (leaf 0x1e62ec59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 2 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ee2dc53837)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x123896))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1de33c5786f)) (.fork (leaf 0x13a2444688b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1a233c48851)) (.fork (leaf 0xda1ac3282d) (leaf 0x105e04406))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x18e31461883)) (.fork (leaf 0x1ca1a432825) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x10ea1b)) (.fork (leaf 0x1b22644a889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b634c6589b)) (.fork (leaf 0xfa1d432835) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xb4561234)) (leaf 0x15e2ac4782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1f62ec5583b)) (.fork (leaf 0xfe17c2b84f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11161b434))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1be33c4f88f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b633c658c3)) (.fork (leaf 0xd219c32829) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ba2844e895) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x2023846c8a1)) (.fork (leaf 0x1021f43d86d) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xc4d82302)) (leaf 0x1e62d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1b21842c855) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x15e27c4780f) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e636c698c3)) (.fork (leaf 0xde1ac3382f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1a233c2884f)) (.fork (leaf 0x14227448821) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xee1a433827) (leaf 0x12c828))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x72064)) (.fork (leaf 0x17627c4d893) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba3544e85d)) (.fork (leaf 0xfe1dc2b837) (leaf 0x126645274))) (.fork (.fork (leaf 0xe214427849) (leaf 0xbd5732e4)) (leaf 0x1822c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xe619431843) (leaf 0x1288a0))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13e2644b893) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1c23646a859)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11762726c))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1f63cc5d8b3)) (leaf 0x1762bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be33c6384f)) (.fork (leaf 0xf61b43584b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x18622c41803) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x121812)) (leaf 0x17e2e45b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x18628c41803) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf61bc3584b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x10ca17) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1822fc5b89f)) (.fork (leaf 0xd619c31843) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f23646a899)) (.fork (leaf 0xf21d439835) (leaf 0x11862926c))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1ba36c6a8d3)) (leaf 0x15a2ac5282d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1f22e45b839)) (.fork (leaf 0xf21642a819) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1f63dc79873)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba35469855)) (.fork (leaf 0xfe1bc3582f) (leaf 0x10d613424))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xee1cc2b853)) (.fork (leaf 0x1c629451883) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1111c7)) (.fork (leaf 0xce18c23827) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x610a212422843084)) (.fork (leaf 0x1b627c4d88b) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021e43b839) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc214426849) (leaf 0x11d88a)) (leaf 0x1e22c457831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xb215c2a849) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x114a27)) (.fork (leaf 0x15a2744888d) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfa1b43582d) (leaf 0x107607262))) (.fork (.fork (leaf 0xca12422843) (leaf 0xf61cc1d833)) (.fork (leaf 0x1822844f89d) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1a631c61883)) (.fork (leaf 0x1ca1b432825) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b22e44c889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1ea1d432855) (leaf 0x139842))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb5d64234)) (leaf 0x3b85f0af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1822f45d8ad)) (.fork (leaf 0xfe17c2b81f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1aa2644a893) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1e61dc39863) (leaf 0x1358ba))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1622a453889) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0xe21a433829) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xda1341680d)) (.fork (leaf 0x1422744681d) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e6394718a3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xc658523e)) (leaf 0x1762dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 1 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x13623445883) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1a233c64851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x9611421803) (leaf 0xde19c17827)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xca18c22825) (leaf 0x1298a2))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1422644b889) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1ea1d439835) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb1d5c2b6)) (leaf 0x3b05e0ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xfa1742a81d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1e638c69873)) (.fork (leaf 0x1a228448889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3746a855)) (.fork (leaf 0x1021c436831) (leaf 0x110619268))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023e440879)) (.fork (leaf 0x16a2b4548a5) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1d232462889)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x18620c21803)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1be35c6789f)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xae15429843) (leaf 0xc2d7e23c)) (leaf 0x16e2d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 0 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1722dc5a899)) (.fork (leaf 0x1b21642b849) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe21bc3582f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xde19c27847)) (.fork (leaf 0x14227c48821) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ca35462845)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x5602c)) (.fork (leaf 0x1b62744d893) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfe1dc39857) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb9d6c236)) (leaf 0x1622bc56891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1822f45689d)) (.fork (leaf 0xce19431843) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1b235c6a859)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11562326a))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x17e2dc578a7)) (leaf 0x15e2b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x19e32c6384f)) (.fork (leaf 0xf21a432849) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xea1541a815)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x2022043c871) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xc9d8c240)) (leaf 0x1ea2e45a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 7 3 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17e2dc59837)) (.fork (leaf 0xbe15c29817) (leaf 0x122814))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23a4728a9)) (.fork (leaf 0x15226444809) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xda19416825)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe619c31823) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1101d9)) (.fork (leaf 0xea1cc32855) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1f63cc6d8d3)) (leaf 0x1da2c45688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17a2ec5583b)) (.fork (leaf 0xc21742681d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1a224447889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ea3646a855)) (.fork (leaf 0x1de1bc3382f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xa212423809) (leaf 0xde1ac33863)) (.fork (leaf 0x15a2a4528a3) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b232463889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1021e42c839) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xc0d7a2f2)) (leaf 0x1622b448831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xc21642b849) (leaf 0x124818))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x2023c4778d1)) (.fork (leaf 0x13e2444788b) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b635469853)) (.fork (leaf 0xda1942682d) (leaf 0x10960b414))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xba15426845)) (.fork (leaf 0x1c22844f899) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1aa324628c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x7)) (.fork (leaf 0x17627c4e89b) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf21dc39867) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb7d68236)) (leaf 0x3b85f0b015e2a85302e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17a2ec5689d)) (.fork (leaf 0x10218428821) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1aa25449815) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e61cc31853) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ba36c4e89b)) (leaf 0x1722c454889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1de344678c7)) (.fork (leaf 0x1d21e434867) (leaf 0x12f82e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x420740c815)) (.fork (leaf 0x13a2544681d) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d239471865)) (.fork (leaf 0x1021fc3b86f) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xc7d8830e)) (leaf 0x1e62ec598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 2 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x16e29c4b837)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x123816))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1e234467851)) (.fork (leaf 0xda1ac3284d) (leaf 0x105e04262))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x720dc1a833)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ca1d434865) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1722644a889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be36c6589b)) (.fork (leaf 0xfa1d432855) (leaf 0x11e635270))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x11a804)) (leaf 0x2f0580ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1762ac4d83b)) (.fork (leaf 0xc217c2781f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1a626c49883) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd216424809) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ca2b452825) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xd219c32849) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x19222424809)) (.fork (leaf 0x17a2744d81d) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x2023846c8d1)) (.fork (leaf 0x1f61ec3583b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc4581300)) (leaf 0x1e62ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1822e45b839)) (.fork (leaf 0xc21642a849) (leaf 0x12589a))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1f63d4798b3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e635c69893)) (.fork (leaf 0xde1ac3384f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xde1ac2784b)) (.fork (leaf 0x1c22844e891) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xde1a433827) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x6d05a)) (.fork (leaf 0x1b62744d81b) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfe1dc33857) (leaf 0x125e44274))) (.fork (.fork (leaf 0xc214427849) (leaf 0xbcd722e2)) (leaf 0x1822c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x17a2b44e83d)) (.fork (leaf 0xd619431823) (leaf 0x128820))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f23dc798d7)) (.fork (leaf 0x10f195) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1c23646a899)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1ee3cc5b8b3)) (leaf 0x1762b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be33c6388f)) (.fork (leaf 0xf61b435863) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x4207c0e81b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x14622c41803) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xcbd9031e)) (leaf 0x1722dc59897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 7 7 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1722dc4b837)) (.fork (leaf 0x1ae17c2c857) (leaf 0xced96242))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1e23a472869)) (.fork (leaf 0x15224444809) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x14227c1081f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1c61ac33863) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023e47b8f5)) (.fork (leaf 0x16e27c4b893) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1d439855) (leaf 0x13783e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1be36c6b8d3)) (leaf 0x1622b45288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1722d454839)) (.fork (leaf 0xc21742a84d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1ee3cc71873)) (.fork (leaf 0x12223c46889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba3646a895)) (.fork (leaf 0xde19c2782f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xd219c32863)) (.fork (leaf 0x1c62cc51883) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x19231c62889)) (.fork (leaf 0xde19c23827) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x640a813024043084)) (.fork (leaf 0x17627c4d81b) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021e43a839) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xbfd782ee)) (leaf 0x1622b454831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 91 [92, 75, 27] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xb215c2a819) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x2023c4778ed)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1da1b43584d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1722dc1c837)) (.fork (leaf 0x14227c4e821) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c632c61883)) (.fork (leaf 0x1ca19422825) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x5)) (.fork (leaf 0x13e2744d893) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xb6d66234)) (leaf 0x3b85f0b015e2a84702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1be17c2781f) (leaf 0x12789e))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1aa2744a893) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1e61ec39863) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee35c5b897)) (leaf 0x1d22a453889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1a233c6588f)) (.fork (leaf 0xf21a433849) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17a2844e81d) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d2394718c5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xc758723e)) (leaf 0x1e62dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 1 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd259d338))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1da3945686d)) (.fork (leaf 0x19623c45883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1c234467851)) (.fork (leaf 0xe21b43584d) (leaf 0x1318b2))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1622b41882d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xda1a432825) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1b22644b889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be36c698cb)) (.fork (leaf 0xf21d432835) (leaf 0x1388c0))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xb2d5e2ba)) (leaf 0x3b0580ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1762cc4d83b)) (.fork (leaf 0xc217c2b84f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x340580a012223846010) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021c434831) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d234464889)) (.fork (leaf 0xe21a433865) (leaf 0x12e82c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1322240c809)) (.fork (leaf 0x13a26c4a81d) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1be33c4f85f)) (.fork (leaf 0xf61cc3583b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xae15429813) (leaf 0xc357f2fc)) (leaf 0x1762d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 0 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1722dc5a839)) (.fork (leaf 0x1b21e42c857) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x19e27c4788b) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b635c69853)) (.fork (leaf 0xe21bc3382f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xae12423843) (leaf 0xa213c2684b)) (.fork (leaf 0x1c22844f821) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1131c5)) (.fork (leaf 0xee1a433863) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x6704e)) (.fork (leaf 0x1b62744d88b) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xee1cc33837) (leaf 0x125643274))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xbbd702de)) (leaf 0x1622bc56831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xe61ac32863) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b235c4c859)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13683c))) (.fork (.fork (leaf 0xba13425845) (leaf 0x17a2ec568ab)) (leaf 0x15e2b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1de33c6584f)) (.fork (leaf 0x1d21a432829) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ba2744681d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x2022043c841) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xcad8e240)) (leaf 0x17e2e45b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x16e2cc53837)) (.fork (leaf 0x1ae15c29847) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d239464869)) (.fork (leaf 0x1922a444809) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1c2344678c9)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xea1941a825)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17e2dc5789f)) (.fork (leaf 0xe61ac31823) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x16e27c4b817) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be3746d89b)) (.fork (leaf 0x1ea1d439865) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb0d5a2b2)) (leaf 0x17a2b44682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17e2ec5983b)) (.fork (leaf 0xba1542681d) (leaf 0x12681c))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1f63cc69873)) (.fork (leaf 0x16224446889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ba35462855)) (.fork (leaf 0x1021c437869) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd212423809) (leaf 0xf61cc35863)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1a232462889)) (.fork (leaf 0x398370680ce18823026) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x12620c09803)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1be36c6789f)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13c848))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x11e80c)) (leaf 0x1762dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 0 2 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1b21842c857) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023c4768e9)) (.fork (leaf 0x15e27c4888f) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e635469893)) (.fork (leaf 0xe21bc35867) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xca15424845) (leaf 0xea1942a845)) (.fork (leaf 0x1822844f891) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ca354628c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12b826))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x4e01c)) (.fork (leaf 0x13e2744d81b) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf21dc39837) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb8d6a236)) (leaf 0x1622bc568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xd619c32863) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e61cc29833) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1f636c5d89b)) (leaf 0x1d22e454889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be3446788f)) (.fork (leaf 0x1d21a433829) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xba1540e815)) (.fork (leaf 0x17a2744a81d) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ca38c62865)) (.fork (leaf 0x2022043f879) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x120810)) (leaf 0x16a2cc4a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee2dc4b837)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x760d419813) (leaf 0x3dc3f8780ef1d43986706e)) (.fork (leaf 0x15a2444688b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1da1b435865) (leaf 0x106605262))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xea1cc1a833)) (.fork (leaf 0x14227c4e899) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1c631461883)) (.fork (leaf 0x1ca1d436865) (leaf 0x12a824))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x110a1f)) (.fork (leaf 0x1722844c889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f636c6989b)) (.fork (leaf 0xfa1d42a835) (leaf 0x11f637270))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xb4d62234)) (leaf 0x17e2bc5382f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xbe15c2781f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13a2644a893) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61d439863) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1de33c5788f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d21a433865) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xba1340e80d)) (.fork (leaf 0x1422744a81d) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021f43a86d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x11f80e)) (leaf 0x1e62d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 119 [120, 117, 115, 127, 103, 55] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1722dc54839)) (.fork (leaf 0xf21642a849) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1f63dc798e3)) (.fork (leaf 0x19e27c4780f) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e636c69893)) (.fork (leaf 0x1de1bc35867) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xb215c2a853)) (.fork (leaf 0x1822844e821) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x38c3986b0ce18e30843046)) (.fork (leaf 0xee1bc33863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x79072)) (.fork (leaf 0x1b627c4d893) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xee19c2b837) (leaf 0x126e46274))) (.fork (.fork (leaf 0xc214427811) (leaf 0xbdd742e6)) (leaf 0x1e22c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe619431823) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16e2644b893) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf21d439865) (leaf 0x11762744c))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ea3946a8c5)) (leaf 0x1762bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1de33c6384f)) (.fork (leaf 0xf61bc35863) (leaf 0x130830))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x14624c41803) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x121892)) (leaf 0x1ee2fc5c8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 99 [97, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b2a168cedd09be3b7a164cf230b463c9215fca1d0a0d0ae64868b5f121504f6799813d1e690ac61588ab085671fb43f5812885631c445b48712855f2a0456542958fd21f9c09442818d661bf213ecabb0d5a273c4d3427b8f462dd43d2427995661e4c5ba879084c722f4481425f899e2cd4268425d957624cc4e389ac84b724f409442598fca2afa12bc13d0b9905f60be875b15790956237850c849f0d8c1af8126849b2af425584b300ca136c095420f86ce083a124c53d0a7e1e8a123ca831041090e5398a5684832abc16c808f01e508f610a82cc8477109c211812a847321c443b8aca846f2afc52e8b8b14b108d6238857c844f1c04557421392da084a10dc9b3135e2b2a109c971025908060ff8201041f0d94093420d8b7215c2105c57104070f741ed8126822f2ae44ab811712b5080655781ff089e049c192838883ff2abc227809101dd07f61d883b7025507ee7aa8f6482d705ac6d741f982d636b20fbc16b1b5507d60b58da883db05ac6d34143828633220f4c143198d079e0a18cc483cb050c66141e3828633020a3c147197507860a38cb883bf051c65b41d9828e32d20e9c1471965052e0a58c9c83a3052c64d41cf829632620e6c14b192d072e0a58c948393002c64641c582fe30d20e1c17f186507060bf8c30836305fc61741af817a304a0b1c163180506a60b18c0082cf059c5fa418582ce2fca0a4cbe5030a05245eb41a7830a2f4a0d2caa90cf1068e4db8aba83430cd44598abc833f2aec4d28b811351067653986730fe9066e1b0851083332aec49989c71345065e3d68b5f0f5506563628a9710c106063978731159505ae6d180011b490586098892712822ae4048808682bf302c60680a18cea028455c414b992204cc6494147995e32c43b04145993e2c346504143997a04dc65f414198fa31ec6278b0518a1002e0058c7718c9002e0ca814502fe30dc0ae8c2902d630640b18c0902c2050c0a3814b02be05040058f631ec22e62005c00b174d05060a08bb482bf057c5df414b82962f320a3c14717b9050e0a18bec82c305845fd414582fe057405e816302ce312c6268c3b186a30946138c1d182a300c5fa8181029205145ea8bd717a22f1405f8bc283032f945f08180832b05fc0ae80bd18c2318c6278c510326311c61a8c271826302c5788c0c832731446278c3915fe30ea0c2c185178204bc5e14185828a2f120c0c70b156105fe61581351859057605e816b182d02f60bf818102ba05240a28be717d22f845ea8bd717a22f1405e8bc28303059c5fb417f82c630120b5c16b02ce05845fc416b82c6301a0b3cbef00062fc20b1cbfd02622ffa0b0c14302ba2faa0a1c14702862f6a0a3c14b028e2f2a0a5c15f02962ef20afc15f02c23d847af8b9682c3002c5d2415f82822eca0aec14302922f620a1c14702862f220a3c14b028e2eea0a5c14b02ba3d7c7ae8b9482bb002c5d1414b82822ec20a4c143028a2f1a0a1c14702862ee20a3c14702923d747ad8b928293002c5d0414782822eba0a2c143176e05140a38f591eae2e3a0a3c00b173905160a08baa8287050c0a28f5b1eb22e420a2c00b173d050e5d6814195562ea2005caa7173500260048b57001504fe0048b55001504f60048b53001504ee0048b51001504e60048b450015001e0048b29001500160028adb000d04de0028ad9000d04d60028ad7000d000e0028ad5000d00060008ad3000504ce0008ad1000504c60008acf000504be0008acd000504b65568aa9158d04ae5558aa7158904a65548aad1585049e5538aab15810496544800a824728b400541219456002a08fc8d9000d047646b800682372354003411991a6001a08bc8d1000d045646780068227233400341119196001a087c8c9000d043646380068217229c0014109914a000a083c8a30005041645080028207227400141018ede001a07fc76d000d03f63b4800681f71d9c00340eb8ec6001a074c7470005039e3a2800281cb1a8c00340e38d42001a06fc69f000d037634d800681b71a6400340d38d2e001a068c695000d033e3498006819b1a4400340c98cb2000a063c655000d031632980068187193c00340c18c96001a05fc613000502f630880028177001c30780048173001c3068004816f001c3058004816b001c30480048167001c3038004815f001c3028004815b000c30180008153000c3008000814f000c2ff80008147000c2fe8000813f000c2fd8000811b000c2fc8000811717a400440858b920022041c557001102062a7800880ff0d5c002407d86aa001203dc353000901e61a8800480ef0d3c002407586360002039c317000101c618a800080df0c4c000406d86220002035c309001101a60d3800480cf0694002406583420012031c19f000901860ce800480bf0324002405d818e001202dc0c500090166061800480ab03040024053817e0012028c0b90009013e0418000809b01e4000404b80ee0002024c0730009011e0388004806701bc002402f80da0012016c06b000900ae03480048053018c0024027805e0002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x4cc0c68164861f0c3c55842d582620b5216dc2db1561083655f83df041908f616c823c8a732afc53789e114ad14de3dc820918fa31ec396872708620544557453588322cd420d453380a2017420b41b9957626945b689ac836f2acc0db8b090371002644b80091436275455240cb826a032a298c579157d14be2b88abe8a5b15ec55f4529800e226a1fcc3f91571148e00088a8827704ec518451593f22af209fc13f0bc503ce0798aae8a0704d4352450192b22ae227fc001063d13f64ad8ab889f3000c32b44f7935a2aea27ac9a5157513ce4d38aba895712ac55e446d826605921fbc3f715710fee1fd8ab887fb0ff455c440188022ae209cc13908d90ffe1ff8ab889e304dc3b844e78262021a076c0ed155d03de07b8aae81df03bc55740f181e22aba07ac0f5155d00c6097803089cb26ac55d435d800a0d72259c4b3157912a62548abc895f12bc55e44ad895a2af2258c4b1157906f60de8ab289ab06dc55941b383662aca0ddc1bb1565131e0998748898b268c55d44c393fa2af2260c797156512f63c88ab2894f1e6455944a58f262aca251c9ff1579128652c8abe893f297455f449994aa2afa24bc9f51579125652f8abe8927296c55f449194ae2afa245c573157d11ae38b8ab088d304c432e44678e362ac2232c7111561118e38c8ab0839f1c4c55841c18e2a2ac20b3c1cf038232146438141156231946358c5502ce118661c8c3b08bf1b2455d41c1838231920dac1b51565116e55d89b50d72067a1b5c36b06da049a214cabb0a1e143454d842888b333fc3db8d0088ab11ec093444b92f6260c565440d881a2f8a0e0c1c118dd0b261648f28888b0b24793415f82be303a1f5c3eb183d012601f8049071511061388b0f04e910fe0bb806904e50ee670a83b91c2d10f66a688371a9d10ee28e853f08de143a21bce6712e639a221ac63b14321e8a03cc38900f20e2a218c7c1042204b4002812a885f36240c98d86885b356c6a68b271a9d10ae4be8aca885323844d14421868a134a20fc33107f1107631f8ab088231214207c53d05e7143c59c8506848f2aec10d834c83932af419885a10955070e55780f715be03ca0d7c68d048d064e44a8ab082ff0b74162417d846608c4093417b8d1a1c420aec2f3157d052e55e84770a3612aa0a3c12f0c3505160bd817d1565050e4948925025103862128421159102f655d89a71706268a005c145081e050c0a38163195a052c0e181af001602f40ae817f191a323c0c981c9187630e463e8c7b1816303407086d1155d07266098c27039230ec63e8c1d0e122ac20e4cc35184630cc6248c5d18ca31ca0d7c1af188607240a08c58838707240a081c318ba31d40058c8e881f332c66a414599d2339c2078cd7028a3362207c163195207840f481d19996334a0b1c1d1081e070463a81630386317a207cc8b038231bc63241c182c6316c62c819302cf052461f4163829206bc62241498382103c208816302ce10340a4441182be3042207c3eb184110365588bdf0c7e2f82205cd95000e365a204cdcf000a3742203cabb1bba23846ef440595623a5c4eb8e98874f10141d38abd1df2285c77d440595663be42968efa874f3be428f8efa85930b2479283851e450b2655e82c91e4a0e9c79142c985922afa1facf45027e3d1a0e2cf4d00123d3a0e1c1af189207141f5815d184906be0e183f502be06ba1fac3eb1845057e605815f155e027460643f39b860d1c6e043f18132025455c89b5155d0fbe55d825b025223744d143ed957a11bc12642a59a9a0a946a743eb98360c1460e43e998f631f439e873902590f9e7078e231c4a385470b8e09167a37fa1f1cab907a60c9420043e1957e297452f893d05290f36096813502550f2655f8a6f0faa297213ecabb11be09f21e1c6230f350f0633687f4877b2af408e811513f10eee35486210c35037e55886810e26037c41340eb9dba139476f40c78f4e03ac063812c81c72af44fd8b7f13f9034e55880d301c61c4a075c7a301d61e9a1d7c3d1078e04aa1d6c88f0ebe1e8a1d5ce671cd20c1c4c28ab887532afc52a8b8514b9066e29d819a874f163c1d2c38515790e8e2bb8abe873f2acc29281b6873b1e54559439b92562aea1c2ca710b262afa1c1cab10e2a033c1c0c72102590dfe10b8219024d0dde28b852115910dce3818aae86e32bcc139436f956605cc0f581ba86d30a2c0b9827486bf1664147827086b72af428e847909550d6626d84dd02550d5e06a80d7024d0d56247848d024d033e5588715019e1c421a9c1fd07150d464ab8ab8869f27dc55e434d93522aea1a5c28d02550d2604d80ee868326044c3812c867f2aec4d58b6f135909be1378aed04e50cee19e84db09a62c4c266433995762a5c49f86cb1345096e49f825a85933c8c79282c914ea2ae219ac53b0a190c862d083f8863b341468d42919a9a0a446a7431b89020c6629d8506862f257c55c43158a7a141a157ca7d055d0c4e39187c511350c463a78748861f1b5436e8714861b141c5a4850a86173c3409d8f0e86132c8416243079cce10a473443058d1e2ac2181ce391c9d0c0675181391d490bde79782f685ff12042b842fd968215e217dcb8b04f904f609e8f3885ef04f479b42f38af62c7c2b842ef858e2c7416142db8daa1b7438b42d58d4e1972169c7b10f6a)) (q (ReplayFast.packedGroup 6 0x19667608ed08caf350432acd251a5913f60bc826c868335344208d4e81cb399c1a08e6881bb039406e84fc845b05e4258422b845608b40934653843a087c093465199fe1ee4680463d9d9a0b442d38ed51dca189a312c4d90c49161e2c385bd0b123a0c2c781f50c79190e41786428c9f18ec558464d81a613f2325c7af057e1e92324cc7d18f6191e0a88157025519162638128842704b410988bb12d1190e41a8aca8c83397c73940898112139a31fcdb1034236ca252c4a50186129a31ec5a71d6e189c316cec50c533b5477246278ab6101409e844503a20bdc0f444bd8eb212f2312c4d71591030606080c5039d1876419812c85f30be4564461b832e18663b987770251185e6968d408c2b14f428346139066209a308cab113a62ac4346863b08c903f61a780fd0945183e3ae88311051183655f82210b22122a2d2c86b0c010e962d283a48c17246c48b8aca86672af42928ab30eb2285c26141a183420ccc55c46098a4a01041c44607825217d40a34605860a1192301c8670c031dd443045ff9566135458581bc8bfb14fc29d89028bf722c424b415982b6056456445f98d021c7c38e45f7956614940bc81b48beb1dfc3be81288be70c1423245f1915a22e429145ef94321ed43d342cf85e20b3a063c903120e043c06344738ef61de4094438588ea11cc0934119898604641a7437f870a162c2494165824e0dfc0b245ed890e11bc2408abd0bd329bc248455f8abe17a2050c0a1155d07be55981ef007e06da2f5caf307fd17a61c2849088ab11e422a4349955e0b8c1a445e7957a05e4295833103922d1c25445e5864a13fa2f1c1750375178601c85a28bbf07ac0f7823a8bbb2acc2958179036917660f581ef0255174e04d83f88b470cc42958388870b0e142d18abc8b9f2acc171816d0369173601b80308b9727844f181288b9327842e3c8bd0a4517164db84511571170e4db89b5155e1494020838a8b7b39cc73a83071cb638f472345b9854609aa2d9c51b08de066a2d7c4d90b62134a2b0c5bf031e13222acc09701e5155e7218e568aab386c71845539bde3812205cdef1c15101e20584068aa3354c6b344319aa635b2217c3131a7910366948d3c881334a46a141e383c6346a0e5c1cb19ed0fd666e8cf687e7072c67843eb99ba33c20f6c1d9085e38720ecc1a90812381a0d4c3eb035207640f68db887d70fcc6f841a987d606a42ac8d7e87d70f442ab8d6887a30f342aa8d54879b0c4c2a98d3e86270c4c2a88d2a8627078c2068d1c83c7074c1fa8d0683a7072c0f18cf28397074c0e58cde800f21cc0038312810f04c406a8091045a021a1e3c3d1122624741e383cc874f1ee4104843086172a7c4c54149829215820c2c14918d606141f58c8283a705240e983a718d90b2618582c88ab7156c16445ad9db63baa2d5ced91dd516a676d8ee88b4f3b6477445939d723b2a2c7ceb91d91162674381f68b0f399473c45859cc639e22c1ce651ced16067318e768aff38e4728457b9c76393a2bcce111c4d15de7098e268aeb384c714457383ce37ea0b5cd7302d515c66ba816a8adf352c6af456b9a92357a2b4cd4b1ac1159e6918d348017002c6894563801634422b0cc6b03a505262b081491881158661e8c56838b3cf40e241e99e7607120f0cf3d1e81074679d8f4082c7058c67d41a782c633e2005c163001633f20b3c1a719c1058e2b081d103d207840b38163195515860d38ce48abb069c67141c59e7e071209ecf3102790b2678f82c8888b3c6c222430b9dee0c2a2adcef5061507e677981f8880b3bc40fc41f79d2a07da0face9303e90c067488301080a3a72180c3011d5110be701840987e637b20f3cdbf03cd07966de81e483bf36ec0ef44079b6e07621f9c1ed080e10246da83f31b8910262048dd2880f101c6f0416b9b0a05aa0e6cd83039906c66c081b0881735f40d441ed8ab207b42058d7b085e362a205c40b1b3115666b285579aa2155669d85539a4e154668c840d9a060fd667781e38396336a0e9cc810309072e1f583f503c6074c6518c7f03950fd66658ccc87d731a41d3cc3d18a5057e5e8815e83f72f3c0af41c583f607141fa8f4a838b07147a941fb83f60e9c1fa8f48874f07147a8430b86163c2c1d38f0086170c2c78a41f983f23c241d38efe83f30c2c78941f783ee101475041f786023ab20fac1f5080a3a7a0fac3011d55079e0f381f507e637320fac4091bb5079e2038de883cb07940f383f31b95079e2048dd883cb101c6f341df83be07941f98dc883cb10246eb41df880e37920ecc1d903be0fcc6e341df881237520ecc4071bc505ae0b581d9085e364a0ecc40b1b4107360fc81cd085e36420e6c40b1b3d06c60fb81b1085e363a0d8c40b1b3906a60fa81a9085e36320d4c40b1b35069e0d381e702ce329c0ef41a7999633420c2c18503ca07640e68ca4830b332c667415f83620fac0af81a9030a069c206454f8c4a010c557454d9e0614fc782454b93c61d443ee84c68a933a3474585491d161144746454983462ae2105c9d71561062e55f85b504150596099818b02c910ae16b817904e50eae7338e69075610aa1e1c131011e021a1ddc13308ea05bc0b2437195661ecc1e14369851605cc1b88368864f04bc1dd431182660c4218fc001064e11cc18f4543826202441eb808687bf) (q (ReplayFast.packedGroup 6 0x49a3f6c7db09211f8e5368abe8d77172c25045a58d720cfe44387e50b49036655d84e5067e0b1c35d80d9155d1f8610787d98a3614220face8303e9015e02b80308f9b18e406347a98f661ea23e4c2d904e111fe07a8afd01d911f623e847f024d1f1e203858e8f8b37ac6f947c387960f3c56447bd83a6078c18e81f319d51d1e557809503851c4e73783018e2639fc18043738e8e2aea02fca071dbd016e3938ab080b3016402f827080a7014c02d8270844f2abc1138b5906e519fe3d9867e8f6f222443047ab8fc61f8409447a3929e254c1a740ff81fe04b23d0c021003e192455786fd15611bce3798404879f38541e78e168f3f22bc29143cb9c2e0f2c70a479b9c2a2cf470b479992560f5455c4797957e122c5a185308f2b273c31d89068f272ac44e78464837b2acc0de8ae303751e464138b731049117e22f8c3b071d1e3e55d83d5157224ac22d46258c4a053c0aa835880ff01fc095405584da015413947819a7210f43b8cd411aad18b6388862c86970d2c55d425d939e2ac20cccabb03322dac12e434b89ee2dac262411b82362ae2145c28b06951dbe2c8857c80ef132403b84d08edb24c449a81288ed700341b380370ed10fb601b8388865f2af42d0832f07d910b66ae842d1a723502161c2cb15fa0b0a3b4c12706ae00c23b3c6390eee18863108146830b06141a0812c8ecb13ac56443278eee0c9a3b1c2c11ac51cee55982dd09a90e3655d873b09890e2e1c68b2b071500be017804701d9107e2e289b5083e2ae2024c079009204aa3adc7111d891d5e195812a8ea32cac1fe474d8a7a13223a5c6cd0d9604a23a4ca8314c1106620c8b31082d1d1e46e85ac89470cbc09540a189462af204ec09d01411d0655985250e811d1635280030255128e28a8b7109451d0e001843302551d0602081b486a70d841a9473f831a132239ecab9115e29b418b473b91be0fba39cc16d05c609b2398c04304f11cbe01e812a8e571b14558445f88be2ac233ccdff1c4237ac2a945eb81de014c0784211910a19e2104ccff1a020824108812a87c70f4c19285eb07c50e0638f83808e5306d403084d48e372ac40e08b6308c5018e136806304e10e4619583908e331d8426641838c7607020b4c169030611b22f2c3d306861792301c88d0c051c5e50b83610a151c0e2ed85d709211ad655e851b039100e65598179007206d21c7c14118c90e1e1c38b39071d189e55c862707ed18f655c809b0e061684313cb3f07f116b64e786c50989161e09b812c8a9b153476b85ad0de6189a2a4c54d0a921ad47128e371c3e161a2c4c54d0c7915762a68626880f15242c443018a920c020fdc1fb0ab906a631f840682bf07ec31f815f0352382a0efc63f03bd0f460fd815f07a235b20f2c63f03c915ce31f8572834f07ec0d3416783f6059a0e5c15f03f6072a0b1c1fb02c507660fd863f02be0762217c1fb02be10ba1e6c1fb02be0f320f6c15f03f618fc0f68e3087e7057c0fd83f28e2b057c0fd83d11acd078e0fd815f03c5074e0fd815f03a505060fd815f02810c4e0fd815f0626350a2b3c00b0acd156e2a6855a8593153416441f98a9a07e2202c54d0809164e35a85928b1f1ad42c741f58a9207d20fbc5491d1207da389c6b51d691c4635a8eb68e1f063c236470d95761afc49f84c4805b06d401681ba873b2ac405a862f07050dc655983710c461ecc1ce470b925a24bc094407b80f604aa1cecb7107390f1e70a83c71c2d1c2601b80ee823726d408d47079a9a0a8c6a74705876e00f41c747039572026c2d083f68e032afc3f28a8309311bfe16c82c48dfb31f43938c7a82932ae471f830702911bee0a7814d06ed1be62ed834c8ac7172c2b181288deb0bc416546f39dce3b3476846ef9dba1a9476f46ed82be07ec0e9831d08b11bae29286e78a122d2c28546df8b8a139236dc2dd05990ed617180ee87670ecc1da8ac88db3026c04e83508daf2abc0788aed01e918ae315861f028d1b4e0bc86d28dab2abc020844f069113f62d084fc8da7010429581be8da30bc416646b3827a111417b86b28d6321ac04d8aae8ac72af453688af069d002e0fd85630da233ac36786b100151b460d3800a8d9f07cc66b46b59d5e121c75841fb993e0514650415f8d6a057c2a781fa8d6b2acc0fd804502bd1ace7a181c48d63059c0b146af8d7e1a1c23445138a76144a354c45919b11a9e1a2853b099100d655980350a3a05e40da46a59422283c09644498892114c56445e383d6178a351c6c30c6a051a350cab1139d1a7e35f86c30251184e34086128d3b1c8c3928aca823719cc1a8411582360454280469b956204b431883828d332ac438f868108d51a5e29e851285ab1a1c16a451f8a3e2af2228c451137a2ae234ac03900610ac6558868d05611a4e1ac825e8113029404446918e561ca4565464d81b619322d8c51d0a11095e2d882568d1f1ebc3ae87ac8d17019c09546898f5e1d740cb45879c6a393472f85868c971d7432546838a7e241a33fc7af025919e63d887a689fb026c27e40db81b603340e74677830e137412f41859a9a20fc6a741499c8e396c7374141829205040c24675812e1762337cdf31c1119b667f87c71a0119ae34381288cc71d4c32fc8750339197676e8a111dbd03ce079802b01dd07ce67f81f31a01196e73384391cd1) (ReplayFast.packedGroup 6 0x1a6214fcd4d053e353a456c16d08d9037608b80dd025922ae31d83ac908724245ae890c90731f4c16a47bd8f72135208dc8af02351626489812c888b20cc4188643122204b217bc44505ed11861d28a6d09550e3e230838e87cf20e445683e68a9b22b40f3854d0b12210a376c8ab08c21ef22a4c839115a152231fc8ab08c21bb22aec8ad0ab9155641c855482bf22ac230863f02bd0f4623088ab07a115fe41c857e860720e418141cb88c2072a217c461115610ba1e6c46111560f321f9c46107e51c5623088ab0e29078e23088ab03c5074e23081d2828311840a0431d91560c72189c8ab08c20c4a2b3c8ab0acd002e455800b1a4634da09ec8ad02790bde45682f691c720e471a48db9156348246cc8ab1a3d235e41c8e368c3b20c430e41ed82f2163425541d9915620e423081d90aaa22cc0f646b3915a0b2435948d5852234e2469c849026a1a92468c3a5118a189a467c7610d4d233655f815d044a080a465c04101d923266ac8d250819231e11d8ab8918b29b404d8ab891872124265428f8b7e0a3a2ddc63b019e031a14dc29b15910cee2dd833a886310c40d848c1956601040b747ed957e29bc3f648bf8416272c20a416f956605bc45bc52b0369212e0b8884a87ff0f6449383fe907b124c5c6883c8cd70b0445b866b05e522ee1a184168cd72ac44468abb139e1b1c31d84650cd621743bf877d0d0e154409485fd020e16b2335cab1143a14f429d89cf0c76119406787cd10ae2374335407f9562273c0c1404780ba011c03f466b875a19aa45cc6870aa122de242848306ad22d606788568fef2afc49387f6916737fc3cd48ad9e561704796442d9a8e10b2151c5f5111a218214fc2a3053e04aa2b7c2210add22ae68a82231a2d12be2598b0f095d22a61458440914f00fc1db838a914b1d6c76a455191ba237c09443ed889e0fb20a5cabd0662052a2a7c551035101162a780451565021e05883d7010d1d9e35b88df0ecd228e22a8508845b11dc2c6822c910b113c44248a198fa31ec39b87351595227e293850a8edb04a43b68522913b11845588c650dfa074a44dc38f08c3118455848998d923832116cabd0a3a08b244bc4770add0a660fe82990765225655e85a10a3a05e413684550961224e4cc89a108c92246292850a91170b5c11082c4910b2ae4198863c8b0f10cc4c085869103128c11d812b06b20d721d7ce15075e385a43ec1b11aae35aa43dce150ffb1ff470b43d387a6049a209c413167e1052436c86d093103de55786d701ee171436c414982920c0243cc16f09550eee0c783ba836318fc0d841a98c7e06a20e6c63f039915c631f857082d718fc0b541d98c7e07620f6c63f03d921ce1a282b890db2de424a486594c61a7242dcab9025608ec19583fe8d070e9424a45878b0e04aa27fc53b0d050cde19b84fe90b3113c55c467588020ff4195867490af273c063454b8ebe152a1ecc3d912562ae2080c119020204b23a4c9330e91214e237851d0a1918b62da85c1093d15ee2a2830c87cf37cc70783e70aea38dc2bd8e4b0b02397c3e38e730b4e07d4316855c84872afc493824284db05e416b8653012609b2428c6ab10d22182427cabd02ee1374258484d886e394a32acd5b085a10f432a484b8b4209b2424c4ed09de04aa27ac5c5089e13d44938ab88f5318cc3d448478a4a14223e6c8df0f991f2e67f87cb1a01211670a891d1c2d210e75d8ec08e8b149c28d8496894f13bc3a240ff894a03fc25346118c22223c55848418c661ecc3d347dd800a04b2301ca970fb6180a3a2c4ed0e891ebe02987468e9f0194259474d813e029c3b9874f0ebe1912147c1910e990a26147828915911d4e3ee87df025113c63a988310f5e13c241ecabf102e126231fcd7905ca35da0b1c63f02c620ec67a416382c6343241dccff1a022c6467548399c5a38ac1ec839b157119162e586448e5b1cb4399812c906f085c242870e84d7026c171826d163609aa360c19311120bba35ec6bd0d8204a223ec17d08fa11b241accd907ea2acc6848d0b03e633ac1f5430986120b1a417c2d70ca60b12167c215059d209e0c982f1104d2096355886090470b641ab82c48eab2acc3d78755094d205e1ec8ab90563249c55d42759562274c158427384e62bcc13a47bf924e1efa40acabb1266272c26248139a9a0a7c6a7480f95720ffc57984009017167c09f48098416272c11d853490032af43dfca6d0f0d15be55f858d0f2d15a62b785691a9a353c6a28b271a710d3e55e8a6f069d1e1e55f849116f61252388c5db152e0b122fdc17107bd164e5588c6508c205022c7cabd0f6a1ec43c387af043604b450485fa880f101c2c941f783ee164a0efc1f70b1d06c60d881de834f069c686463f82c6343a2c9c7110b25079e3888ec683cb079431f81e71bf91eee0f28df88d9307946fb43ab860e2ae407287bf0f760eaa174c6c915610b961728ab305d221ec55746c78d8e2ac22b1c5631579174e55c85a10ba516b62d68aba8bc7178c559439d81660e72369c2e30da5144650e846f0a210cce28d83328b9324e42e445cd86ce17322f2c36509061792193c635064d1ff648983af123a161a3b2cedd1dbe03ac3b241a5813a06921fac1fb07e91fee55d89b50d5a0d322acc559155d1fe62ed84928fef29cc24947f39506124a3f8c483090a)))) (q (q (ReplayFast.packedGroup 6 0x249c22d46758bbe19d243ccabd0a3a21e455e43b58d720ba41da8aae86b72af40bc835a82b3056438d48cb955e113c2f54751936a068c46543fb95721d441fd49c19a5a351c32a48cb955e0b7446544038662100a4dfcab1111e1ab431d8792928b175c3fc493b92762aea189c89b03f633d44988d2f062625140d8428f8686120c14749bd924e2aea4ddcabf152e249c24849819cce39a44c0896292ef0f344bb48d58126139a104c2091566116237fc21f0dfd00d655982e3006910c60cf84f7063b23743a541b1913607ec67a893107d60c743c58d25079a06c446a84308a27149428949b990260012302c6c50c0926de0bb84dd0959255655f8a6d0b9612423a7c74f095516e604a85b88c0b22244aa45b791121f9441245438c0a150a1dbc3030b010ec638b8562852f0ec41db829685f30bb417c4297853a0a5a0f4c67103d114c62db8530922f2afc5368916904b21ac41247f3957e1f943f942e186022414737428995920a2417082709277273c2a880bc854324ec096429d85420a7409549b19dda101202fc05f1db926b631581288ee31dc447949ab87ea24c422c49a9924e2aea4d3ca9b157526966ab81cc85370f2c14d49a390660f024cec72701f1266e55f8a970fed26665588637028e1b8c38d49919c4615fa476cc4f155e2ac463288ed0dfa263e2a7843d035110be0d4842f087a153a470c8e115650ac62eb82b1157d243e55982e30e8108ce0bf8231046626123b5c3410e0e1daa222c90f08890eb64438ab10d8a18ec1d688b91169263605780e49317041c4814985841e211a4c1c7fd0dd525fe32988228c9f193c3c9425d9576097248bc5cb0f0d000e0c28003053d20ae340882a838b2ac46328916827b04f40e2497d936a1aca4bdc2e90c2125e6343846492ef10f421849758c76033a306c3d50c1922d6558888d139e22d24b9c7bb1c1925c601d81b684bb0ba412e46b38d5a1aca4b7c3a514da1e5a12ec25d09c925ae394812a83d31f3c30e87f483a307440f448b9956222e43c948cd8b6a23340c549678f0223ca4b2c75d0259258e63e872d18f5122e5a6848a92bf05041f5495d9c46236a2a6c3c70a99256e34f86108a9b3834711857f0b021532495c591013609c2494cc7d02b231ea46bc7cf10a12326558863b111e09d22a6ce0911b6247472f854c8a971b2c3a585f50a951e2e6928d2d08122322152cab305c6099c3a042999cc239ca0d4cd25079a153c46a81a8852f0a6414b83b2853735346a782a505351dae4958cfe894f3b742538ede8b1f18bc3d340c38f16030c2c746759572113c33a447d802e004c23e438187022ac2136c015001a09b23a6c0ad0fce1d322fdc475043a17ea2b8c011001e1daa0f2c57103c905ae0b581e48ae715c42b941e182d615ca09ec13d03c1074609e81d08aff235c2bf492191ae393246dc8d71c95069e0d388da82c7058c46d41cd9ae2073246ccd0b11b1171e49085c6907b20f455f46038d8a180a3dfc7bf157d0cbe010801d065d0f8e1f18ab88abf121c2af4669925219a241cc665107108b61168abc8e2b10740c981c0800b31f463d80050c9106a638a81a892b302640654957910e25563e7886087a3355c21841b187a206c24a3c31d08110d7611d835c88d70c142354835906a2362471ce2111c5230655982dd1181251621e8d56928307f41c94917863a245c680413798fa31ec09b8648927719344ca80ce92732aec4d789c109ed245e66c893915650016002872c809b013407748e583ce3b52422ce15122e385a328c651078d162670a8e17108a1622318c6310e351e6e1ab817e8cf3238c3cd867882b731f40ad8c7a919323241488d56916f2acc02088b68adf15bc55f411d823a23920a9c1530c4924e618e86ed0a6e33fa2a6ce731c8e07d472d81f70e26153249bcd6f039924d64ca864c8b0f3b744248ede887310e42c3438f871e0faa498cd0911b112d625d84b487230ec41c844bf8ca622b225cc4bf097212ba495c3a71a01247e05582868cd319a43e9491d9c3e238a470c0410e7504de09b872c8a93355c2a4422987d60c72112c2250452049a3fec8e115751f4e3e986ae8a9338246b581b11be50f9e7068575060637ac7298df307ce38247338e690a92261c70a8e0d0aea0c0c6f58e531be60f9c704865b0ffa152248cc31d1a5d245618e840c9227399c734865b0b0d0e0634083808aab154c43d8554921b37d47044587930e161a484c40d0a9d241672d89019c3e238c72341bd95660b5c0de48fd853e00140c247c199fe340410481350f81232669788c880732acc16b803891f700141f448c99a721e046a088c891f3396c38948f594da2982479cd6b03610d7609581fd06b923be18e8d2f1a8123b66278aaf1562319437e842e8c532afc3a982428abb169c3ad86290ab923a6443868891a73b744698ede862f18dc0a34031806e00c20f6c1ed15790446088810d062d1f463e887d3025111b60b8846c8c1738543058e16898f1d7c26344af895e2af234dcceb0d351ace4e784e48d370fcc34d46398c72051a2e3c8af0b8d07e60fc86b291cf085437a44339cce10cc734469b863a1aa437646998d321a6a3a1c0b50d35199e7338e690cb61d0c07242d58cce0b52472c11310851f063dc87c1025920de0b688368b9322bc2e44381817202dc1c0846716ba) (q (ReplayFast.packedGroup 6 0x1d7427842318d362422013cabf0bae12042ff802682f70c144df41119562223c0bd40279cf62afc2eb802709021f6475d8deb1ac627cc00585090a4a2acc22c81110a7a33ac66b816719ea24c4699856903c22aec22f82291a5e10b449b86c90a7637fc29f82e9046223cc78c8eed157a0aac30842319a5e2afc24085d704421e2c3c0823105962ac40c9863b04f6206c32742ab9ca638342ba8deb1c7a2ae47668df307ce3b7476f865d09de199c2a642319a5e2afc3c5878104c214c2013cabf1576044429e82e90ffa14ec29f8ab90bae009c11882ab136a2abc16181931562273c31d87950bfa043c4fe875d04f61e943dc87f2804f009c55f84810bae2332155cabf0bae08c455d82ff07b20ba427289cf1561044655f85d709020bca083cab101b2273c55d40d9820e2afc24082bd0582041c3cb83a5157e0c4c0228abd056e1b1c155866b05fe0bf45578ab915760e6c4da80d9069a0444345898310aa23c41fd8382820f041c3358aae8f1f29b4468410786260b0436387e5020e2aec54b833f0dd62aca083cab1111a2aec54b87fd12160ce4279810700fe1b941514743902e0f5441e42db8d0e0b6a2dbc4730b6d1b8643d891c8bbf02bc3a1432581aa0d5c10783250c110c4e2ef831309022afa189c66b155e0b043638abb152e2ac4446878f00fe260c19c84f3098a1b94370893d05461fac189478f95762a5c55987750b6d1dbe55d844f15721714493834c8e8702cc3a145458a8a0d84448475586c22242226c44d101510062008aba8d6316d43b7460d85fe2afa2efc5df05820af430686b1157e19ac17f8abb155e1e3c42e82f30a7e0eb2358c2c10d6214242928ab30cd62abc3638abb152e0cfa358c7fd0d6217f431d8ab08d630b04179460d858214ec17942fd957e16d417e45ff8c1a2afa2f1cab1111222e22efc2c10a7a0bca231c15701d90fee3aa8ab2837b008c00f8ab302e617640de43378a8a1c5a016c179005905be5598179116d00fe559852b007e2aca025cab904760fea022c46f15622aec50383370ffa1b1c54b89cf11c216b427988170b8a0114107804b08c500fe2f185df047600fc2ff4045939e1b1c19b87fd140e2a5c2d6893d057a0aac099870d008a238455c86b10e1a11cc3db404582de01141894a0785820af43cb858d157d22d631d88b48d63219c358884a91f7162c11a46978f4219b447d82088b47146c34b4443889e01042d143f79572165422183f6866f0b043ec432386460cda0ddc055037528060b8870e93ff2ac444686c50c9d229e2928361114d1cee09585d900761cea4fec0cf0382031409646758cea13524fdc357061127e60c484d093ef24fc49e84728af70d842bd490b8ffa16b2085c10b037107ae559852503d606da12ac51b04a90486481812112150cd62438334910b154455d4821910a2ae211ac5b50469173e2e78ab285ff16d417f469586ce1a52068c82901a220824facab10d8a273c06740d3956218ec06949f382c607ec2c9405781ae00dc02b49d3956218ec4e9888f0d1a073a3dbc7e50f6d0b7e0be857c827f0b7c09f476d825222f43b649ef867a108c20b49ed8326221c16349b78a4e14fc28747ed8e9a04a2365c9b71561152e36686cb0b96152c49e87ec89230f5424849b78d8a2aea496cabf125a25524accab10d8a2aea463cabb0d8a2ac203cc7fd0a4a010403c4873868e21ca349c46f0d251bb64e982b8869f0d3c55e448b85b2194c16640ab815625621d1cabf09160e8a2b7cabf08ee175c2b7467d8a7a12042874645890a141a056c38508d9029e05680a7028a05e43228abc8bc30d9c2f0466184b62afa27ec2e309f911a6330867d08d115861a285608d37226c34d463f8c7e1bb45594419803e006440b8927118e10624bbcabd109e2cb446b4607817202dc4b18ab0862704a431a8606834f069c67f816302ce336466b8b171a0106c64bb81b083c7078c18947fb83c61fea218c431157523364668abe8987130c55e48d7936e2af2359c6b3157514be44488d688fb003c23e42fd957e0bf429749c9927e27224d5c9ab1069026604c83fa93d7007400c820893d3008c00f82088b9f01042e749e795720cac211880e8c4b010c07741bb896218940dd49e5957a05e429581c890d7146c286475590d61d524efc51b11451c7e2488315890e0c52135c26b1571089e38f822690cb29a4432469b8d3608a24eec67f032d276e5c684988d171ff42b6446395720cc419040cd95621c7c066846286b72af42d08abd06520d6a0fccee11e2e07e2267c4d3162a133a312c02d0d15174e55c83310ba509ae19283f8835b051413541538c4a054c0a68358835706b40d580ee871714941c548e195761b141a1c9cf01790c7e1a1831e8fe72acc29288e08eab2acc3ba875482332af43ac8a6f02311c0655f8a9712661fcc5c6870093b3172c55f49d794de12824ddca6d1375271655d8a971389275654b8aba89871d6453784c2939b2aec3fe86b2893f0e942c8849e86d3085416b83688a3f285c28f456d8a4e1422247c93108b220d2246c48d091e15b43cd422999d62acc66b8459045127263f486ae849b2af4095832d04991fee18988f284c7271c13143019ce20c023abcabb0aa216b2200c9270ff50fc62e28ab904760fec20083f10ead25c64b8812a869f1d641a749c59576) (ReplayFast.packedGroup 6 0x3b7a46cc991113615fa46ac2690c023362468cabd024e0e140b881c8916b257c48a47eb99d61faa3ebc95d0fae226e4598e08912f19fc3d6487f9c7a254c71f402d95660b5c0164879824e115443c40b181620f5c46a486d926e2262435c46f0a760d84435486392321aa435e483b8e6e1e64306414b828a1d6455e858b02950fd655e846f095d09a61fa893111b220ec298426184c209a407748518a9e082448a4841928e21f43c58835852212c2405cab118ca1bf41f9457d92621b3c0a04501922a1b3c20644cf8a76133a030c7f300c21d0222dcab914f21402112c3d50b6a08942be41438286116a222c4450c3912c669c8914895b12c459684ac8ee335044d242cf92321dc2027cab10d8a0b3a026c04f009905060a0893111b220ec4af47eb919a33d446c860119b2257a2b3c6bd1232336422c40a78ace029a0e2c63f0ec615a442a81c4839723340e547d79c4a236a3e7ce25124115fe712857e8f77388c490454d8f7615323d4c7bb1c1d1b26364854c8f2f1b2470741cd9ab207323c5cd5911e5069e0d38d308edb069c699400b834e002a0b1c1631a611d8e0b18d328c7f058c00544098c7e1022206c63f08191af631f8d2e87eb226c1fa41fb913607ea0a0c14107e9026604c8ab88a97152c55f467d952e202a32ac7d70f15178e35e8abe805f00bc557431d863a178a2d1c46f0b45078e2a8876c815b004c05641b183c606c22d2ca970b4917fe3ba887f10c621822fcc6ad0bf10f6649983d88b27269c2ff44698d7e11a22bac575157515ae4dd8abe842f085c50044f587aa23ea278c897157d0d8e054892c80af0d8c02b44199266106223fc47f155d123e4368abe87d710740c981c085ab24bc16a42cf916a2ac215ec0d9139e2aea132cdeb00f109262438614847f37ac03c40a78ad2029a114c5eb00661fac4a041c5926e05aa080c4550fc1029e080816a80f301e466c816702c609242b9848f00f209240f08573057a08fc053883502823192053cab3121e099402082dd057a358c66c816702c634cc2b588550452029c62881c507d633ac1678106847f2afc5598525008208fc1528796891f349469889c1106a050463240a7956218ec6b188870f9e1aac0538abb0f16273c45c84f500fe03644ce42bd9ac61d8c55d8ab305ba05bc55e89a719b2059c0b18ab118ca22244e786c5028220d469988550f0227fc40f85d7121e2afc1e482650b9621043bf88df1331092603c8cd902ce058c428883502823192114c14118c901e64f9800b00f2349415e81e10ae6358c2478d25057a07846b1857305b208a455d8249157e1ea42c98ab0891f34e433e865480f334c42b481e10ae601e44e040a79ac62a5c55d40799ac601e42788c6480f32aec55f8a970fca0b64632814103f626ac247860119ae221c3ba85a5008214944ac8c511562072c4e787a101b21dbc3c086d51572238449d88df00f21d7c05385d9037d13c62eb814103f626ac30084f119ad23360a081fa8cfb234463281411356233466b89a70a4a2aec54b867d157d234630081fb02823192466c8670eea25644ab48c79572113c19586268b272aec43386050ee9092655d82d90bae0b3c55889cf01b108a63ba82291576180c55842299562164c55f85d709022aec31d888718ca27fc0a0881b0452092445b45938ad618042c981fa8ad734cc2b548b78a4a143a129c253050d15ae697842c857b3494428856b057a0b6445b8abf0bae2aec5588c65139e050406c81fb059e180215ec21505b231940a081fb1356180466b86d101ae035415e48b78f9e219c45b8a97157522de46383e68d6726d40a185510d65215669c843d056d21460058d330ad119566998d450ca91e5e24087968ad734e4005856b0ad210f46928d308e6f249c55d43cd879a263a137cc7d0e6e31ea034c06904dd06b60d68ab290832abc020876f01dd0836493820c907b008400c82d90516025410a84409017121c24087be8fd72acc195852512d519e633c891c81570a3421380aa8f7317042da84a0857b0a3c15e47998f321ede40b8abe8f532a5c54c88e68f4f175c283457d8b22175c240857c8aa7247447188b30aa51e3e2a789eb0f9623f22e9cab9089e174a3c5c77d10a106be447875f035d1e0655886bf0d0e193a088cab11396044216ac7e905a90c8655c80930641105e05284168e132abc04d844f05b21c22345c4810bae1a2a0c4c18909ba13321ddc22b0776049a345c2210d151b1e3f886a686bf026c1af46bd95060a5424c46b190822dcc3d4469b83a2176c09e44bd8a4e146c2928abd156621d425e468b87aa1ac2341c653078517e644785f887b30f64493841b084e2ae217dcabb05f61aca2fcc63b139e17e2300cceb08b2117a080c9c1126d038e08080e28bff0ac422d457794da05bc55e4575939e1c32234c93f08d1026611d80990255159634d840c891324f4151418b802e004455f8489031515362ba8577116638320c1c18315610fee5588abb0d8a273c2f185ad13160fea298c89b07d513c6292867c848b1494286423f847e09140da445f99ea24c21fdcab10d7a25e409443ed8a7e141a1c3c09b04e224ac341402f805e00f41c343e7910e18021cdc36707d90e0e2e088170aca20f2189c53f0a7a1dd43d342ff85d60bd456442fd889e1e3a15ec837024d0ade6a28d5a8557))) (q (ReplayFast.packedGroup 6 0x2af414d8aaf03be05ea14dcab313ca2acc28d85a1007209b422a41df8b4a2aea0bdcabd157216840bd85e719ad05ee0bd80819cf638fc0fd8d2502c6220c4e08d63126e34b422c8ceb0a6221043ee8ab9155e2aec3b380a70d2e0c0c04085db0bae3bb455e8ebd05a23b3422440819cf617542e885db0bae2af428d8ab9066206643fe8deb05fe37fc55d85db033237ac6f98e0911ba1ff477689331c7e1f7473d85d50ba2175c55c8abd0b423af46928d390bc6245424384b30a1a3b34040829b1c8e0b440ef42ff842a37fc6f98e091dda38fc3ee8ab9157a168475e846f05a20fd426b84d90e9e143476684b90976077c723891d07960bfc09c429b923a19e414d854e83931c4c180865b0aaa155a0bdcaaf15762af428d8ab908de17940e4817111760d9c10783d30ca6024c0bd84e691772af4237851b0a1107e66f98e53113616f4183868b1cb61f1c0fa81f883bf077c55c476b9a72350443e876b1081220e0fd88d48b5307d40fb81e711ca150c77285a90d351fce71f8ab90d2e1fca397c72f025514e655f893d0a71220655f893315061fe23efcabf15061f7a0fcc8a50e263b947608ed103f1209e09383d311751fce3ee830308911f7e49184928cfb3b4409e8ee70b5107e62cd81f88893394c183867c81c3112407047db860a209a3a3c2f70d351cbe19e88808cfb160433e46d785d217aa34cc88f0c9d14a64e786ad0d31115e4418528877f1b5c3a3872e852714f424085d705e504e63e183af0526247a070c0e108ae0efc09c47c594a629344f189e10d3e13123b2c18102591b3e367826882ab161c0aa87648f771a7c4d6475b9226190239dc7c50f751af63e288d8854b2ae4198844f054919f63e386bc83bf0c1c2c1829903be19f233ac5430ce91b3e367845e8dc3396c4d389008397050436781ca8abb160432087c70ab918fe2d5863e8d7b190433e46979bd61b2233ec5a703ea150c4528675827a3b942d446558f8e07d42d388a50c7f150c77281d10b53101417b41e783ce16a2302c1e71dad166e3ad85a88b0b398473a45699cbe16122adce5f1ce9152e31f85688017002c2b445439e2e156a164cf1705910bde78b82f68a3f3c642ad45199e320bda25fca97157d07a62e088c2801f003c25f40af815e07a20a1c14315750fde1fb8abc895b050434b41ed83da2af223ac88d0ca902b600780ac88a717442294219895a2af2058c21901611026274840888d31f7c234421788ea085a1b1c0a306c513a613486bc89c7022409341cb839624c224bc3030b0510a63708e46872714ac1c943f79162283c24b43e7890e141a0f4c0b903d10e0e27484e30c910a960fe83b3012e0fda0e3c51f0a19065655881c7054a222455d886709022afc3ed8a97032a27dc2f642a5854a2aea089c11305710a96559838305ba071c2408abf0fb6121c54b82430bda205c29282a50ce90e0e55d81c709022afc3ed8a9715622abc4ac85ed127e21a449e82a285830cc41cd42ad8a862ae20e3c1c70a7a0bca0e3c6050bae2aec2ed83e70bae2afc302853d1576176c559852515620b0455985250bae2afc30287db15760ab42ed81c713360e0c21482a50ce910a65588ab30a7a2564292854a85832ae4158890b0cf9071e5588889156614944ac82ad0a7a2aec160859b08521fcc0e344299562175c55f87db156614944ac853d1576176c5578869139e10a428c459b80ee152c0308041089e1cec465809701f21c9c03f454b9576273c2eb8abf0fb6176c55788690852146649f893d05450f9e4338abf0fb6152c1f344538a32166c229813e8c0b2aec30286c5156118164ce8a970a7a281c4338ab10c0a1de43bd825b1412146c55e4a098852273a503cab3140e279455c44f582fa13d2503cabb157a14f450387fd0a361432503c99d152e249c2d68ab0933b15bc55e48db8eca053425344e98c9213a4494405f80be236c0c0899c933717042da899a94070c144ff4a0198a20fca3e5cedd1dbe197427780048cfb19f428642098cda1f2c10445bd9ca616f24f9c91d029116f62de87bb1cbd226e72985850b02397c1838e3d10f11eee3dd889b0f9d140e22586910a0512464908490937737d470486788ceb2ae455980410ce920fe6a7883f1a9926ae0118021075d269e05780b30b11239e05c80bb0b11006600c801b075d1f766f58878827704ec50288e684131f74104499d9dba3b7c02f86ef141a1a42415c833105515760fa8f190ab926664f48004916b2acc66b866d1169251e4a38290931f154c723457d99ea15f22cac59509510f0630e83c093172af453c88af01410f061e0812c92d724743e743e98cda0fa243ccdf310f11a5e48c86970d79255e48c89468ee334b43b848798f521f5a207c481081d178655e83310bc221e2296cabf0b6a120429649418b8a13da01ac035024d100e2d08402925f2af41ac83f490c733ac3f583f310c524b639b8a608caf34e43ea865685230a4443e492b9a4a21021c9c331072510de21b8e531cb524863cc8aba921314f434948fb8e4e055c55748f390aa34944e047979be61e5a04ec09d0de2070a474c77511d108d66fa840a8407080c11a41ed8a3a07b22c5c58b05bd0f4e1eb83d291e3121c29e82f28bd317a455f48e7940604b229bc9191a0233fc5588c650a6e218a471cab30a4a07ba46dcedd141a) (q (ReplayFast.packedGroup 6 0x12d600c89a711a507660fa81f711ca18fc2ed81d8881b335c559887912ba10343fd42ff83f609a43b184e9085a24dc43c895d05fe1fea259c4e91a8107e655f87d503f21a621b6c5bf06da0dac0c786c6887f10fc55844ab868a151c26544a98d0a20cc3c844a3888e07d2140caaf0cca0a02244c2d11d75111e1838298883f33642748d250369103633685888647349466b8d39081a2acc3c781a8845b08b42b78abc845b2abc5588323045a2af40efcabb136a249c4e681df0b450c8e5588aaf045a2ae455d8abd08de14f428d85a10a1a111c3fe809387ae024c20f82fa81332ae42d0812707a60c8c04c4447957a146c2f288d10a7a11bc1b3850c87d32af423786b48173313c1a087a11a4a335c1348d2d156621041f480b904110fa66928c4f19ae09a46968ab3155e0d041f4884087031aac1c0443f8e4218c21c0c88907010a362df821505e20644146891e886b2af428d892e8683349466b82691a5a2acc20481d3068110ce2ed857a868321f43838d25108221f41a082088857396c00c890088171d6c0fa43a380a604aa116cabd10d600920f6c53b10a506ee3ba82ee80fb2af423b8ab303da08b403e851d02f2163411082d703750dde6f5840a835f1f9c0d7435b989e202c5574227957a16842f3406b860e01ac55c41439a4a196c219885100d720fc4098666804b089c55f85d7155e23241ad8c4f03f634940b188830286358c05389c1126e1a5c1138abf044200946ff8d2d19d62abc729856f1d762aec73d89b506ee2acc66b84590a6221044b986bd15623194035863b0dfa223c35689cf079a177c76689bb1dda1bbc41d84810e7615744e6864b01c90dde1138abf0286222c013435b844e2afc11084f115790c0628d851085ff26ac47387c082872abc01282ff0efa1dfc42e814285ff00945578593044e2afc2408abb05e614fc1d642bb9bfe24dc44c87dd12ba21f441f83c6839b269441a81cc853726ec72342278536176c0128aaf1576249c1138ab1130625f2113c227004a2abc559874d156200b655d8927005a25f2154c3770dcd0a6e0128aaf1576249c4da819f0d5a2ac2113c02515762ac455789b503be2af423789270a36273428441e79d821814041854303a21bcc17b40fd804a2abc3458ab103be03f40f38abb124e26d44e686eb15661d9c5368ab105aa26fc2e5881103f3207c11b41e783be2af428d846f1576249c4da89cd0a1103f655780251562077c6758c4f18ca1bf41f9863b060e07ec69281631106358c05389c1126e1a5c6ff8d2d1a72232444782d51a8202ac729878b12e61af42c081e714da2aec49389b50d5a27343758ab30e9a1d9c04088b90b9622bc2f886e70a52149c28d80fc83cf2abc4648ab103be358c6758abd0b42179c5598cd708b223b47668df5137616f455e82d11d7a1a2c7768e7b0ca9077e2ed8abb139e1002016c2d50aa100960128ab9157e175c110859107aa0e8a012caaf005a2aec3f28887152e1ae40128ab90d162ac403f87810c760024392872303ce237c46e88b90b960a8c2fa875f10de10d40ef41e7939e2a5c35c84f30b5a1b9424441df90ca0abc1f0418593921a1c36e871c80132a0400440ab922a1aa4206405585a6065a016cab9005a1a2c55f402d95721a2c02a8e3f189e07ec69281631106358c05389c1126e1a5c18183071a5a2abc55886fd18ca33ac1f981b50fba160c55d89cf0d5a009446485f9111e394c1ce86410dde00b42ed8eed1cf6077c75d8ecd0ca900b67668dff189e34944418d2d1ac601545578ab10dfa319467583f3036a009455d89bf060a1a1c35689cf111e0e740f38deb1be6382473d85f90dde18ec38d8727119214940fd8163138224dc4b98e3f014e1a5c1818ab9030a34e41b485bf103e20440558743075e27bc48e812b1c8e00b40fc41859a4a2abc0128abb00aa2ac435689cf137e1a1c0f38cd90dfa3194627840d0bf2223c1ce86ef1c7e07ec0b188831382358c49b8d2d19d60fcc0da87dd15720c1c4648e530c821a2c05386970606160c6ff8deb1be638240c28e471cb61c4c77685a883bf168413681de83f33aec0fc41e78ece1d341f74055957638fc62781fb1a4a058c4418d63014e270449b86970606009455c8dff1a5a33ac5578ab319ae1164298884112e63bb473d8ab118ca1bf41e68deb137637d47238ab1139e1ab446485f9111e394c44d85bd073a3b341838e5b0dde1a2c02a41df8b420cc428d846f0fc2143c10e8171096a02b20c2c9bb123a153c4d388e7030907660f38674836b1dac0da89470d5210220bdcdeb03b103362dd8ab081073b342d540818ece1fb2035caaf156218ec35689cf0199015638985a8804b00942b78abc804b05ec55e804503be05ec15d82a9157a2ae419885a10ba2175428d805519ae05e413689e508560d6c2548455010a00940df806b01062b2422385e080ab05ec0ef8ab9010201520efc1df157a01140bd41df82f62ae402a8ab90d16116471f81fb1a4a058c4418d63014e270449b869706062ae46968ceb03be2abc46441df9ca60c1c2c08eed15720c1c73d8abd0b423af471f82d10bce335c29888410fba19047668654836b0a443b54055957a1684559851d02f20d6c16b826d005a06d40128455112a194c255843f00aa128a066cab1155e0334113417b82f615bc55e417b9572) (ReplayFast.packedGroup 6 0x1c01c8a97157500e65578abf000e2ac4355833f01022ae4041802500723aec71f8c4f03f633641348763156614dc216854b18ca1bf40e981f31a4a10240e681e50d2e0c0c11683811bfe223476688e31576273c73d8eed073a37ac0de88d311fa22641e884490156257469c828d10f5020e5578ab108ea14bc3bf8abb04b60262040caaf15621bf46278c65157e001c3558ab913aa0cfc66c8abb10d62af40408d25081207ec13487630a962acc29b842d03a60d8429d82451cf63aec0838eed068a38fc76689ff139e10fc1828deb114e234c2b988fd134a1b24181844910f20f440558d390b7e02c420987f107421a52040c52f0efe0a8a003caaf15621bf46328ab9060e38fc7298ecd189e07ec6b1800719d6220c4318763085a152c49b81e501022af475e82d1010637fc34b83030b022aec73d87c71bd6169c44c8eed0a861a6c17b84051dca22940fa86410bf2089c2064083810221ac55e4081989e07ec00388830ec631945578ab10dfa218c216854b1ac624dc0f28ceb06b62ae41838e3f1ca63b3455f8eed1cf602042ed8083157e29bc55d808115222a345c585db155e2ac43568e7b1dda313c0fd800711061d8c63286fd10c610b42a58d63126e07946758ab9060e38fc7298ecd111e1f5441c8093157e1f5453780810bb62abc5588abb0d5a39ec7768c4f03f6001c441876318ca1bf4431842d0a96358c49b81e519d62ae41838e3f1ca63b3429d886b0eaa3aec5598cd708b221d43ac8deb0ff6268c3648df3060616042bd40939bfe1a5c31d89cf0d3201fc1818deb0e461c9402f8581113203fc5598cd90dd60bfc4e684e9061e1b9432a85a91d76052404981f9100e27c43fa408381fa02e429d854d0fba1d5418184e91566335c2c081d908b206a409281488103358c62781fb000e220c3b18c65155e2ac437e8863085a24dc08c8dff157e37ac44c8ab9060e394c71f854b03ca1a5c1818581004a29bc55d89cf0d5a39ec2f28eed19d63b3444787d50bf2020434c8781087e2acc66c86ef05fe13a422480831d760524198809303f2207c2e58743025e09f41dd84510641046673d8eed189e07ec00388830ec631945578ab10dfa218c216854b1ac624dc0f28ceb06b62ae471f8ecd10d63aec08c80b90a9a1f7418184491dba3b7c507865d155e2ac455d888f0a5104966fa8376823338fc62781fb000e220c3b18c65155e2ac437e8863085a152c6b1893703ca37ac36483031576273c35685f9087e020434c86ef06f503fe55f87d5151a1d9c0f38819055e286413d40819562223c3c08abf0faa14e404040b99a4a2abc55886fd18ca313c0da80b881272abc55886fd18ca313c69c89671be626ec704842f123a27a432840078126176c00385931579001e55f80930bb6313c0fd8aaf15621bf463281cb0ec6152c6b18ab9060e38fc7298ecd111e001c6ff8eed0b263aec55d88f117162a3454886ad0bf201fc391805f1cf637ac0f080ff1562223c03f805f15720c1c71f8e53157e29bc3ea81f9094223cc53e89370c162264364899109e103fe69289c1126e226436483030b02195432087dd12ba26ac473860b10f6000c53e8a63051a21f432b8236800f2ac44478abf0126176c62781fb155e1bf463281cb0ec6152c6b18e3f1572394c766854715762e2c5468a9108663bb42a28ebb06c239ec5598cd711e2227c0e984ad085a24dc0f28007068215343ee83030ad213a432a8edd1dbe19745078528800f2acc55886ad111e2afc53787d510ea1d6426181190942268c13c812501fe188c3ce83c10c3a001c5028acb0d3a270c38d41bd9cf637ac2aa409385b62acc2ae8c4f03f62abc55886fd18ca072c3b182db1566336429b842d0a96358c49b81e51cf6074c0f98abb0d5a3bb471f89cf0d3217e421f86ef1bd61b24181837b03de358c62781fb155e2ac437e8c6503961d8c16d8ab319b214dc2168937157e37ac55d86ad0d32273c21f85f90dde38fc2a581e50d920c0c1bd8dff113239ec77681bd01263aea0decd63126e38fc55c8ecd089206f44ae89ab0032155a1bdcab31cf6336429b8c4f18ca2abc55886fd03a614947768d631c7e2ae4766886b06c20cd475d844910f2107c4b3881f07910b6e5588abb157e0b6c55f8aaf15621ab43a6888f0f021d9c4e783ee85b7024c55e41ef807224ac75d8554837b07943f940999562222455d86ab0eae273c0cf82db139100fe242818d043a22b201ccab30a5600e40f782d70bba06f42fd8ab9007e0cc42d083d3101e09b41bd83850131024e5578ab90b422aec2fd853d0a3611bc28687fd0126083a1bbc3770cf1164e29e846f05e5163655786eb157626d44e6457b956238fc55c8aaf0f521f5c27486550dde273c21f455d844e2ae22abcd6312ce06f4146812a8aab2ae41838e531c7e1b2418185811bfe3b346f988790fe638242748edd1dbe197404184ef078e27ca0ecc1f503ee07620f3cabf14de172c11b41d983ce12240ec4537989e09a4557889d0a6d13c64ae85810caa13a672983070c81139e49581f306810c463af831089732afc25c849889b32afc4998a830bb6276c44044d7818204b2041c1f503b207dc1688ebb0105132e29d850c85472afc3f286b9152e21a429c84750546096c33287d281073b0430280830a863b3433e44bb88de3aea25ccb8d0925))))) (q (q (q (ReplayFast.packedGroup 6 0x394c1db88cd02821d8c47989371a7208244d58019134e239c09b88d302a9015e1498241157e1f542358ab3030e176c29c8ab100ae38fc493866912aa027c228405795620a4c55f87d5048211ac55981870ba217542ed886b1d76015c1b083451bd608fc0ca8d6318ca233466b81410ec623cc49b86c90bca29bc227843d1a7239ec0758487090a1fc427d84910c5a0d5c1c8834901c2314401c40e1860e3b346b1848b031a0384255833b07060e02075c057032a179407585c10d4e0632075c53d06c2143428b8ab1139e0a4c1208abf0faa11ac55981870bb614e42e885d510d63aec02b8deb047e06546b18c65119a335c0a0876311e624dc36485e5060e29bc227843d1a7239ec76687f90fee0f243a1893f13c6172c34f85510c6e13cc38d86e918a2026c32989e703d212cc0e9887d01d60cec0938edd1dbe19740b483df141e1cb4133847f007a012a0c6c18d06ae122c0eb41e998f624a41c188fb0b320a742128256830f015c1b0886b068a0a4c55f8a6f089e14f430a86450492142c19b87f107a608dc1a783330b820684382834903d221240c3835c8693109c20b424195622af429e825506ca164c2ea851b06620e6c237845305262afc55e8331089e18f42fd84af11a2077c1ab815304810be601f83570691082669c88cd028208243b188f310d90bb663e8c7b0f4223ec39742098f8e257418884e90cde07d443e82c909663b7476f865d141e258a0e2c6770c920be419e85ae82c321f419d40eb832a358c63288cd0ec623cc49b81c50d920c1c1498abf0faa10f469c8ecd0026005406a821f02c2122c044883301c20824075415587020cea075c2cf067503861768edd1dbe03ac0aa858709d6038205ccabf126602e220fcc6519ae257c45a84708677394c1db8879083d0be6324833b1251038617680e105f114062e088ce89e308d40fc44e78aea04a430c863889871ff426244b18476209a256c3d3011105861ab8653024e122c3ed816088e331945588915133206f207fcabf150603fa235cabf0faa2a0c49984d911e203fa228c69f1275112601287c71202128c164443388ee1f62139c16d04e50e863378310859322942cd82c886230c1c729896b09d207d40fb890106210c3e6ff89730741050e43c828d0f8e169c16d81d105ee0c3c0a188a4885b0d9c1b28652853f240414f854e883f1f1c2d384e905b607d420f869a8623396c38983c10bb60c42164c30f05921d1a214c1f508510b860fa82e0885323e41e042e185c20f02188c8e50b560b6c188813c839338f414d8e5b0b0a07d420381c9078323942d582db03a20c4617b830f0622122432c42a39bfe226433787dd05461f1c2d382db03a20bdc18788a5078207d220fc40505ed072671e829b1cb60722206c19308d510260fa8405914a0c3a005c1a700150f6e19f876c87a30c843b643c18c82156c7338e690cb6396c4c3842887770f1c170429192ae0a44258878a853f26ac00c829e83e7394c18383a107720a020e4ce3d0391050e0fa86410ab6050c0f94125824a2ae21d0cdff04fa37ac337439d9bfe243408643859a72185a1c0c4b310f90dee11a898e84f309e442682a283930dec05b81c8853737fc14d437b9c7a2ae4389898d039337fc0e4437786c209120f9c235131e396a086cdeb03f103766f581f2804b0c1c13c4007800e1a2c0124099823a0ef428a810d1085009606e8ab1000e2abc55c8737004a2af42388abb136a175c4e687d8804b03745578ab11572001c39b84810bae2aec4da89cd004a14ec283402581ba2ae41bb8aaf1562001c39b8abb136a27342eb8481004a211c04c4377955e2ac40038737157626d44e685d7090214f428343718c3a04b43ae882c836307d40fb85a705fe06c434d40dd800e037424083610a761e9a0a4c7ab02910d6e1e68234836322941878518835334940d4834081bb06c406e80070b220f5429641b18bae001a06ecaaf15622aec0038ab90bae06c4240856f04422af441d896f039a163446f80dc863f0f6c18f41b1800e1204012853d05e5057e0d883cd1bea057a007c017001d0cfe0fd86cf11050c863f588cd0af90c4677389b085933b94164430f9dca26c2181cdf50f510bfe776851e85b73bb42a142af932215a2151c57f0ad10a361818568850326442c0427d8afe160213cc57f0b0508b648c842c83f3154c3e741f38aa639220dac625155d06a60d481b483df06a427341e18f8a2aea0ecc5291561024e2eb8092839b25f455d41cb8d322ac20dec5010ac906a60588566830b24dc053869682371adc31040dd955e2ae44da8ab30ce621d43ac811b0fa21fd441880dd0c460dc4140861882930c4409440938902024a08dcab914f2249408d4125915e116a08cc5250dcd045e3ea88310cc503fe55f87d513ad03f655f8a730faa1f7a003caaf000e232205ccabf15061f5425c40b18396220a055c4830c2902665368ab3155e19cc3ea88750eb2045c4d1865f0cfe20c406e8623097a1b9a049c3610a25020e1b085250dd60cd438140079576020c55e8ab1000e2abc55f8927136a2734356846f0a36273c37c850881072aec0038ab101062acc5578abf0e9a00b2041caaf157e249c4da89cd0d5a1bac2ed819e807318ec01c4081803e006c0c3890880732aec4e786ad111e1d343b3825b07de06140cf4007957e) (ReplayFast.packedGroup 6 0x34e421e87d51d7a2af4447863b1d9a0b4402a8cd702ce18043b68855126e08fc34b81211576273c4938c65032a21f40738abd1ac6015c675805519ae059c300876d10aa24dc21e8d39009e2ae453984590faa3af428d8ecd05a211bc11f8697024214241b3836502fa0b6416240e781ce08e40ae820684672aec06b82e901aa11bc4e7863b0a36223c334804f0faa0abc1ab88a302660bcc3fe893b0bfa13fc521810f0c1e27f2103cabd05a23af473d8deb0361057605d868d150612a445e88dd042603043764121957639ec2eb88811bd614c416781b081cf08fc6b1805719d6015466b81670c021db442a89370d2e2af4558863b08de0b447668abb1d7a2ae4334843d1a72116473d87730c320bcc2a8853f0322098c43e8deb0361015655d8ab1139e015c31d8abd111e2ae4334804f0faa249c539812105d2193c11985db0e06251437c8009071a29f440c89af1366039c02a412180820b7455e8ab100ae11bc1688ecd1576273c75e804f0faa10f469c8ab9124e29cc6b1823f1cf633ac0ae8c6507a2215449b869704ca176c2ea85d10e0622044a28009080229f46288deb024206c411c887d04ae00144bb86d30b2e081c49442658dd60d9c1b2882e846711bc179843b130617f4483821b84f6043c106c75d13f906c66ff88991c7a2ae43ee866f0411048655d89cf0c7619a43b986190aa2042427b8939024217144d9821b0c860a04078419b924e29cc3ea808282bb175c057c48d0465013e0278abf0902175c1ea85b502b9013e55f80af045e2ae41768abb00ae175c0d88ab30a4a2ac4240819b0dd6083417987fd121614fc02741b183620d8455f84810a761e9a0d8cabf0902175c179853f05da015c3ba8abb075902be05782ed1576271c4438ab10d8a18ec3468464815f2afc2eb82ed06ba0db469c826500ae394c2b780af06c20c6a057cab310ce2ae453c8759015e10f46758cd702ce18043b682b708b237fc47485890af206c455f84810bae2acc3ba86b1136e12920d8c1b1134a23bc1c741b18b123aec7668ab91c7a39ec37780e5076e06c4320895d1bd622621b6c56f15790d762928abf0bae2ae41768abb00ae2ac424080930dce143c3fe853f11c2013e42e804e86871ecc2c7431f863e07a219bc0cd018e0c7e4cf893486332ac43778681019e119c4e8805e85f3394c71e8ab90c82156c215891285e3083c02442ed957e175c01382c904422afa164c2d905890abe1b2831e8467175c119429d8cb6199c07283ab003618cc0cb83130ec21a4a104c209134e074a14cce3d10f219bc149ce3d157219042ad86e101c90a3e4af8290850321c43d8873508ad099e320826684af220c67583f304ad09f67298899060e19bc13e8ebb157a0cec25a831084cf07d40b2cabd1d7a0b440b2425789661aa447742539056140430941e99562273c4ba40bb956204440d7869e816f02ec05b80b3111e0dc2012c23506f600940f4424b8a761082120c36d063108e64478688841309e472981d302ca006420541e9894605920efc53f04f5075e6ff866e83a7394c4b582af02ca07d4274855b1c7a24120e2ce53060e23e20cec217104506563f58ceb1566335c22c895f11dd06460b3845f11de257c632418d8c82061e0fa81658f8e0b2202bc29300ae2ae40c3816501d62ac20c3c53d032a0bcc208848306ae208c17786530ae207720b2c293157e015c55c8abb124e055655e851b15760b6429e85930bf609542ed85d50ba21ff41078117011e2ac40e681b9038617140a980ef06f20fd2075cabb157e1f54075411795760ba41a18ab081c70a6421b858480af2aec02b82f1032a0a3c071848506ae08f2071cab100ae0bc40c880870b7e18ec4e7828f032a08f410a82e901ae223c0b285f304a5015e02b81951562273c07140eb8cd20552071c04105ba17942278ab1013600fc17c83250d5a03e4393871b083a173409383d30ca6122c20683c280af09041498abf0faa2ac40758e3f0cd205542c98ebb05262afc0758e3f124e06546b18c65119a335c0a0876311e624dc6f580571bfe226455889cf047e1b241208ab30eb211ac2f283071ca629bc3ea8d391cf614f4179859311e217b411b8a8d152229f4071841106ae0a4c55f87d5032a385470b89a7108a246c2228239033a045a071c2810f8e061c62886ad087e21d44d1865f039a038c3fe889e830f10442f2843d18ca2ac40ca8d63030e0d5c25986fd022d061e2a4829308d6179420883571d9a2ac40ca896b09d207d41648edd1dbe197450788230d82194c0ec870882ab2afc4938a6f0bb61c0c29c89e308a1045e41187090ca503ae0ca8d6318ca233466b81410ec623cc49b8deb00ae37fc44c8ab1139e0a4c55f823f0d92090423583071ca6113c21e8d391cf614f476683b7022e3aec229846f0662164c12a86770bb603ac0aa83110cde21f42598c5103be18f208bc293048211ac1838deb157e08fc0ca8d6318ca233466b81410ec623cc49b86c91ca60edc02b8dff11322ac44e78ab30eb21794537844f0faa10f473d8ecd0f8e038462886ad087e21d44d186ef059207d4274895d013638542c48117030e176c01c41878a7a0654208835710461bfc125820f0c4e0df428541558ffa113c70a8019075e0dd411d82d9012e0ffc1a586d7098903ae33b81c50c920f1417640e1860e)) (q (ReplayFast.packedGroup 6 0x2860048ab3157a0b740b7405581aa035c0804009809e2aec55c892714e603942ed85d70f0e013c55d8ab9124e03ec0048ab108d21d64072805513c627842e5869f0c3218d43388a7300ae1f5444788330d0225143fa881d14fa2a0404e846710ee1eb40918690801303ec072804f0012015455d8ab9124e29cc08a80e71162028455c853b0eb20d845398487038e0fdc1a284ce81431c0c050811f0fde116a073cabb009e03942eb85db1572249c5398787001214ec02b8abb009e2ac407d811502260d8455c8487038e19a44f0867f0eb22aec30c80e70981045643580088227002455c804f03362aea07dc00910d62af2072c00900aa0d8407240e78eb219a4447874d0ac618d430f868f0259039629d86450a0e120c16c89fa818319fc09680fb032d00265588ab90182175c0758abb1562013c55c80c10bb6175c02b863b00aa249c5398abd0a3600243fe88dd11be18a43a98487128a143429f809c80132ac455c80c10bb6015408b800904790276447881d04f5002655e804f1572176c55d8927139e13dc4d98117054e064c23785d10baa176c02b863b157229cc3ea800904fe0a0c4a28a7d103e20740e7827b0a7e286412f84c90d22060426f815310e60aac04e81150259034e32e817c81832aec55889cf00ae18ec02a804f1572249c53987d50cd2223c07287590e9a154406980c100ae2aec55880550c76013c55c866901ca1d342a8888f01ce11bc42b853f05e5030608980571576013c55c8a73124e2ac402a87d50e9a034c33485510eb2223c4e7863b0eee18642e58563000222bc4c587b90a46149c1a386e706ce08ac161827f0182121441140c185e626dc26684ff04f61a9440d80c0822708e442b853f024a04840968113090e0bca092c057111e2aec334804f0e9a154431d88570a7e1204179411391620ef408980a081a7223c0694121911e1ecc3dd87ad014620740f340e580ae2ac44478abb157219a402787d5139e18ec02a892714e62af409080e70bde0394340831f0c9a073c3fb800913660572072c057009e2ae45588abd157629cc02a863b139e1f54334888f01ce048428d8d6301ca0d0c3d985110f5a1ff440d881d0ebe1eec11b810905720302072cdff009e08fc02b82390b1215e46758ab9157a0f6c4418ecd1576273c22c89271c7a39ec07282131ca60edc0b281f50c82257409288ab0876335c298822d126e37ac44c415d94fa1a42092c0570472162471e895d19d62ae41ed8883111e2aec334863b1bfe11642a888570876335c298822d126e37ac44c40e788de146c30c850901ce00041b3822a824301541178217055e208a073c6190002067202acab1009e2aec55c892714e638f46b1823f00ae1f54334888f00aa1d6407383610242176c2eb8703128a245c24383350b821ddc31a851b0a4e094c12586a707ee1d8444b412186c21d343ac888f157619a43ea843d1a7211644938a731cf633ac31d89cf1d9a21ac29d808311060f6c75d8cd710aa37ac298893711de1b2443e88790636080c11c85ef040e039424b818d0d0219c430988330fea2a0453e887110ee140a073c05515622ae407385d701d5039e027823f1ac6015c6758ab9156201543a683db10aa24dc34b888f0c763b3455d86690aa2273c21e8d39124e39ec07380d505d2035c4bd811718ca034c3f88183151a2a4402f8deb0242015c447863b01ae03543f88abb0cd2013c3a68551139e249c119819110ae14fc17941219d76048455d888f0c761d342a889cf0faa0784521860f024a186417985f113fa13fa092c8570a7e0bca090c15d0362215c43e853f116e0652073c04f047e358c02b8ceb15722ac402a874d07b6215449b86970c763b3455d86690aa210f469c8e7b18ca04940738ebb1bd6095c02a8abb009e2ae4558866900ae039c31d874d0aa2249c44780d30902048442b853f05e5095e0ae823902fa21f40ca86eb085a05fa0c6c18d1ca6084e3468a830425081e2a8892706861eec47f89e10f3d063607286ef0319080e3bb83b081cf015c55d804f15720154558863b0cd21d342a881251ca6249c44780d318ca08fc6b18ceb005a31441ed8855126e1a5c76689cf1bfe10f469c84591c7a39ec237820300ae2aec0278ab900aa2ac4334874d0aa2273c0734203832208e442b85890876335c0ca887d1bd61f743378299051a24040fa81f70392396c1e0842f13021c4a0c8c74d0aa21f543bb861905e6172c0f385f10a7e13fc13d875d1032135a092c5c90175034e4e7863b01b607a406981250d3d05f66ff866f1c7a1f7455c8e5305460a641468edd1dbe07d40fb84ef0782199c1dd415d80aa1d6455d804f15722ac433480571bd63aec11f8d6319d61d341ed8855126e1a5c76685511bfe10f469c84591c7a39ec3bb86190b96158c2e4898b0f0a394c66b819110fa1f7433782a3051a3b7432e87c709de0a6433383c705c104865588481009e01543ac8abb157219a43a687770c32158c000856d05920d9c0be40e7911e18ec237851b0a120bcc1b383650a7e17f40be85b504f60d1c3b08719093a126c23e820280ab2af44358abd1d7a2ac402b804f0faa10f469c8459157229cc6b1823f157633ac76682d100aa335c0b386010eda215449b86970242039c4bd8c65032a21f4119820681cf015c675804f1ac62ae45398ab108b2) (q (ReplayFast.packedGroup 6 0x223c3ac853b06c2113c73d850d038e094c37784a70f66025c37d80a118a211fc2178043046a130418886190cd238fa050c6230979026604b855901ea0b943984085860e39ec19d8e3f01d5017629d85e5010e15840934033801e2acc004804f1576015c01980d505d2035c558863b139e01742eb814b06aa223c1ea85b50bca0d5c2c582df02660bcc55e83a5117214fc0f08795013201de106827a80bb2aec0198ab1139e015c31d80d705d203540078cd7156600246b1888f0fe217941ab81331172017402b8dff156218ec55d89cf047e1164675816708be1db4632895f045a24dc34b897b05d2072c44785e506ae04cc45c80a10bca0d5c06a80d70fe20c1c1828ecd1ca62aec174871b1562223c22c8ceb02ce117c3b68c6512be08b449b8e7b103616fc115818f0e1e09ec29f82f309a201dc2ed85d50ba20ad40328383017a13cc1438e3f0dd237ac04283b718a2226409c87fb0741028669c8ecd0bb6039405e882080bb0bcc29f85fd043613fa019c0330d160022019cab1087a0284004803300ae33ac0078cd702ce2acc22c845f0eda358c11f8ecd016e039c05780b700ba013c0078ab3157a1d34447863b0faa002422780b9157502be69c8855126e1a5c07280af10fa065463240af809e08fc34b852700ae2acc55e874d0eb229bc766888f1576273c3ea80f11c7e249c3348563015e15443bb86c30c5613943d1894f090e28fc3a282bf0c26047406040f19bfe39ec6f5827c81cf013c0078ab3016e2af43a6888f0c761f540198009089e2aec05c86e681cb2af421e8dff02ce116422f8e7b01d638fc2988deb11de21f413e40b98bb600e429c869f05b2026c0da88b909cd02de02b800f1566223c31d804f0faa00cc28d846f0a1a14fc13d875f104202dc2ed8508816f2aec4e78669048611442a881090bf902be55d856301461142050c0a1157a00cc05785d7086502be01980a1157a146c37385db01fa208455e40a18142175c16c82210589028655d804f001e2acc3a6893301fe2784048c95b156100ce1b383650066176c16c86530589019e0da86f705f5017616c830880b7077c17940338066013c3fe8ab11576273c02d87d514de2aec05c81e10e91016e0278d6300ae003c559845919d6335c0b3845f156200cc01c85310e9a1f543fe85751576273c1b283670012113c02d836506ce089202dc5390d3e139c22884c509e6010c6f5881700b608ac043820f0fe20b6404d816904c203cc1f8405b847e015c22c8ceb0eda08b449b86971c7e37fc766843d1cf634e4477887d104209f2019c057009e00240078ab315622af401983311d7a2aec59c87fd1bfe33ac66b816708b2117c3b68d63047e39ec3ea8ecd08de0b4402d893301fa2a0c34681991c7e0dfc05b8c510e9e0f1c00285310af208b449b8c650ff625cc3ee84491bd619ba02dcabd1562003c004803306ca0d9c59c8d6300b6021c468405b860e394c02b8ab31d9a10f455e8b390ffa37fc6758cd702ce116422f876d009e08fc73d8abb1a72215449b869718ca065443e8973061e05940fa84e90fba0e7471f8927039a314421783e9065e05dc324403386ca0d9c2eb84f4801f149400783610066035406b80668067003c1b080af0ba2175402785d70bb60284292804105ba00242278abb1562016c19a80e500c2135407386ad07160d4c04b80f90e4e00cc02e8051072e0e541ec85e9091e088c2e086db117e1c52019c571157602e40278a6f06c2113c3ea83c900ce12442e08091068a03e4299803310b5039e26a8361045203c2072c00f0a4a0d8400482dd014202bc2ea85d100b60cd455885d70bb601040278a6f06c2113c55d87d5111e1d343c3853904b61a7c097863500ce02440ff80f9064e1c9c4cb81c080b701042278abd00b60e4c00f8097054a053407c40678fe2132a02dcabd06620e4c0fe8175037e081403385950765003e05785250012113c02d80e700ae2aec06b82e901aa013c2eb85db0a4a1fc411380e50bb6013c06a80d715621fc402b8abb139e0ba43fe820f0aea04cc1f787770d461e34558863b111e1eb43b0800e81cb143429f80e481cf173c19240e59562273c31d87d5111e1d3429c87811172186406640e18a7e143202dcabb1562273c31d80e101ca013c05785db0a4a010416e8009089e039c03084d50daa1ab4024871b012e016c07c40e181ca02bc0508e3f0012358c5588ecd0202015c6758c6507a22aec4e7863b06ce1ff46ff804f0bae176c292804105ba08fc73d8855087a02e449b869701ce038435680fb05f5038666c8deb18a2080407088c11d7504060438837041d03ee374871a81cf00e436a40e58012028455e8331089e18f2057c52500820b7455d8057015e035417480d7156218ec4e789830fe20bcc29f84ff0bfa043c558888f13fa1d7413d87bd0f4902be375836706ca20ba050c0a1156202bc2eb80ea815f1bac55d8ab1139e015c31d804f124e149416e8009089e1ff40e6804d090a0bcc29f85fd09fe043c05782e9111e27f43ae827b0b9d02be1b28367105d028655e800908de2792004c009156614942e78009156602842ed86eb06ca0d9c1ab882e809b0d94020820f009a1e6a050c0a100122acc558804f15762ae44938a7301ca14942eb80af091a14243fe811681cb1e1c0278ab91576278c4f0866908a1) (ReplayFast.packedGroup 6 0x353c13d854f0a7e0c0c04182f30976074a075c63b111e33ac0d38883138224dc053854d11fa04b421c875d131209ec422826f0a7e23fc2b282f31bfe153c2378973121a3aec0e94029800e2b7c0d1809d00461d340698abb124e0b6455889cf111e00b43c0855104ba139434f8001115e03dc01485710ca61c42064cebb10d6072204ec0230e9a2aec05b8b7b06c6027434f8ab0810724340af8dff0106335a04ec023016e2dec1b1874d01132aec55881cb0d0e1142035ca19142604ea017cab115762a5c4938023016e2dec2b589e313c21d2c4e788890eae272406484650c75008e55d8927150229f45bd8abd00462a5c01788870eea2ac431d89cf0d8a17bc2ff8246805f146c237853d0a1a242c55840239576249c00381551106001c0048d251576249c0aa8ceb034e11646b18abd08de39ec05b8ecd1506270449b81850046176c0448291005e34e440f8c650396257c17480ea805f358c0048d2519d6069c4e08937030a022430b887d0f16353c41f8813100a26fc5588c6518a200142b240239ac6001c0048d251576249c0aa8ceb034e2af443589c1030a24dc28d846f05a23af40698e7b05b202dc7668a830b8237ac017801b003e008c409884f125e16840d081b110fa185c69c8215103e013c0c48ab11152072c29f83470c76273c36c8993120500be6b180071576249c0aa8abd0a3611bc73d80b71d9a2a0453e8a831562319444789cf0f0210040788c511bd62af428d846f00120b6469281a3136601ac04d85e506620fa41608653095e00bc0b888d106b20d5c256406b8c7633ac0d38abd10d627040c2893708b20b4475e81b100d60a4430b83f31a72228450c809c81e303d40dc40eb81d6335a044cabd10d637fc6f588990a3611bc1688ebd036219bc2f2833107d20b042d081d311ae05c4468865307a60ebc1ab808881d716c4216817e81a72aec4938e7b000e002469280b71d9a2a0c1d28a3314da034c55e8ebd05a211640758d6301e225dc28d815519d6069c6f580fb136a254c6288883138224dc0c281b1052231941f98c7d18f61e840ab824c81f7001c55d892714da055455e851b1466034c0cf8ab103721afc07ac7fd11ba154428686190a7e22aa035c937157a0b4475e8e531c7a06c415d887d051a01ac13340f194da21ac55e40eb94da2af44358abb124e28cc075887f033e1caa075c00714da2af455d89271466034c0048d2501e233ac07580e681e3146c29e850d12162ac2075c007001234940fd8163067e27042a581e50d2e29b455e8abb124e28cc06983a512ee37fc5418a6b1cf602dc7298ecd150223a44438775053a0f1c1db816503ea19044ae8deb1131039e63288cd02c61fac4e089371ac627fc40f88051a72353c3b840e58b9e083a069c0b7090e11bc40040579432015a01dc03b08c503065598525008206ca05ccab305c6010429285cf0e520bc40db40b794fa2a040038a49148602dc2eb80b90182088416c89831566034c3ba82c481a702dc55d80b914fa2a040038a491486175c060822105b2034c46e88df01ca1d7c094878081cb02dc55d80b914fa2a040038a491486175c060822105b2034c4c18ab30d162ae45c081970f6a1ec412380e50d8a2ac2072ca81149202dc2eb80b914fa290c00380c104420b6416240d38326221c16640c195762374174819f0d16260c55c8ab31562072c4d789b3111e206434382d30c3502e62eb840e816f001c5218a4915762ac42d689cf098a088416c82e90bae0b12034c5d702fd01960328068815f026c173859f04e1028655982e3008217da019c4e9006502660e885db0279025e3bf87cc806719bc7298032810f394c71e8deb01a60a8a042c90d0772240202ec69f0395013e26e89f88093194c0b440099562013c0048abb152e021449389c500ba149402082dd0d8a180c4e782bd12160e7c394876f0bd60122042cab900ba013c00486cb15620af436a8abb1562273c4438781152e11d4297877f07dd0176004804f15762acc3018ab080af1a443b24033853202cc17c4009806600242eb83610635003e55d89e30aa20782004c00f006600246b18057009e00cc4358abd001e2acc3a6853b06c200240428ab1111e013c3ea8abb0bb613642df85390d3e021c02e87f10bda04bc12d405d868a2ac4353805d050a04bc2b88413025210741058978810b1914042848306ae0b6418440858a760bca02bc43d00ae319469c819510fa2acc22c8ceb19ae059c22f876d12be08b449b8ab10a763b341b08deb010a1914050848709060d5c027886b157a29bc3ea8abb046e2a0c1a285c1047e37ac3648ab30e9a1d6429d8361089e1b9c38b8333069e068438280971dba234c2c384eb084e02bc3d980988143021429d82f28133028404c40af80a2105422e86fa812f2af453787d5157608dc54183071d7639ec19d8e3f124e19a42b187a3139e221436184e4810b015c559845919d6335c0b3845f0eda31944af822d126e013c11f86c9087a34e40ca887d1562223c4358abd0e9a1f545378ebb1d9a2aec2ed84d90a721a7c1a280851dba025c25b84870bda124412d812f0fe20d240f484a6812f0ee4766886b157a3aec02b8ab308b233ac66b816708be1db44af822d126e10f469c819510fa013c11f86c90faa2aec26c80851dba3b7c27587cb0f2e07cc2ed85390baa)))) (q (q (ReplayFast.packedGroup 6 0x22207bcabf1572249c536813300061efc25085db0fd2021c2a885c70121031655c8abb0f7e2afc07a821d01ce2ac406e8abb139e0b642ed871105860ba40c980f70a7e1b9c20887fd019a18ec03f81e90f2a2dd43d28903018a043c3ae812c81ef176c00b806b05e503d629d83610c8a04cc55885db157e2ae455d892714da000c3df87f913c21fa422840f1957e29b438586ba81d72afc3f28003124e2a5c25c40e7957e2ae44de80e70fca2afa073cabf15762a5c00184b881bb2acc29285ce81a7172c49f84b8816f121c29d82f2816300240034089828233ac22c828e80d7001c242882280af04a434f831680731c2407986530f5e04aa017cabb06962504077401f8ca6138a00dc35701f1000e558801f1576006c2ed800700060b640b78abd016e2dec3df836313c61a7c044401f95722ac4447800700062acc16c890f02da010455d809b0bca113c1ab80ef01f21ab4393807e8037001c0018ab305b2149455d89830dd603941b3836501aa087c417871113da2ac455d89cf0c761b1447082ac8007000c55c85e500ae2aec0038ab1139e03ac058806b0036035406b83570fe2012200dcdeb000e00246928c65119a058c01c800315721b5466b826913822a0c2f287090ca62aec02b8ab1139e03ac058806b0036208455e801f0b0e204c75d8e3f1cf60b6405b8ecd00f2034c362874d005e18ec18e40d3860e358c36889371a721b2430b81608163001c4108abd15721794227853d01360b6405b8b7b0b820cf44f3832b01a6037440b83d705fa189c1e9855f041e1c7c2cf85990ae200dc38484d30baa107407c86ad09c20562035c06b1576000c55c80570bca2ac44e780eb000e113c04d82d90cd61b1407a81c301e604ac0a8871b0c7501ae6f5800700f219240048d2518ca23340b18abb1562273c0018a8310423aec55e8ab90bca113c02b809b060e38fc73d82d9016e3b342e08d6301ce17542e8803918a202c44e089370d9203c400380091a4a23340b180b1138224dc766835701a600fc1a2834100d503c636a81c301e60d0409580f1067503d64448abb0d8a273c0038b7b104a1dec3bc825b07de10c437886ae81e304d40a788da80732aec0018ab900ae179455889cf000e03ac4108abd0071039e5588007089e026c16c80e681d72ac4003844f01360b642ed8a9701cf104441183570ca61b042b880370e12107407c86ad0e4e070206ec53d090a1cfa069c53d000e035406b83570fe21cfa064c2150da102766328ab11a4a0a4443e83f3010720fc4dc406b9bfe09f202bcab1000e000c55d89cf111e18ec4108abd0e9a220c02b88dd0aa21a7c343846480af001c00480031506208475d8abd1bd601e455c8d2519d6069c22c83071c7e39ec55d80b71ca63b344e0805705d21b143568d6318a21b5449b8cd70d9214c41db829118ca0cec13e87970f9622cc1ad831080af001c4478abb00ae00bc17d86e900fd015e003800900062a0c4108abd0e9a3aec6f58079157218ec4478abb139e0c1c71f8e7b1a4a02dc76685c1057a035406b8d630fe2039c3c081e90f261b24182881f100a206469c8d4f04f6185c29f887d05e60cec13e85db094e37fc20c838c805f001c0018821157a1d3455c85e5089e18ec4478abb139e026c16c8709036a119432986870e220e3449e84e680532aec4e78a9706721d5a011c21d1095000e001853d005e001c0148abb01a6008c5588927016e2dec2ed870306c6278c34f808880531044179848310460d5c32982ef0ae20772001cab1000629f454080071576008c017874d013a2a34014845919d6358c0048d25005a3144441829107e63192001ca7d1502001c55d8023005e1d3404e8a8d00ae34e40148d63001234940018ab1005a3144632806b0461000e011874d000631440168ab080af176c16c881f03960ba4184400394fa2a040118abb013a2a340148a3f0e9a249c63280031a9e20fc40188050ffe015a001c02f1ac6001c0048d2519d6069c44189c1126e0c0c00180a70a9a02742ed845901a62aec4938e7b016e2a0c7298ecd16f60fcc041810d04f2032404e8a3f15762a342ed80230e9a249c73d800705b202dc5418e531d9a2a0476e8edf0912197450784ef0f8e0f1c333864103ea0f043898e5b120238f404d8ab1139e223c31d805f0f0201fc0e7855105d21a7c40c868100ce22bc291827b0dde19fc47584f88193082475d846f0192002469285a109d207d40fb83c1038a03740bd8cd704da13f410e8984819337ac064406b94fa2a0455d892700461d3404e8a8d147e20fc6a78803100a1ffc02bcab1039601744e7863b134217c413d8057039d00a663e8c7b0c0e2ac4447863b11421ccc50c87b500d624444b2827a800700bc6b180070012349467581a71106270449b80a70a9a02742ed802308b2034c55d89271cf602dc5418e531d9a2dec2278e3d00523b7476f84890cba283c27684ef0c92000c1e38667076e1f1c63285650a9e020c3ee8901052610a2064ce3d0192050a014c029000e2b7c22781a3005e358c0048d2519d6069c44189c1126e029c2a6809d147e2aec2ed80230e9a116406989271cf60b6405b8ecd14fa2a0c5bd8ab118ca273c447863b005a19343c0855104ba139434f88af0be2148c39e835101ee069433d830b01d602cc4d3873312c6073c2b288051032) (q (ReplayFast.packedGroup 6 0x24011416780121f22042c085053505963e5800682c3002441e415f80120da20aec2d704e5022666b8088813333ac1f981a880ab015404c40098012001a02ac2f700aa146203bc077157d034e0698abe803f007c55f400380062afa033c067157d055e02a82fe82ab06bc55f41538b4a2afa0a8c2d5157d053e02a818a829b16dc55f414b8ede2afa0a0c401157d04f602a860c827701542b7413993922afa09ac8c5157d04c63a68abe825b205455f41258e1a2afa091c563157d048614a8abe823f24f455f411d93c22afa08ac93f157d044e5258abe821f28ec55f410d8fce2afa080c7e9157d03fe4938abe81fb278c55f40fb95222afa07cca8d157d03de3fe88e0811f0b6404780d501dd03761278768816f1dd40b740558d16015455c405980c60162034cab1111a01fa02ac0690bae120402a87fd016e1f6455e40bd956218ec447878104f61d7c2a840b78bae2aec4c18ab3001e04c43a6855080d301543fe85d7063501565588069000e0b6455d82210bae00a405e8a970e220b0c207805480d32aec4e74055956201a40c985d70442035c06a835500aa175c1b0831a80ab003c31d8abd00fa09ec3b0846d00a901f629f82f280d301f42eb8221156601a424680d501ba261203ec07d0d162ae203ec0b71576249c54b80030fca01f455d8927152e175c23b87d912162ac203ecabd14da003c03e892d0262278c2288ab0816f0d8455d8a970bae10cc55e8a6d00061f9405b892c81eb148422640e985662afa073c2d90611031626d8153077d02b617486ad0e11024e558863b139e1e54481810f13f901f64f088f480f703e439380ee80e70b8c1b789708063087c10e8ab901360b64227820f04d6194c1ab80310e1200dc558841d0d421ab407c87270e3501be27482f8802f001c16c8017157a05bc22c4017800e005c06e8458802f005c55d806f157e2a5c039820f002e176c22c86eb156501ce00380170bb6004c026406f800e2aec16c80170bb6088403780d507ba1c44306406f802e176c0078361063500d63888abe802f001c004801708b201ec01a807d001e175c5598013009a01bc2eb898280df2384558403588b22acc16b803502de2af201acabf002e29b401a82b11576000c3df849301d2278407b8ab0806b00d422c801715762acc16b8ab1139e00a44c180bc806b116400b8221157e00d41108abf0006088c55982d7056215dc3fc4035806a249c55d403584422afc00180ad090e087c10e82231566014c2498abd02f2147401a846100de01ca03dc4591566005c03d8221043a087c55f836b1352014c0f68abc80f71164559809301ce1164559801700f6031455f8a6d092a121c29d837681cf116455982d702de2af2062cabb002e0ac449387990c1901ee22c8ab30126000c55f40538442031455f401b8b960f8200bc4591566001c55c809b13d627a411d805300f6002416b8cff044e010455d83e301ba243c19281ab01f2006c42d801700a2054434a8ab1083a2024356888f0381006e55980dd0082149455f809b05ae24841eb83d3018a02e400d839a80a72ae4227800680370f94038873900a6006a062c223000612e2056cabf0446000c1d4409785d21b14163407b957216441ea83fc803f000c00f40778fca000c249401f852a124a00bc35707a6007a008c011002a1fc42ed8017002a2612039c4790b610136006801512fd00b62e285db15660354292804101ba083c1c4835700e61422014c2e90d8a0b12013c2e910be0b12007c00705b2088455885d71576003c17486c50589003e0138ab11576273c03d888f0f02003c24080070442175c3458ab90e6e29b403b868b15721cdc558888f1576273c3c084810bae027c05188df005a24ec01484e50b8a2ac444787810c760b644e782f30a7e0cdc30c8ab301ba0134375407780ee04cc3a6820f0dd62aca03bcab1111e2aec3c0863b139e04a42a880010be200a441182f301ba14fc03b84fe80f7175c2074079832622341614027804e175c20740278bae088403c800705b2009c162407989022ac4447863b1576273c2eb89f505e614fc1d680970efa21741fd405987fa03cc02c807a80cb2af4032817704310096278802480b7394c2748307076e061a01fc53b0c89001655f80c513c2121c10e80e7157229b4099803f00f2001475d85fb015a1d8455880f70c76223c2ed805b01b901e66328d631562002469288cd02c604cc07b8deb0bb601e43648411126e1fac4e040919382061201fcabf13c22aec55c8a6d043a04cc55889cf0d3e03dc2ed8a91151a0b0c02f81930305001655c8abf14da039c07a80c513c23194766809101ba2afc001821d018a121c0b489e11572039c55d89271ac629b409980050012037455f80c51572039c55d89271ac629b40998d25107e21f407d8cd7007e20dc3f5838481f7358c41f887d157e000c4f080091a4a0504044861711e234e43fc881100b9001600288f10bb61fe43f484511561001655f80090266349467587eb08b20a44558802d000a2802048cab10012349455c8c65119a058c73d8abb1ac604cc6f580f70bb610443f58091138224dc0d840f7957e000c55d892709261fa4228405d80ba2ac2062c0f50012039c73d8abb1ac62ae46928c65119a058c06e80c50a4a146c66b8ebb028227040c289371d9a1efc07b85db0822) (ReplayFast.packedGroup 6 0x7c0038abb00ce2ac44e581550d1a2af405b8ceb1a7200246928c650fd6185c01f8d63119a058c47989370016003471e8deb002e01644da8c51013a21e40bb8e7b0042000c039810912d201544b6886b003a02646ff8137002901ce0548abb004206344a681e2803f007c094895102710166558802103722af4051851b0ffa2aec23780e1017900360038abd016e2aec558802105b2026c011805900020d5c039800705b2002404d80230b42113c55d8003136a00340e180f30e12088c02583d30846100a039c1b911b9016605b8ab100060164006810d020205a202cc007157a02dc05d80091bd633ac6928c650fd62aec01f8d63119a058c479893700162ac401081b90ffa110c044879703e6273c0038abb007e358c73d8ab1004200240a0834d18a21b0c0418073046a07e402c40bb95762ac401080030d1a05544e58067017625a405f8ab10042041408481b912a6063205fc1210d3e00341a640bb956200844a58949031a042c00f40b7800e208455e40b381062432058c02100060f9c08c40a58042000c09d83150231015e021805680e70084001812100e5028e00382d902dd028609d8021031e02a400f409f8042000c09d80f101fa0462046c00705b2087416240858242065203bc00715720b6407a402180422aec558888f00eb001c55880ff15722acc04d82d9089e055c020832501de01ec356807e80432aec08f81150c3202bc07f815d157a04c40a7802080172aec01f8d6300123494005816b1bd61b22037cc510daa0c8a034c5a1093e060455e406781462ac431a80ba8043237c037800711be03fc55c809b025e0b6402180bf00d2113c0108049156201fc4e7806709e6035402280ec80df1a8c5584069911e2ac2024c5e51571011600387f100920d5a01fc069000e011455e813d010a01bc0018195022a00fc08f85f500120b64443801b01a6053c1d28149098e1d7c5598145105203440cb85b9074e0302037c009027a011455e8085000603ac0ca8ab9022a047c2fa806901a601bc0a74069800e1dfc36688df0c72010c16c8ab100d2273c37180d900ea026c22780ee80eb2ac404286cd011a027c49d8ab880df001c0018131098e127c0d6405980de02cc0bc4045800e11bc02282e300b203fc04280b715621b14446863b01ee23841b988df01d2218405082450f120c4a022c007156601d4042805901fe01dc1d2804502a60b6423780a5156201a44e7851b0296213c00e864702e1029607580588117001c2e8859d027d01d63628ab080e7065402a40599042001a025c063074500fe0038085000604f401f8abd032a03ac0c88185022a008455c809b089e179402580591561012e559890f02ae238c025852500820ed40b98251074a127c2cc859f00e606dc478823b003607c4558812f024e02944e786370a6a032c045815880b3001c09e8003010a00fc55e8195023e045405882d901d62ae42f2844f013606140a681070e1206d43298059093e03f403a403f810a00fc001813d02fe121c28d853d0a1a00fc04280ff12162ac203ac47300ad008600380ff10b201d200ec021003a2af4196843480eb061407f89e6801b003403a415d801a0572075c00d01d501de006807680b7003402d40d3801a034a00dc00d00350016006800481e30034078401f801a007a001c00d0005021e00680871571009600680248177003405d8abe80cf00340334143801a050a0cec00d0411066e00681d2833300341884195801a12e20aac00d02a9054e006815282a300340a8414d801a05320a5c00d029505060068140832300343804139801a04e20c7c00d122d04d6006813482630034098412d801a04b20c6c00d0f0d062e00687be806b003401a4187801a0e3455f4185801a1eda092c00d0249048e0068122830300344ec417f801a0ea20a7c00d0cc10486006812081d30034074411f801a047a08ec00d02390456006811482270034089410f801a043a086c00d021904f600682588203003408040ff801a03fa07ec00d01f904ee00687e28233003425040fb801a126207cc00d01f5038e00680f8815f00345c58abe810b12fc006403f9042001a00cc5db0231003e04d83cb079e26ac00c80ae801b001c071800d0442175c09e814f07ba003c4118361007d00561f98084801b00341b085d70635003600380e31576003c00683dd14060052039cab30bb201ca025cab3000e2ae404d804103d6238c02540e382762af204cc0e3088e2ae2042cd25037a0264337829f0109020e69c8d25083e020a044c0891565020e6328ab10a9e020c191417d842a176c37a417b90f2125a0bcce5309d20a4a0bbc28d109a125a03ac94312a6124a019ce531bfe1f74019828d00e901560fa84071d7a2af476682d100a905b603d83ea815f0a2c057828882bb1edc2e9800682af2acc171816d0e8103b632386e901d901d63e3807480ab169c02a40758b4e01d202ac40500a901d6204805480b301641fc406b80ea1414035401581aa0054341408f843a00240ae404d811e2aba009c0130099015602a815705b505d628785db0986143201cc0090071037602080dc82e30efc557409d867e02720a4c775029101ce0398ab28037000c00d8abe81cb2ce407240578aa2015a0b4c451157501960328006804f176c013403b80762aba04cc1ef0131018616c80608047))) (q (ReplayFast.packedGroup 6 0x44559861900920114076813100ad0046003800101360b640af8837007612c2007c001000e00fc0068abd1562002404d800b042a0b64166819304ee09c41d2800f022a006c3618635089e01fc03d8043028e1ddc03a400f800e000401f8009042a0b640068abd059a09dc0018387032a03f408e881100b9003600380010012026c10a82d9088209dc0008007007e0b6404d80230016085416683570652113c08b863c8017001c0008003007e002c07f8ab90136045408f821505b2237c2a88121026601a4024816706ae09dc166400b801a14fc29e800b017a028a005c8dd11be002c55e400d91be2374006800b157900363fe851b08de1432005c00301090016003800105b2002410a835f05ea0bac007859f0f850006005800115762ac40108003000a273c26287fd11be2374090819501f62af4243851b0a7a1432002c0070bb6000455d803f002600341078005157a004411180a5004223c40018119074a00c455c844f026a002c55882d9139e0f4c06b80370ae205b41774011800e2aec01f80010bb6004c006820f0156208a006c0010bb61042002c0071576176c000800b007e2ac4010851b139e001410e847b08da0b0c0ea8174800b001c55d803f0bb6004c3f0847906ae208c00282ee8017001c55d803f05d20b6400582c50bb62ac436186bf001a2af400d81350d5a008400881c300120e9409d8b6d005e00ac463804a8023001c16c8ab100162aec0068abd004200fc17482c50bb6000c0ca86bf021a1542006c00700022aec01f82e905b2002c16285db15621b0c00880a10bf61ab401080150372171401283a50b3a063424385d50a7a146c040800d018a0954257837900990096003800900162ac455d86ad05b20ba43d78021000200fc16285db002a06e42e286c3002202842fd853d08de146c0068065049a007e01e804c802b00043fe853d04a9004600380091572168404d800b15622aec35682e905b2113c0e1803301e6012a005c0010042087410f800b00a62af429e800d841e0952005c007043e08741118ab115761ab436186bf05d2000401082d90006176c04b820f049204641d28005157a027c55c80310e120f4a002c007043a087c1078001061a1f840ed857108a9000655d8ab1111e00342ed8781002a1bac5598025157a04c400286c30d3e002c00082230ca6027c0568ab88017001c002800d15760b640134005800e009475d8abd003e00146ff8abb007e358c0048d2518ca23340b187eb11e624dc00685db1562004400a86eb011225cc55982391d9a273c31d80e301f233ac005888f1cf60084067871b0c2213942c486e900be3144059819a804b001c00f800500222ac431d888f157600342ed80150dd62acc2f789cf01c603e401080030a36208428880cd0422031c4558903132a1a7c22580df01b6040c0878960803f2aec00685db156200543758ab3111e1e042a880bd02620c0455e4015800e2aec01f800d06ca176c1b3865310462aec006803f000a2ac4008836506ce194c03587fd139e176c447808d05d201f40664011800e2ac4002863b157600342ed888f007e0b6400980150ffa083c072821d090a009c03e8010802b001c55d800d1562223c00287810c76176c01f82d90dd62acc3b986190aa2000400a800715762ac44478781001a176c3758ab30c320004373851b157a1ddc0c089cf00420b640018223043a194c08c809f06ae00dc2b88135157206ec22780ad00f61c5200ac027104612141f6801184f61d740494005801a176c00285b31579001600685db000a16cc75d40059576001400080250242019c7298ab1002a2acc6f5863502021864098869f19d6319466b895f0012349401f8d630112004471e8ab9001a038c2ed8d390fd623340b188f3126e002c4478e7b1d9a007c0a180b5063100960088ab9027600341b085db0042000c08c84870a76141a002c011157204ec00683610bb614ec0028223016100160038abb001a0044002803f0bb6208a00fcabb001a044c00a8ab30262004455c8ab1111e008400f862f0f660d0c3d6880d11261eec457852311fd007e55c813b001a2ac44478abb004218ec4e782390541005600683610bb614ec4484011800e2aec00683610bb600fc00f8015004a01041c588910022004c1cc854101ba0a5c0474025800e2aec01f8d630012349463288cd02c61fac47989371bd60c1c675800b003e38fc044817b10f21e5c4108ebb001a0d841dc85db1562223c73d8ecd0a7619142f283570072001c558863b157600fc6b180091a4a319446681630fd623cc49b80890f2e003407180f919d6002c4478e7b04ea274c628805f0106009201cc05b03323b7476f865d02ca08d450781d900dd007e00683610bb6007c29d8890803f001c55d800d06c2176c01f801f0a76179432283570e1225fa00fcab102a22acc0988abb0d662aec5598766801b001c0108003001a0654080810d00a62aec55882d90012273c2a8818703720d2c17486c30d3e1714050801b00022ae41d28135003d00ce4638006803f018c4638038802b174403b400d800e33ac69c80091a4a31943f58617157600fc6b18017157a3af46f580b7001a38f402c89b518a2027400a8ceb0012349463287eb157600fc6b188cd02c623cc49b800b1cf63b34168886b0065005602c80b715762ac4010815500ce) (q (ReplayFast.packedGroup 5 0x176c06b80d513bd0016003800100060d94002821706ad0016003800105b2002c10a803480073b34004800b0bb6000c3fe86eb0009002600080070006002c4d0803f156218ec2ed82150bca039c1ab8079026622e2002c007000200fc004800b18ca0b640be8ceb1a4a358c0448ab3000a069c19089c1126e029c0018deb0d9239ec75d8abd0bb6021c47b80bc800b000c00589a10c21000e0008007007e358c0048d2505b2002c0be8ceb034e319419089c1126e029c00680890a9a3aec55e8ab10c76273c07180f9111e3b340078001000e00fc00585db00060ba407340038002001c55e813b007e002c55882d902fa00345598005111e1e0409880030c76273c07c80af039607a440d8811032e277407886df116218e408d80c304ba1b640da400f957238fc00781830222017c73d87dd00b5003e0008007001600fc2ed82e901cd00360038001007e002c2ed8013003220dc10740058002001c01f800b15620b6405785db042a0b14014807904ba193c007802d0ee61ddc00287850f061a1c09140058002001c01f800b0bb60b6410a82c5015e09746f5817d00122ac403c89cf0052060c3748c5105960bd41758d631a4a33ac0d38c650642270449b801719ae02243cb800d0fba38f41af800512d619bc11a8dff079a0d840ad82a8801b001c000803f0016176c16c8215058a003c6f58d63001234940be8ceb034e319419089c1126e02243cb80a70d92003407180f9157a2ac403c89cf0052060c02f80d71cf6004c75d8ecd0fe2067412081d6801f0004003800b015e00fc2ed82d9042a0b1412e800d156201e44e7802903061ba4327830501c603e455e805f0b8a3aec00380011c7e2ae401f800b0bb60b6410a82c501ae002473d80131ac634940be8ceb034e319419089c1126e3b342df8011011202443ee805a801b000400382d90016176c10a8ab100521842005c0071562003455c80ff00160b640dc85c5136a003c0038001007e003455c800b05b2032408b400f801e2ac400a89ce801f2acc0ab804100c2013405c80e5012a17ac30485c30ea20ba40078357008e0144096820b00da01c420d40158002001c01f8ab10c76085416c800d157203fc00782cd05ea064c00584c50d8604940dc89b50b8a16fc00a8181001a062c55c40158002001c55e801d02c2146c10b846f002a1434027820f003e04aa00ac001000e146c045846f05b214fc2fe827b068e1d840c480c50999003e00582e9098900360058ab1001e0ba400684c5139d003600085bf000e003c00582e9001a2af455889cf09e6223c03f86e90c7604b42f9844f022a03fc08f818501aa035c04d82d913de) (ReplayFast.packedGroup 0 0x55d8001000e00fc00585db01ce001c00280030016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x44000009000008080000000000000000880048020000820040040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x44000009000008080000000000000000880048020000820040040000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x44000009000008080000000000000000880048020000820040040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 42, 53, 59, 77, 87, 90, 103, 107, 175, 183, 204, 207, 230, 234] 0x44000009000008080000000000000000880048020000820040040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j6.mp hpred)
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
