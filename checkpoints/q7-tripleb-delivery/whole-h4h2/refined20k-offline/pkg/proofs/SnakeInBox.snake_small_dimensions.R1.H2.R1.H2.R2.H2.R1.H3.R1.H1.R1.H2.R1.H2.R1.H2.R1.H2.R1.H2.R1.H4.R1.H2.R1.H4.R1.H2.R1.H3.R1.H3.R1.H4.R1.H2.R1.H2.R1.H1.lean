import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1518f2)) (leaf 0x17a2e45a835)) (.fork (leaf 0xc21642a849) (leaf 0x20238440861))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1f23646a859)) (.fork (leaf 0x14224447889) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfe1bc35867) (leaf 0x124898))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ca19431825) (leaf 0xb8569236))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1da3ac6586b)) (.fork (leaf 0x13a26c4681d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c2344668c9)) (.fork (leaf 0x1ee1dc33857) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb615429813) (leaf 0x5702e)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2b5)) (leaf 0x1822e45b839)) (.fork (leaf 0xc217c2d81f) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x16e27c4c897) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1be3446788f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1762bc568ab) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x11e23445883) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1822c457891) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 56 1 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(start h 2 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x181efc2a8)) (leaf 0x16e2cc4b837)) (.fork (leaf 0xc21742d81d) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1a626c49883) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1da3346288d)) (.fork (leaf 0x1021c437831) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1ce19c31847) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e634c49853)) (.fork (leaf 0x2022043f879) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x15222414809)) (.fork (leaf 0x1de2bc5382f) (leaf 0x15d6b3564)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1762cc5583b)) (.fork (leaf 0xce19431823) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b22844c889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xea1942a835) (leaf 0x1298a2))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ce35c648c7)) (.fork (leaf 0xda1ac3282d) (leaf 0x122894))) (.fork (.fork (leaf 0xca15422843) (leaf 0x114a27)) (.fork (leaf 0x1c22844e899) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19a2b44888d) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xea1cc1a833)) (.fork (leaf 0x1762d4598a3) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 59 7 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 105 [121, 73, 41] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17aeee2a4)) (leaf 0x1ee2e45b8b3)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1a22c448889) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d633c6588b)) (.fork (leaf 0xde19c2782f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1131a5) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1822fc5789f)) (.fork (leaf 0xda19422825) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f63ac5586b)) (.fork (leaf 0x17a2844e81d) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ae35469893)) (.fork (leaf 0x104a07) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17e2c4578a7) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x17a2ec598ab)) (.fork (leaf 0x10aa13) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1d239c638a7)) (.fork (leaf 0x13225c4a889) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1de33c6584f)) (.fork (leaf 0xea1cc32835) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1d62b45588b) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d61ac3182b) (leaf 0x121812))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1de3ac678af)) (.fork (leaf 0x1822844f89d) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x1b235c63857)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822c456831) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 57 7 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 93 [94, 89, 85] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1887092ac)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1ba1742d81d) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1e61cc31853) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1622a452889) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x18e31461883)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1be2844f897) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1aa34c4a855)) (.fork (leaf 0x18624c41803) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xea1541a815)) (.fork (leaf 0x1622bc568a9) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xd619c31823) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1762744d88b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1dc39857) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xe214426811) (leaf 0x2023fc778df)) (.fork (leaf 0x1622b45288d) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b232463889)) (.fork (leaf 0xda1942682d) (leaf 0x123896))) (.fork (.fork (leaf 0x109145) (leaf 0x1ea3cc69873)) (.fork (leaf 0x15629c51883) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f23646b899)) (.fork (leaf 0x19e27c4888f) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xba16c2684b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 61 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1776e75cc)) (leaf 0x1ea2d44a835)) (.fork (leaf 0xba16c2581b) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1c23746689d)) (.fork (leaf 0x16224446889) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x19e3346584b)) (.fork (leaf 0xfe1bc3582f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1141bd)) (.fork (leaf 0x1ca1a432845) (leaf 0xba56d236))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1de3ac6586b)) (.fork (leaf 0x17a2844e895) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e234466891)) (.fork (leaf 0x1021e434839) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x2102202402803004)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x2bd)) (leaf 0x1722dc4c839)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1d439865) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1762b4558a3) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0xca58d240))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1de3ac738af)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19623c45883) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x7a0d416825)) (.fork (leaf 0x1e22c457831) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 56 7 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(bitC h 29 1 3 (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(start h 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1857032aa)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xfa1742d84d) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023846f8a1)) (.fork (leaf 0x16a2644a893) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1e61dc3a873) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x15229c52889) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2023045e8b1)) (.fork (leaf 0x1ce1bc33847) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ba35469895)) (.fork (leaf 0x12622c41803) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xda1341680d)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f62ec5583b)) (.fork (leaf 0xe619431843) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1d239c72869)) (.fork (leaf 0x13e2744d88b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf21dc39837) (leaf 0xeadce252))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622b45582d) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe21b43282d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227448821) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1b235c6a899)) (.fork (leaf 0x19a2b44680d) (leaf 0x105603262))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xba15426845)) (.fork (leaf 0x1e62d459893) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 60 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17e6f52a6)) (leaf 0x1ee2e45b897)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1c237c6789f)) (.fork (leaf 0x1a625449883) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1da344668c5)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x17a2744a81d) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e635469853)) (.fork (leaf 0x1021fc3b85f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x14620c11803)) (.fork (leaf 0x17e2bc5582f) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f62f45d83b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1422644a889) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1de37c6784f)) (.fork (leaf 0xf21d432835) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ae324638c3)) (.fork (leaf 0xe21b43584d) (leaf 0xce595242))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1de39c6786f)) (.fork (leaf 0x1c22844f899) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ae34c63857)) (.fork (leaf 0x13a2344580d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 58 7 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x18bf102ae)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be344678c7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1d22c454889) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1a631c61883)) (.fork (leaf 0xd219c32829) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x10613f) (leaf 0x1da394668ad)) (.fork (leaf 0x1be27c4d897) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ba35462855)) (.fork (leaf 0x19224444809) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1622bc56831) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xe61ac31823) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1de3b47586b)) (.fork (leaf 0x1422744d895) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1a233c64851)) (.fork (leaf 0xee1cc2b837) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x85)) (.fork (leaf 0x17a2b45282d) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1d232462889)) (.fork (leaf 0xe21bc3584f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1f63dc79873)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1c23646a859)) (.fork (leaf 0x19e2bc4788b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xba16c2a853)) (.fork (leaf 0x1e62ec59893) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 62 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x176ee65ca)) (leaf 0x1722d44a835)) (.fork (leaf 0xf21642a819) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1a224447889) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1d633c668cb)) (.fork (leaf 0xde1ac3382f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1f63cc59873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x17a2b44e83d)) (.fork (leaf 0xda1a432825) (leaf 0xb956b236))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f63bc758ab)) (.fork (leaf 0x17a2744d81d) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1a233464851)) (.fork (leaf 0x1021e43b875) (leaf 0xf15db256))) (.fork (.fork (leaf 0xe615429843) (leaf 0x6d05a)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2b9)) (leaf 0x1722dc54839)) (.fork (leaf 0xfe17c2d857) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1de3446788f)) (.fork (leaf 0xf21d439855) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1aa334628c3)) (.fork (leaf 0x1d61b43584b) (leaf 0x120890))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x15623445883) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1422741081d)) (.fork (leaf 0x1e22c457891) (leaf 0x1646c1298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 56 6 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(filled h 44 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(start h 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1558fa)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xfa1742d855) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x2023846f8d9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1da3746684d)) (.fork (leaf 0x1021c436831) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2023045f8bd)) (.fork (leaf 0xee1bc33827) (leaf 0x11e88c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b2354698c5)) (.fork (leaf 0x2022043f841) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f62ec5983b)) (.fork (leaf 0xd619431843) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1d239c728c9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf21dc39867) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f63cc758bb)) (.fork (leaf 0x17a2c4568ab) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ce33c638c3)) (.fork (leaf 0xfa1b43582d) (leaf 0xd159b244))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1822844e891) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15a2744680d) (leaf 0x131832))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1538f6)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ba3344e85d)) (.fork (leaf 0x12e25449883) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x19a32c6288d)) (.fork (leaf 0xfe1bc2782f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1ca1d432845) (leaf 0x11d80a))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13a2544681d) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e6354698c3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x11620c05803)) (.fork (leaf 0x1de2fc588af) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1021842f859) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1722644b889) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1be33c6384f)) (.fork (leaf 0x1ea1d439835) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x2023e4748b9)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ca33462845)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xcd593242))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x14227c4e821) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1b235c4b857)) (.fork (leaf 0x15a2744688b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x620bc1682b)) (.fork (leaf 0x1622b448831) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x15787e)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xfa1742a81d) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1d2394628a5)) (.fork (leaf 0x1aa2744c895) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1a233c6588f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1d22a452889) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1a631461883)) (.fork (leaf 0xf21a433865) (leaf 0x11f88e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ba3646a895)) (.fork (leaf 0x13224444809) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x13e25c0f817)) (.fork (leaf 0x1622bc56891) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17a2ec5689d)) (.fork (leaf 0xe619c31823) (leaf 0xb5563234))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f23a472869)) (.fork (leaf 0x17627c4d88b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1c2344678c9)) (.fork (leaf 0xee1cc33857) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x2023fc60881)) (.fork (leaf 0x1da2f4588ad) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1a232462889)) (.fork (leaf 0x1da1b42682d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1662ac51883) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1c23646a8c9)) (.fork (leaf 0x15e27c4788b) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62dc59833) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1528f4)) (leaf 0x1722dc598a7)) (.fork (leaf 0xb614c2581b) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1ba3546689d)) (.fork (leaf 0x16228448889) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1d63346588b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12581a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ca2b452825) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1822fc5d89f)) (.fork (leaf 0xea1b432825) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1422744681d) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ae354698c3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x2402803004003004)) (.fork (leaf 0x1622bc558a7) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x63e)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1be17c2d84f) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1de3a473867)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be33c6584f)) (.fork (leaf 0xfa1d439835) (leaf 0x1288a0))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1762b45588b) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ca334648c5)) (.fork (leaf 0xd618c2582b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x14227c4e899) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1be3646b857)) (.fork (leaf 0x19626c45883) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x15a29416825)) (.fork (leaf 0x1622b454831) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(finish h)⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x15687c)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1ba1742d84d) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x2023846c8a1)) (.fork (leaf 0x16a2744a893) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xee1cc31833) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1722a453889) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2023045c8a1)) (.fork (leaf 0x1ce1dc33827) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x14227c4d897) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1aa34c62895)) (.fork (leaf 0x18622c41803) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x7a0d40e815)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xe61ac33863) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13e2744d81b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1c2344678cd)) (.fork (leaf 0xf21dc2b837) (leaf 0x12a824))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x17a2b45582d) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x19231c62889)) (.fork (leaf 0xfa1b43284d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1f63d4798b3)) (.fork (leaf 0x15629451883) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c23646b899)) (.fork (leaf 0x19e2444788b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xbe15c27847)) (.fork (leaf 0x1762dc59893) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(pinD h 61 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1548f8)) (leaf 0x16e2cc53897)) (.fork (leaf 0xc21742d855) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1be35c6789f)) (.fork (leaf 0x1a625c49883) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ba3446684d)) (.fork (leaf 0x10c16f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ce1bc33863) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e635c69893)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x12222408809)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15ceb2294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2ec5583b)) (.fork (leaf 0xe619c32863) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b22644a889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1d432855) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfa1b435865) (leaf 0xcf597242))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1c22844f891) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ee37c6b857)) (.fork (leaf 0x15a2744888d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1622bc1882f)) (.fork (leaf 0x16e2d459893) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x18ff1862e)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xc217c2d857) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13e2644b893) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1a233c6384f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe21a433849) (leaf 0xc758730c))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19226444809) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1822f45689d)) (.fork (leaf 0x1ca1d432863) (leaf 0x11b806))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f63b4758ab)) (.fork (leaf 0x17a2744d895) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e234467891)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12b826))) (.fork (.fork (leaf 0xb615429843) (leaf 0x87)) (.fork (leaf 0x1da2b44682d) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1d234464889)) (.fork (leaf 0xe21bc3382f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1b235464859)) (.fork (leaf 0x19e27c4780f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xbe16c2b853)) (.fork (leaf 0x17a2d4598a5) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 63 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x176ee62a2)) (leaf 0x1722d452835)) (.fork (leaf 0xf21642a849) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1b23544c859)) (.fork (leaf 0x16224447889) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x19e334658c3)) (.fork (leaf 0xde1ac3384f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fa2f45689d)) (.fork (leaf 0xea1b434865) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e2344668c9)) (.fork (leaf 0x106a0b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x6a054)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x155ea4290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x2b7)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ae27c4c897) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be3446784f)) (.fork (leaf 0xf21d439865) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15e2b45588b) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ca324628c3)) (.fork (leaf 0x1d61b435863) (leaf 0x120810))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1e23bc678af)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x13623445883) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1822c457831) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 56 6 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x15587a)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xba16c2a84d) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1a62cc49883) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x19a3144684d)) (.fork (leaf 0x1021c436851) (leaf 0x12681c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1ce19c31827) (leaf 0x11e80c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x2022043f861) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x19222424809)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1f62ec5989b)) (.fork (leaf 0xe61ac32863) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b22e44c889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ea1d432835) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1622b4558a5) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfa1b43584d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x2023c4748b1)) (.fork (leaf 0x1422744c821) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1762d459893) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x153876)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fa3746689d)) (.fork (leaf 0x340580a012223846010) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ba334658c5)) (.fork (leaf 0x1de1bc3382f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1ca1b432845) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1d632c5586b)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ae35469853)) (.fork (leaf 0x1021f43685d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1de2c4578a7) (leaf 0x159eac556)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1f62f45d8b3)) (.fork (leaf 0x1021842f85d) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1d239c63867)) (.fork (leaf 0x1422644b889) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x19e32c4784f)) (.fork (leaf 0xea1cc2a835) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1762bc558a3) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1aa33462845)) (.fork (leaf 0x1d61ac2582b) (leaf 0x121892))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1c22844f89d) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ee3646b857)) (.fork (leaf 0x13a2444688b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xde19c17827)) (.fork (leaf 0x1e22c456891) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x188f0a2ac)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xfa1742a84d) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x16a2744c895) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1e61cc31833) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x10114b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1722a452889) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x19631461883)) (.fork (leaf 0xe21a433865) (leaf 0x11f80e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1be2844f88f) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x18628c41803) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xbe15c0f817)) (.fork (leaf 0x1822c4578ad) (leaf 0x160eba572)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xe619c31843) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f23a4728a9)) (.fork (leaf 0x17627c4d893) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1a233c66851)) (.fork (leaf 0xfe1dc39837) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1622b45282d) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d232463889)) (.fork (leaf 0xfa1b42682d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16629c51883) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1b235c4c859)) (.fork (leaf 0x19e2bc4888f) (leaf 0x107607262))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xbe16c2784b)) (.fork (leaf 0x1e62dc59893) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 61 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x152874)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xbe16c2581b) (leaf 0x1d239434865))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1a224446889) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1d6334658c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xea1b432845) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1de3ac5586b)) (.fork (leaf 0x17a2844e88d) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1a233448851)) (.fork (leaf 0x1021e42c839) (leaf 0x12c828))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x610a212422843084)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x2bf)) (leaf 0x1f22e45b839)) (.fork (leaf 0xbe16c2781f) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x19e32c6384f)) (.fork (leaf 0xfa1d439855) (leaf 0x128820))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1d62b4558a3) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d61bc3582b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1b235c69857)) (.fork (leaf 0x15626c45883) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xda19416825)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 57 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(start h 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x185703604)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xba16c2681d) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x2023846c8d1)) (.fork (leaf 0x1aa2644a893) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1e61d439863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1622a453889) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x2023045c8b1)) (.fork (leaf 0x1ce1bc33827) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba35469855)) (.fork (leaf 0x14622c41803) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xde13c1780f)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xe619431823) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x17627c4e89b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1a233c668c9)) (.fork (leaf 0xf21dc33857) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023fc7d8df)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ce33c63847)) (.fork (leaf 0xe21b42682d) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1f63d4798d3)) (.fork (leaf 0x14e29451883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1b235c6a859)) (.fork (leaf 0x13e2444788b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xea1942a845)) (.fork (leaf 0x1762dc598a3) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(prev h 60 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x154878)) (leaf 0x17e2dc598a7)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x16625c49883) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1ba3446688d)) (.fork (leaf 0x108a0f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ce1a433863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x17a2744681d) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021fc3783f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x18620c21803)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17e2ec5983b)) (.fork (leaf 0xd619c32863) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x104139) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1722644a889) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1de33c4784f)) (.fork (leaf 0xf21d42a835) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ce324638c3)) (.fork (leaf 0xe21b43582d) (leaf 0xced96242))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1de39c5786f)) (.fork (leaf 0x1822844f891) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1be35c63857)) (.fork (leaf 0x19a2b44688b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1622b41882d)) (.fork (leaf 0x16e2d4598a3) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x18c7112ae)) (leaf 0x1722dc5a839)) (.fork (leaf 0x10615d) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ea39462865)) (.fork (leaf 0x1aa2744a815) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1a233c6388f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1d22e454889) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1a632c61883)) (.fork (leaf 0x1d21a433865) (leaf 0xc758723e))) (.fork (.fork (leaf 0x10813f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x17e27c4d88f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1aa3144a855)) (.fork (leaf 0x15226444809) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xba16c0e81b)) (.fork (leaf 0x1822c4578a9) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1822f45a89d)) (.fork (leaf 0x1ca1b432863) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1ba2844e89b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1c234467891)) (.fork (leaf 0xfe1dc33857) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xae15429813) (leaf 0x7)) (.fork (leaf 0x1da2f45682d) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b234464889)) (.fork (leaf 0xe21bc3582f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x16a2a4528a3) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1f23646a8c9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x10960b264))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xea1cc2a853)) (.fork (leaf 0x1722d459835) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 62 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1776e72a2)) (leaf 0x17a2d452835)) (.fork (leaf 0xbe1742d81b) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1c23746a89d)) (.fork (leaf 0x14224446889) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x19e3346588b)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1e634c59873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3783f0600bd1742d05603c)) (.fork (leaf 0x1ca1b434865) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1ba2744d81d) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1c234466891)) (.fork (leaf 0x1021e43b859) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xe615429813) (leaf 0x79072)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2bb)) (leaf 0x1f22e45b899)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16e27c4b893) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1a233c4784f)) (.fork (leaf 0xf21d439835) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x15e2b45582b) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d61bc35863) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1de3ac738cf)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x15623c45883) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x14227c1081f)) (.fork (leaf 0x1622bc48831) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 56 7 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 45 [46, 47, 13] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 94 [93, 96, 90, 86, 126, 30] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(start h 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x184f022aa)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xba16c2a81d) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x2023846f8d1)) (.fork (leaf 0x13a2644a893) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ce2dc53827) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2023045e8b9)) (.fork (leaf 0x1ce1dc37867) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b235469855)) (.fork (leaf 0x20220438861) (leaf 0x12e82c))) (.fork (.fork (leaf 0xba15422815) (leaf 0x13a2340e80d)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1762ac4d83b)) (.fork (leaf 0xd619431823) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1d239c728a9)) (.fork (leaf 0x13e2744d893) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf21dc39857) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1622b45588d) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ce35c638c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1c22844e891) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19a2744680d) (leaf 0x1318b2))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x20230440841)) (.fork (leaf 0x1e62d4598a3) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 60 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17def42a6)) (leaf 0x1722dc53897)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16625449883) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ba344668c5)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1ca19422825) (leaf 0x11d88a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ba2f44e895) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e635469893)) (.fork (leaf 0x1021fc3b86f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x12620c09803)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1021842e859) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b22644b889) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x19e31c4784f)) (.fork (leaf 0xf21d432855) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762bc5588b) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x19e324638c3)) (.fork (leaf 0xe21b435865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1de39c678af)) (.fork (leaf 0x1822844f899) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be35c69857)) (.fork (leaf 0x19a2744688b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1e22c456831) (leaf 0x1686c9590)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 58 6 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1578fe)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1d239462865)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1a233c6584f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12781e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1722c454889) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x19631c61883)) (.fork (leaf 0xd219c32849) (leaf 0xc658523e))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17e27c4d897) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1b235462895)) (.fork (leaf 0x15224444809) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xee15c1b817)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17a2ec5683d)) (.fork (leaf 0xe61ac31843) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1d239464869)) (.fork (leaf 0x17627c4d81b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e2344678c9)) (.fork (leaf 0xee1cc33837) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xae15429843) (leaf 0x5)) (.fork (leaf 0x17a2c45682d) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b232462889)) (.fork (leaf 0xe21bc35867) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f63dc798b3)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1c23646a899)) (.fork (leaf 0x19e27c4788b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xb215c2a853)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17a6ed2a4)) (leaf 0x1722dc59897)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1ba3546685d)) (.fork (leaf 0x1a228448889) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1d633c658c3)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12589a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1ca1d436865) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1ba2f45089d) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x102a03) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x640a813024043084)) (.fork (leaf 0x1622bc5582f) (leaf 0x1596ab292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1822e45a899)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x16e27c4b817) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1de33c6588f)) (.fork (leaf 0xea1cc32855) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d61ac3184b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1fe3bc758af)) (.fork (leaf 0x14227c4e891) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1962ac45883) (leaf 0x130830))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xea1941a825)) (.fork (leaf 0x1822c456891) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 57 6 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1568fc)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xfa1742d81d) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1aa2744a893) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1e61dc39863) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1d22a453889) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ce19c23827) (leaf 0xc4581300))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x14227c4b88f) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1aa34c62855)) (.fork (leaf 0x14624c41803) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x13a2540e815)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1822f45d89d)) (.fork (leaf 0xd619c31843) (leaf 0x11a804))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1762744d893) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e2344678cd)) (.fork (leaf 0xfe1dc39867) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023fc7b8df)) (.fork (leaf 0x17a2c4568a5) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1a232463889)) (.fork (leaf 0xfa1b43282d) (leaf 0x123816))) (.fork (.fork (leaf 0x105145) (leaf 0x1f63d479873)) (.fork (leaf 0x16629451883) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1b235c64859)) (.fork (leaf 0x15e27c4888f) (leaf 0x106605262))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xee19c2b847)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(pinD h 61 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1816fb2a8)) (leaf 0x1ee2dc59897)) (.fork (leaf 0xc21742d84d) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16626c49883) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ba3346284d)) (.fork (leaf 0x1021c43786d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1ce1dc33863) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e635c69853)) (.fork (leaf 0x2022043f87d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1322240c809)) (.fork (leaf 0x15e29c4782f) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xce19431843) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1722844c889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfa1d42a835) (leaf 0x129822))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ce33c648c7)) (.fork (leaf 0xda1ac3284d) (leaf 0x122814))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1de33c5786f)) (.fork (leaf 0x1822844e899) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ae31c4b857)) (.fork (leaf 0x19a2744888d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 59 6 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2b3)) (leaf 0x1822e45b899)) (.fork (leaf 0xc217c2d84f) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ae2644b893) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1de37c688cf)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x15e2b4558a3) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x19a324628c3)) (.fork (leaf 0xf21a433849) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1e23bc758af)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1922a444809) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1622bc54831) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ca19431845) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63b47586b)) (.fork (leaf 0x17a2744d88d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1a233c48851)) (.fork (leaf 0xee19c2b837) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x5602c)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d236464889)) (.fork (leaf 0xe21bc2782f) (leaf 0x124818))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1f23646a899)) (.fork (leaf 0x12223c46889) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xee1cc2b853)) (.fork (leaf 0x16a2cc52895) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(start h 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1afc61586c085db2cec5c942eb8fe61fc40b142d581aa1e02169c99b02c506860d08b8085a325b44b78b92859f1a84615869e859b257c62b895c859723445908a3e85931fbc163cb3f10490b0e0c8858c85831fbc15b42bf96fe21d43a782bd96fe178c557878085770c5c188815c85732e040968505032d0a76190829c856f2d0441242b382e61bfc3a586f685630fb41f481648337066c5c042ab92c2314c4b242a992e225ac0b342a58bc225c449642a188ba150214fc9e513d2059a14ec31b02b90a564c6899102c50a4e1c9839102b90a3e5c189bf023e270a142c36706d2059213fd03d209908161028e8084fb081473f4279840a39f213bc2051cf509d61028e78835b06b46cb4273835a3652135c1ad1b2509a60d68d9084c706b46c741c983923622130c1c91b0d09760e48d8484b707246c14259839236020e5c1cb1ad5094e0e58d68849f072c6b3424983963592121c1cb1ac508ee0058d5a8473075c684423783ae341a11ac1d71a0908be0eb8d02845b026467341cd839a335a115c1cd19a9073e0e78cc883db073c66341bf997207b40df8caa845307b4653422796f21c3a044cb77011101865bd8060844b10b45c2421b967a08564748a5484270e340ae420d8db61b745c9420b919a299448042099d2623ac74a42059cea000473b4203906620d441b883902ce261c4c48b92832f065c5c041f796fe1e1c60a878483eb2b1c52e41d199be3384043c63b010e2e0a0e5cd5f02e635820e4cd7d0e4e35fa0e0cd6d179a35ba0decd991b3606be0b08b80835b362c0c38d8c81bf35346a58bc51a45026e06f8d368017002c6a38d37032a002c0e281d71a8e026c67c8d091a36002c0eb80991a8e026c6a48d2f1a62348c68b8d0703ea33da0cacbc31a1d026e69b8cef176a33c2005c1f70136075c68581c519fa074467681cd19ba06bc0d681bd038207240ca800b20964124636400b801631ea0cac195191107260e48c928383070465041bd837a32c20d6c1ad198106be0e58cce8137075c0e28099039a073c68f8d211a1e342467c8cfb19e233a466b8cc9040606fc0d78ca91956329464c809b192d080e65c86b5196907de0eb81c5013234cc69a8d2303de346c6848cfb03eb339c66f8baf19c107be6918bbd1a1d07b60f68c9502d2325a0f6c1af1931075e67f81851a01071604c81d119d502660eb81ed038a06fc0d78cbb197a32d46548cab194a326404c8c9683db073c66541d7839a33620e8c1d1039e072c66641d1839a336a0e7ccc3000633120e6ccd102e2334a0e5c1ad038a32fa0d6c1bd035a32ba0dec1c1037a327a0e0c1c9038232420e4c1c9039641248238c6a8397002c63c41c9832a321a0e2c1ad037e32b20d6c1bd035a32720dec1c1037a323a0e0c1c1038a411c8228c68838b002c63b41c1832a32120dfc1ad035e326a0d6c1bd035a32320dec1bd037e41148218c66837f002c63a41bd832a320a0d7c1ad191606bc0de9041207e318a0dec00b18e106be0ca8c7e835b06b40d79043208231920d7c00b18e506b6640819596f631f2005cb7718dd00260048c130015064e0048c11001506460048c0f001506360048c0d0015062e0048c010015001e0048be7001500160028ba3000d061e0028ba1000d06160028b9f000d000e0028b9d000d00060008b9b000505ce0008b99000505c60008b97000505a60008b950005059e5be8b79171d05965bd8b771719058e5bc8b7d171505765bb8b7b171105560058b750011051e5b8800a827f2dac005413d96aa002a09dcb53001504e6571800a826f289c005413591fe001a099c8fd000d04c647d8006825f23e4003411f91ee001a08dc8f5000d04664798006822723bc003410b91da001a080c8bb000503f645c800281f722d400140f99162000a07bc8ab001503d6454800a81e7229c00540f18e76001a077c739000d03b639b800681d71cd400340e98e62001a072c72f000d038e396800681c31cac00340dd8e52001a06dc6f100050366377800281af1bb400140d58dd6000a069c65f000d032632e8006818f196400340c58caa001a061c653000d02fe3288006817b188400140bb8c3a000a05cc611000d02d630780068163183400340af8c16001a056c609000d02ae30280068153180c00340a78c02001a052c5ff000d028e2e780028143172c001409f8b8e000a04ec5c50005026e2e18002813317040014097800e16fc0024095800e16f40024093800e16ec002408f800e16e4002408b800e16dc0024085800e16d40024081800616cc000407f800616c4000407b800616bc0004079800616b40004077800616ac0004075800616a400040738012169c00540718a4a0022037c523001101b6186800480d70c2c0024069860e0012033c2d500010196169800080bb0b44000405b859e000202bc2cd00010156163800080930b040044043827a0012020c13b000900f609c8004807704dc0024039826a001201bc133000900d607c8000806703d4000403181e20002017c0ef000100b60568004805702a40024029814e0012013c0a30009009603480048047019c002402180ca001200fc02f000100760028023000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080170005004600080130005003e000801100050036000800f0005) (q (ReplayFast.packedGroup 6 0x10c60b88488848b091408784370861103e0b4848a870f05cc1c3440394c2298c207840285e305cc0ac812901fd002600482f087cb19bc1f2450782e20d021a1c00906850c0e5528abb153107d6180830303e9082e002820a89c7141c00484490b3912e61f18bb307b905ee3518c230d510506214819309c61652092c187097204940d18111028105e65bf8179179205ea16ac2d516fd001e00388ae87670ecc5c145ad800222f22d5c18d15c916a60c88b568b4f064c2ca441988322e122d2c1850cc9168e4e08b8285af000416b45a18006184a2cfc17301fd0ec61d88b82876b0ed45c143b7876e2e0a1ddc3bb17050ee61dc8b828b37061c39e419d833a2e02293c18d0a4d06660cc8b8082ff05fc5bf459982f22dfa0bac17516fd05f60be8b7e8b2f05cc37b42c5800e0b122c9c78516fd16363bf8b7e8b171e1c5bf45738f022dfa127c19316d108d60048b72839f05c431241958012167205bc24f016e35546a586d51a9902de2b982351a6e065411a8d370ae602dc0e78d291a2208bc28c81d1045607b429b822919462e9c65241959a46349c0ca81ce816f02dc68741b387be0ac41f583e7036606dc5c8417782ee2dfa195c325065605722c4cb3f0fde115a2c3c8730c721a921a9c5e306a502260438088877b0dd415883bc8b0b119c0ae45378a6e32da11ac2351a7d148e29190108b07148c8074573846a35020e8c1d119c5146628c8cf28adf2aec54d456d9fd62b2c7f6436b9dca0dac77345659c3e20ec71045639e6e27ac79c45599c3e210471045559cb6228472c453f9c5a387c5f28e208a7b3b944b98ee6897f2e145dd8418806300041bb84be805f00c401781968a772aac252453997060dd421183ba897b0aa425e8166833f067c5c0444d963e2c645c9443f970a107421f84188477054c143827a846f193415b422d8a16052426a41ef8e961d440b141d783e607c40ae41cb889611340e4c64d0d7d07163af876102c507060b485d0822f045c3868b7e835b2414554893081371c7441a882881330fac1f38b908017070429c81ad039207346bd81cb046e08b40058099038a075c6ad8d4b1aba07bc04d8d0f1a9a19e4670409b99ce33ec04d8d0f1a9a1ab4678409b9a1233dc6838d1d1a5e026c6a1422d845a345c11d80df1a5508de11d80df046e34bc6a2800b1ab914e60de8da4838336e46db85391b4e07046d44539839a35dc130827304a706f46d141cd84a614e411a8d45039a08dc69845399ab208d469f8d371aae35345e38d4a846b07346968d2b03de073e0df8d12839b06fc1168d18837f08d429c853b039a073c29b81be8a77074467245398a3233d229bccb30bfa32d229ace67000e39a2299cea1000a3a8a298ceaf12123ac2296cf7114463dca292cfe115623f8a291d00d164a402a290d02d032640ba11cd035001240da11bc22d1a3a08e428c81c519f108b611b852103a208b2290c51919ed147e09281a3033d147670f82571c411466677864f19e1145e6a58d4d0dd21b8c0b345139dbe3bcc77a8ee51dce3b645fa8ed0809b179c5bb804c8a1b2e0c1bb82dd077513fe2ea86a089eb059c269c18502c9133659187df161d12fe17e832505ad12f64658930897720dc41a82a8894f000418c84a6896f25f45c944af92ba259c2f8849102ce25dc5c944a98266059a248c9750921129e16f82d6894b2a6c62d8a96885b18cc40543ad885a108c1d686a4892325ec0b3448f95562a62246c13302362902245c6690baa1742244c9970c5e1892243c6670cd2058a242c90515522a62241c0b902cd12065218c4f1489116679b8f39070628045c144579612317c58742138712084a22acb3d1611114e3c18b7e81871b0c06184518d9e059a220cb21162110ee43b829b16fd10e626c84e31721089621582250d4d10de5d8821e886b2dfc0a48b7f021e068c0be4431848a043c110442f921e24440b14421896e12e40b2441b88f211dc0ae441789b613945c84415930a262c0b340c38d86030c35f4413937e2e0a208c54f08c61502207c6e50dce2e4a201ca6714c6298453281670dbe1b845c944019f8229a47e143f793fa280c0b343f197062c241bc8b83076e2c942a98b0e862315e418843e58c5e1a821ebc7d30f9e2e4a1e9c7d10fae2e4a01cc03902c90f3e1b08a5c879b15841d943cb908e2e4a1e2ca6b14da2e4a1d7c2d316110eb631a8b828757242c49443a79baa37aa125ce1f04963882163c71d058d0e86320882a872b1c8c1ca439d983a1b221cdc9c717050e66175882c85db2ccc1764397970206845e9819a872b2cfc1c9ca5718a6296a1c6c2d112550b5606d82d4870f1c0437b43859fea06347fb43839e6e0fbc79c437b96662cec168436d961a312458843699e123c7a0c5cf7f03163e021b3d01706cd0c2e185902086cf0c2c80f4335866a2e0a1b1ca6314c22e4a1b0cb3716622e4a1aec12f0266249a1a9c8750cd61a8a1a6cb81094612740ce434b967e1c7441380f114bd0d2659f871d14a90d0e5b08b3711362dca074cb7f0f0603a43c0433986722dfa1a0c6670c490ce607780eb0efd0cde3838166866b0edc5f583b886432e04285819a862f3f0425d8fc2862307642a0430f9252315c493430d93e22e4a185d01b03224072184c7f90fee058a169c99d05a50c1e341868f0d890bc65af8b7285df) (ReplayFast.packedGroup 6 0x23744b346f7919a24b2056c573015a162a37ac1ef152d1bce3088f970dda1bc67d38fb91f951bbe4748ac712cd1bb630c85c106161714129836704e512ce2598b908dd720dc0b346e9906e1692373c2af17211b963ea858c8dc724ac625892c8dc320dc41546df8552059c46681ac8d3320dc322882a816b177c4958699016a308435346dd947e03ac52344538bc224ac05c84528db72aa4365c8d1015f24a405789308d7b177c36786a68d732aa421546b78d9a190c36246b589c208b2359cb8311a22cbc20946ad8bc62ae449446ab8c92073a27cc4f909a91a7650685e30c7221fc350469b8e4e295234cc0b5015e1a8a34ac6cd0c661a92215c6570cc50eb621586cd07591a4e38e882c8d232af45518a9c8d1b2dfc2cc8bcb02fd1a2e5c182e707d20eea2e5c2a91086172a344c5d703811a1e0a7815c8d0b17740bd46838e9a1d240b145db8bb60702340c46108be057233fc1070cfb04a42cf467b820e050c2cf40d3818a034c36246798c6a1b34352466582ce0aa446f89668cc7291c52288cd0e12059a097ca45025e28fa330c8c70b59197e438865d8e9e21b232dc641106e19664178c351055195e5328a6702cd19565bf81a70ca701140bc465197620ee2325c553164a2c2a31ec74f15562a7a2c2c4650b0918ee16e82d68c6f0c0416b4631822205f2315c2e105ad18a60d181a705611896093859e8c4711d4239815c8c432dfc278811502eb05d45ea81768c3f068c0d381648c3b11ac30dc54f0a8114ee3a7853a865f0cb4197815c8b970b4441e82a88b7b238c2d640fd81fa29522ddcf451e8e0e0c7958f0d1e2d12467e284908b733e7c7db45b79f3e3ec213bcf911ece09da2dacf3d1ea116ce7898f2c8b633c4c79345af9dd63c022cec2091da916567608ed48a6b3b0476d45318a6a14c22c8ce251c71163e7128e3e8aab0dbc70745379bf6383a299cdfb1c29098e1318dea837b06f46e3452d9b5a371a292c1bd1b81148e6d68dc08a43146c2de8fb28a37148428d85bb1f2514862968fa08a37146c13b85b91ed1146e28c85b71ea5146628c85b51e7d146613a85b31e5109d613a85b11e2909d612d85af1e05096e11585551dd908ae10485331dad0826104822b04b609d4745420984123b0a115c4ff0456167472844ff89ea165471d44f586e614dc713437386de1494708436f86de14846fe436f84c614646f6426384b2098c6eb4259837a09646e141bd848606f46d7434186e625e44bf836f09e905c64ce862d02e21fa43248340896f2b8438840538a36014a031c59100c5013e2c7804e837f06fc2e541ed837e34ec0f684ff1aa5090e0df8243096e34f21c2c3850a45170e2e185228b8f0e142e346198b86171a30bcfbf1fa118567de8fd08c273efc7e746119f7a3f3a307cf991f5918367cc8faa8c173d7413e46099e6a3d2a303cf331e95181679a8f488c073ccc7a446019e123c822ffcf0b1e3d17ee7708ef68bf33b8c77b45f59dc63be22f9c26b1d99081672282048bdf391c10245eb9c3a38c22f4ce1b1c61174670e8e328b9f37cc703400b8016378a2e6c00b1bc1172e69d8242837f172c0df8d148b9734446944239a04a08e2139d02304710986812902884a7408c81440b7816e372a114c0b71b91002e05b800b1b9907361148db0816f172c129827304c202dc0e68d788b9708a46da45c9845236ca11cd02704710c2e80c830a8a47402429145c7a00e148a2c1d0050b0517168018582870b3f7c1c245c39fba0e12257cfdb095d17067ec84ae89233f5c24845bf9faa12422decf9d0a5b16ec7c7427d9ede09f213ccf6d04f1062e7b5818b0a5a3de20c5c18b1f0d16ee2dc85bb1eca14b47ba45bb83163e0a2dccf4f0b6f3cec2dacf250b673c442d8ceff0b5f3ba42aaced30a67082475f426b9d2209aa134ce8f04d10976746825c8a633a2412d420984ea14c42998e8704123a5a299c5331d4914c62988eb2840b395c10242499caa0922117ce53045d14d6727822a84eb167413a85351c9a155472e45358a6a39aa2cece370b2b388c29bce0d0a4b37e4290cde90a33374c131cdbf04b306f46d542439aa207b20dec4ff037a098c12c8d711a9e090a0dec1bd1b3913fe69c84b79a2234920e8cca503a109fe65181d0847309fc11c8521206508e611c903a84ff09fc25b8521206112de11c9038870b0e147f985251fd10e161c28ffc895f12bc7f885251fcd12be1c28ffa892312447f785251fc912461c28ff884fb09f42968f7c84fb062c7c5427984f214b47bd427983163e2213bc2770a5a3dda13bc18b1f0909ae135827704123a7a13bc5331d5909ae2988eba84d309a413582091d3909ae2998eaa84d314c475c425d84ba09a41048e9a84d314cc754425d8a623ada12dc25b04ba082474c425d8a663a9a12dc5311d690816102825b0aaa399212dc5351ce5092613e82490aaa398a124c5351ce108be13c822f0aaa3982117c5351cdd08ae13b822b0aaa397a115c5351cd908a6114826b016e35d412e4229837a36820f6c1ed04d2096c1248d7283db06f46cf41d1845e14640e8822b03da08a429b448b906620dc41c8835095e237c0b385f112c2124425b428d83de10bc0b185f709150a261448287051a13fc5bf40ff82e6056c09380fe89130a1c08a821e8327064c5ac8b68886f05cc230810901fd))) (q (ReplayFast.packedGroup 6 0x2dfc0bf8ba902f90856563821482a305340a8815c91270864014821e9123382c2b28e131c511f0e5bf85e30f8521de066832e8de319c4378451f8a3e2e020c0c1a7030121c61bf886b8aa6150229fce2f0a7e382c709486786f215e4208486585fa0ddc31541c78eae1cdc0b341c38386071c5c8486380b2059242fcf451f963d647dc827910b719c47d348538a16065a428cbe9076d213e22886c68cfb056c33e43df8fde2d0458943dd87be2fb41ee403982fa009401c484d9642210e5208c2d148d21063f78b3f162520f650186571077000c1fc81649073239c2d6452794d2149a419caaf153d1e5e55487968f331e640b1443b96fe10ec0838024905f020c1db48278a7a3bba27ccb3f1611135e26b84f88ca3283450a8b8306ea1062286c37705ba194428644518d9a1142411c6c3184a1b1a410c21900820872090c1030242167a40fc377060218ea036c06d02c9205633686a48e9b2dfc08a803f807e05440bb45db8cea1d342fb85da87632e0c1d88bf707651ea60c381668de728245098b928b4723543d985ac87372e0c1cd85a28adb15b43d48f8d1dea3c1c77786f28ddb15b437645c38ada170a290c7a91f1a074425a827f0a41146e3d48f8d04fe074425a851b1f61182e3d4860a84ef3e343d48276892315b424845bf8ada16fa408c27f1f1a1ea40e884b50a363eda0c5c7a90315172613f85c88a6312d4298420984fe12d40e882091db5097625a825c89eb09fc0e884f51c7d09a625a82688be712d42f9422984fe08a20e6c27f039906f60e8827f037902de13f80b684eb074425a827f04ea3c9a115c27f096a0744115459d83a209fc25a859c8aab09fc0e8855486e709fc0e8837284b7074413f84b504b63c02292c1d104fe149227fc27f03a213fa407c1d104fe13d471c426384fe0744131425984fe074412c424384fe074412140df84fe074406f436f84fe07441b78e148b9f002c2e746198ada18621c2c56d0709171e2b685c6895f15b425745c18ada1702307cf8d0c1d18367c6860c84f31ea413c427d8f523d7c13e480d9f1a3e52338cf8d1f2d19be337867102c5093e509824e8fff04ac2cf402582ee00940be45d99706058c3fe88c5082517562ea85d916fe13843ff480395422a9c5c9480182ce195c46f8a588fff054c0bb473191ca1cc23fec995132e058a3fdc5050252065a3facb3f07e72c84586429787e601ac0b2404796fe011c14b86208fdb2e0c1ba82b106690d0677283411dcd0fee70f82551c410fce1f983fb17211f9e18c831f02b91f8e6a686d51a951f863368d0e8ea72e0c78783830ea51f5e32b83928fa3195c52245cd8b9a058a3e4c15f0f8f0a9c13d47c5919e059a3e1c87f0ae51f060e8827f04c636f23dfcb81054e1ef6096819e8f770dac76c8ebd1d891ee66e787450fa22dfa3d3c30b0b8a0d9c3d347b7958e295447287b6837f22543f681be8f6f1ecc3dac1c515291ece481890702c51bd655786f48f6320dc32088288f5f241454c47ad88860dd41ec47a595522a722e6cb21119228fa005c27f0b9a1eb46dd87ab0f4a002a3d6c22900151eae3a28da684ff35b408b8d6e83a307442f3827e8f533d8c50a8f608f4f40ac11c47a5839a02da3d1c1530a07140c26a47a1822a05da05ecb85018102ee05e80bb0d7d18c60d186308f3f193c32683dc8f3b2cfc589479b917e236c2d646d98db2296a3ccc8c7147d1b06182844307c502c60b18723056502a605480b10d81029e36280a70d7d1e5e0b38663119a04cc498479596822c323c9c0870c720ee23c8cb410b020f8a3c7c6cf0bbe1af43c6cc210d451b8632086e08f131b443698b928f0f1b3432086c88737308c1cd4785810e18e419a478382ce17c406147818d9a1904362477f8886288c15487210cc91df628284d486e32cfc563871d06e2296a3bdc92f1262179c55881768a0f191c28347758e662aa436d87668ee721fc2f182ce8ee323a452f448d8be217dc0b381630e0612323b7c87b11020b420c9caad03251db617082fe823724ac08d892885ff0bfc16b476b8c9a0bba36cc11914a9150e2b385430a811b5e36c86d7172512fe22184be8def0aa437b81668de73c1478e8f2f0de51d9e1548167119a24c23b1cb3f0e311c6e38d89308aef15dc2a0437181e220b2004cb39001106de1b881b6862f3f2c7e683171f5e3ed23aec8c10b591d6e7da8fc68eb3373c0dc8dd08eaf387c4228e208eab36f429144ed89da15762ae85a68ea73c5c1d0cf2b1e8107b615484bb074106fe323882481bf06fc06f81ec8e930c7c18c872c86770cec19e81768e8f373c3e68dd08e8b373c0d58dd087ff3cdc1ff8f388e873e8c7da474184a609ca39fcdf71bfd1cf608a82188e7715442a0473983de1be239bce1f109238821fbcf3707ee3ce2004cacd00111cd61cd80c908251cce4688aa90db91cc646285ac8e5f0ca4191815c83d3079c0f4815c8e5b076c0ee815c8e57258462889628e5317c44b044b59d06235474244b3896a12ca392c8d114911be637c859681c72d04326823701c620aa390ca230be20aaa379c6090b76182c7ac860d04f21bca38fc64f07b11c36419870c8e3730644974719906a1a4a389c8d103591c462cb81628a1f0abc2878194836f06dc293470f82ce0a7c46e89e08e1b20e45c947059e5e3d1237dc2a902ce) (q (ReplayFast.packedGroup 6 0x16be4a785ae841327ac3f08951041113d63f089eb09e918064a7860086d3253c1b441bd8fc206f213ac94f0fc227ac4a882748b3b1f844f5859c8aab1f844f5855486e71f844f583728a4b1f8429244ff8fc227ac27f480f8fc227ac40742638fc227ac13142598fc2096206fc7e101bd0e9e4f583a686df27ac3f0836e8b9f27ac2e7400b93d6002c6f98e08861727d4185436793ea0d9a53dc94f1e0929c64f58df094db27ac6f74a6b929e3c1a48ccb8512322e4421e841894a32d945908840949f2d943fb87f9085e29360e28a9e8d4328342f386a08d6728343594a4b822a154424c4a3d91be199460e8962946b2254228839d0d8928c650e85f10df528be3918a54945b28742fb895c94572d24514c8e914b91bae41a86ea944f04242cf425b8cd6287435b8782845727ac4a787e1045616bc451825a8f4f27d42e387a6944b092c7054a1b81822e12505c117148128167158df70a6d280638188d293ff27ac3f08525074e1eac131424d849a2e422c7c58f045d27f608b867c93f72ac454b497f821a25fa32fc8950fb2197a227c44f032927de08a897e9147228c76849f5a0262d2c80a453f9c3214fa4f9cb65161d27c63528c170d51094612a825102c9052e0a58b8093df042431249eb9bca07846f3492f941a24ba4e7c579139d279e42d8fb893cb0ac41da468794ca291a0abc1570d0d17962c88530809717940258b7e93c716c42da484394ca210a4efc3e1176e0f8a07fc10d01fd277650a841893b71f8469b87e304b1090e3f082428b173804709858a93ab203476e49d3921624340b149d1810e08624e7c46307161cea4e6caa9148d090e3f18242938f19344f0492f8bae24ba4e2c29b10aa236a4e1c75f0b2d270652c8c5514b526fe08b8115147d246620f89188f530fe44fe87a8937b08bc7148e3c87b7010c0b243d987b22fdc1ed49b78ea622d24dac1d304f500ae1d9802b077504ae0958436845f2544117453192a214c2124c951049117be4a885ee840b2544102422b92a208aa2cec9510b39096e4a8825a93672c543c447a98f52059217ac2f505ad26a65638a9c9343161426f84d48c2f3ebc1358fb90c2e1bb44cfc4011f95152e2a585a69333251409780f102cd12c609684b0804f0f8c01383d88b0315d42c08b0e9327084c0ae832f0c6d1b6659f87230db126462f18b7e93170aac2f886648de328342f186a08bff3b1476f85130bea3c1c2ff8f1b0c063cbc45c8f450c2223b437886ec8e7f38b429f85650e7d261e15484bd0bc21b8a4c2c5510aea0e2c0ef854092ff158410c497d964a2c8c10c48ab9b9e1f546e8458b849638a2056c0ad1156162a2a6c54d0b4d25ee2008fc692f300140b34977853625d6450827a87372e0c4f2839a882b3b9420a8ee692cb1c8c2cb49618fbe1e724afc91b1611255e5c082a702be0ae24a9c901182a19e24a8ce4b0536392205bc0b71b7a37124a7cefd12363bea4a5cb2516420eda294cb250a522c3a4a4c1d508e21ffa010c02102fd0bde17b82d6928b29046268a448ceb2e040a481968ce719cc33a8162928306a40d28b90927f2a7461c8a949273075c234859e926f2e141ba8443122b2e141898914926b2284153882a8cbb2d9444a866b0cb924965b281c5112a248e335886c8ac73d047a185631e4616c2186c9ed0619245e383858a9037207440d46858d0a059a40dc71d1036245a48fc88f0da21b2248dc38f17090e6e467839a881f01e4207491988522e4248bc4510d9124562118418914f1ff445349018c6a1b3435347c59642195c3e8884d0e0e1f12237c46f08e2221247fcfc7095d23f650e876a881f07bc207443596fe0a1c21a48fb9c3e094471043b997060ee45d883ba91b72efc13d45eb964219c22e8c5eb0ba2387c7108e1717ca382a469cb23147d031e35180c70d41003e007801304260bf422183d88ce32c2c6238b108c1f0434178460d9a6e1f8406f460b8c16183a13ec27d0c1d097613e860c845f08bc12e42298452377205bc0b71bbd183e338860e84d719c47d4418b83163cf47ab426984d212d41358ece918709a4765480d84d23b220c5c18b101909e67ad8278910b0334469429b853622145bf48a98116230a3fdc8db1151168e04085a286570cac0ae858510c91db6191837d0ed918c63188b7e8e63240c39842e382b61fea16ec2dd05c62aa4498472188861c82446c66b111a1b44361481f933616f233fc1430cfd0c9622f83010c550bfe19282fe81630204058431b863611bc40f467d88e219f2004ca1b001113b621984ec894f117c1c48301094d1ee63dc8dd08a5b1724296440386c6100c43d86a491f32cf458848f7955e046a47ac8d1155224a2479c47102b923c62ef892e91df263c59e83f285ff11bc17f48ed9eb209e2473c4f30b4d238e1458281172123762f1892891b3263c59388d78fbe1e52469c0cf02b9230e32b87091481230638185968aef07ac2bb48bf8162058a234c46908d6057230ec61b0c3a11a40ae48bd8ba60702058c07b00ee1f6c05848bb91a21ab245cc60b0c1922de7a088b5901a3d540c548b39b9e0f4c6e841bb9b9e06ec6e848b1805600b410e48af8d4a305435348ad912a21b2455c0ef02cd22a646185ac914f23242d648a58156059a451cee517ea3b9a2dac5b504ed22763af8a94913324145588a9c912f) (ReplayFast.packedGroup 6 0x160e2df83678b060d9a01fcb8516fe2b9c278803f042610624e2c57913892bce1a88ebc94073b1c76c47a994061ea2576c37508312ba67778a7b1e2d2b9e5bf84f106a205da527cb21149d2b9646889cc95c72dfc1438145112d281654d8005038d16467058d231a6e2b643f1880f0b2215946fb456d9db215b242fce0114091bb642f86ec8e9b2dfc143874c807f00fc5bf4a059c1622447098a0495c33cac45b4adf96422c4a56ece3d045d2b6e1d38e011c2501b61f1802700d92b666918d370fc615523d3c8ed0c22216c7dc8fcb0b821e9a569c2fd05ad153614c854c938b11a439d499395622a7227fc4ff0a611b8e15486e2930f177c49548c191822b1c61f87a491832b1c242473591a22c8439a463d96ca18f240cc5b5095e16e47e345639e323cac2b188191e81229639188c08ce719cc0b185f7038120ce5b287838e9e20ca3aecb2712c116be4688aa9165e28fa2cec59d045616bc1b58ebc8b2b16542d74685885e28b20c7c18f0cd915261758506831f28340c7451b943a1934362418f831e2e12260c51b06ce12442c1418f898226544cb891b031e2dfc26384c9158e0334067828d00ee05cc4c9888505ae23ac265cb3f12f513065c0875d0982077c3fa44c1831e2dfc342875d120a2c8414d8875159e130426384c909961df413d88a106e2033c1518ad3167e032c552850909f61e745868a7f0716261c3c185490a8624623c1c88310fa229c2d68783051a12ac1ca475d831e2dfc067875d132e2654452475d831e2dfc34281e10996271406780c112a61d745c048a58fe20a3240dc10d0b3d1d7626384c10992132c563877d0a16311c3f887f3085e0a3403c88e50eba0bac4728a5512a20d24452881a95af1774367817a8d0b2e143428b8095972b2c0b14833920a20ca32ec7ef0cb92b2e0b4828c956b2a9c5654685831e2dfc26084c70992132c3be8ac7167e2b4c5288aa7156a1b3c0608ad30d0903a65bf85e3155e03a2140c2a3050209ea569c0c112a5063e0c78b8495a330d455a4acb956a23fa464c2a91265111e511844711fd16f646485bc935b12bc3d346b38c721aca45eca0d11a224a20fac1170b3d063e0fa818f12360e2c3fa44ab944228641b14225819e1cb20c7cb811596033c0fa866d098e130426484cb158e1df459f8225151e2a4445e822515222a3c56580cb158e130426384c909961df459f8aa7156a114433681df160608ec2d688a1031e23fc33d8c1d110a1e1c36482d714a2191c25548bd87e6265c4ca88bd0e5a0b5c475894f12f522f656384c1098e1324265877d156a2a9c065866d047622840c788ff0cf63074442878705ae2944255c8eb117a25ea112cacb01962b1c25584c1098e1324265877d050e2cfc5538ab508a2033c59081f50cda1e7422b8997132a077c11d88a1031e062447f867b1446307444284190f0e0b5c50a8a5111d629544bd87231222174c1468775044a07040be89ad150626fa567c1d30f912b2e0fa8b2116ca2cfc5898997132a07145b28ac715851f861c285830fc12b261ff816507f33cdc1fc8f3895872aa44828a9e943f078c5254235943e08d255fca0d05521c4a55ac08f012a294247fc7810f0520ee7e58fb511fe1e9a1fbcf371e720ffc41d83f6954f022c0498a50954b18bc2834a4f91a2104a0fac1f517011f4604580930e121f42453c8cf0d0d07d645380cb019e0334552866d154e246c0fa8a4e954f229c06780cd0cda2a9c1c58a4f16422a443384aa7954a229c06580cf019a19b40fa8a4e8b5b232447285ac949f293c0f084c70476063c33d815d00020bac2fb868883eb078426384c9158e08ec0c7867b188e057400082d703ea0bac4758a65013e206c52a4a4f9222243c17548a7958e229c03c8aa9149d229e3fb87f9085e0c2447288a6823304644a84aa58a0a2e024a4c10712912a8e04a809308a21b2460e87809537387c1288e20950b309c3644a518cae29741c988df0e3a059a525c1070b3d28f65a4821493d71c741c944ab89562e12371c6e30bbe12f22ecc18502cd17563ef8b3f161912d650685d88957033c066866d13d6131c2648ac7022a0a1c59084ab03c21cb40ed800114a2246c4cb82d711d6264c59f845712f62a3c54885d4895712d411d8287022a033c06684c7098213242658ac7147a246c4cb899509562e040c4818f02fa167c59f828d110a01dc52582d68bab17dc2ea81c094a32cfc5864a4b91d625ea51ec4b504761304263811516420a1c06789eb09962cfc5c08b0d0312063c3f987f102fa167c1468001110912ae2558437132527d645786a70bce05da4f5cb8503be0e2c4f584c7098213242658ac713e928be51e816693eb04545258c0b167e296c52e872711d6167c16b888493d7131c4c2498b8b3a16ba4bdca2f02c5259e154898a92a3258c60e896685070a0c151827a929f17dc34447dd8fba141a0e8c5b503a220661c18f0c902f206440b8a548fc30c2c1b387408a9315240a046179f5e3ed44bd45c58b8a0d9a2ffc10911091466217881e896b2d945288995132e0714563890515522a7a13fc94f13ea17fa13bc9f50c2d07464a787e113d6254413b84b503a209fc28c8f508adb253c4fa856c8f8327ac3f087c08ddb27d4376452193d61f844a789510a41146e4a787e113d6254428d4811929e27ac3f089511021)))) (q (q (ReplayFast.packedGroup 6 0x2cdc05142759a4634dc56c87e304ed02ce48287a48147265462f87331382234450680d70ffa121c04e89011191012e5c0803f0a0a012c5c0803f0bde293c5c28b5f16b22a3453e80a3094e2212051c8d10196317c5068b950db624c43fe896d01ae29241b18657111e011a025c9050f49011e3368aa2807f293c4ca8fff1702382c01f8047163a028c0c787a4808f10047cd8faf16fe1d146d481cd1b7a371459a80b71c0a385c39f800b0ba238d43298269131e3c8c7a68a91151a29f47e980b314f6162c56e88c3009638d45bf87451b5207346e28b35016e381470b873f0ca6230c5c280cb1a6e2cdc6918ad90fc609dc7638513001617441348edf0bea18042008b3f1f5e2a9c7cd8f231e9a2dfc165856d022e24dc5718f0d008d012e75e82cb11a2035c3fe809d125226ac4d1827e808f068c1a0403f967e2dfc1438a4f132a2e040a28993167e2e045278dbd1ffe2a445468a7d1fa602cc53d82751702011c5bf8145022a2b8c0c4866d170a0a1c13d874903b618840258aa7170a00fc50689010efd09d671a8b7f0e8a36a40e68dc5166a382c05b8e051c2e1cfc329858b15ba230c75e8ec50a26002c2e882691dbe17d43008b85019634dc4ca8997131e3d344688af511a238d45bf87451c1636a42b280c115b228345ca85e504e92bd657a8b8501812bd669187e3141a2e5429882749327115c58e81e1014609ec0c48b9f13262e5a13bc5e50aca14c213ac713099624f413b41d184ea0742527c18f15e9155629885550aca179213bcf231d7a09dc4a78a4f0c0d2e7e5bf84e1172d09de75e894f1732273c2b18f2f0b7609da5cbcb7f050e2e5a5cec8d1125124ce468893297370c8c5694b999da214f42ca4b97822a05f25caca0d0bae0c3a371c9050dc52e3e4aa8ab48933138408a8561093109860e38003153508e61308238814f28740534b8d8cda0a6c4f849079206241c5b84b8b88f211dc4424b898c8e1afa5c3c5650b1d2df60658b84824304840b24b7b855219942f882aa84f33d0413c4b7988a227c2559cab314c2291a5bbc2a713692dd64618edc829f053c52549c98c6a27a44e44b73818e059a4a4c14f12910c462a9837906212dc60b18703147d12ce259849895a31bf42cb4a29967e200444a8aa711fd09ce59e8a2884a7094c139480195a22002209c62f082522464488adc96df175c0b14b6d81be148a5a3cedd16573bcc4e247c7828a1f1a538c8a104f51fae3f586fd0e2a270a536c14516cd29ae75e894e949f273c79743fd9bee37fc29983fc947b3cc47a24a1f968e08d24a7c5350a7a2ca2298cdf706e617945128530849b387c710851d049924e650f88848023004c00889388a9301fc03a85488cbb21d432e46518ca22e12307c9070cd2253a2f7c46103b6183a134c5ef04d1081610282688be717bc2f9430b840a17ca130c30b04c1094e18582528c0329ac30049cf94d63c724e2ca6b1e3508a61148a70816f02dc53842499c8609224c6cddb14d907660ec89c4897f12fc5c2498583aa2caa454ca4f170520ce56388328e6b1cd45c145bd931a16f2443c1d9139d117622e8984881f01d4207485f812622a22d1c07f0b4514362868b828fbb116c0a484e10ef90cc648483308edb0a6c443454d89e61532359c62d0fb9176e3598b8288bf117c3b64377920e176a171c2e317010c961bb832480c317f40304227822e089a2b1c5630ea5162e2c5885e85e70bcc16b480f8e4628f23d3c89504b514c6407853089eb22e47a287a6845f13d411749c19552234451f49b5850e26d2342c8e90d09029e3268b490f021b1405386571382297438e88e108a12dae4508b6696d3027c0b14b67850e077c13d4a8588a22a14061473d8aa21cf23f0c3a70a6509de47682768b7f17042df87e087430e8413c44bf862612fa556c5651c51220608386248f3f2d645568881049d183622884870d4d02ce30682430166348a3a0c8b51f963e8c2e08fb5070a3f1c1858740897312e41f1879f14460bba4f7c14313dd2d865b288408137309404d411991be046452e4b5d853620525abca6511be2972400c097011e02544004b5584d63ee2452c0cb17091f6e3ed88a496a717c44114b5191d60f6258ccb811b7a1d141b94a7b9b522dfc5c08dbd0e8a2c62413c82714f52d3e76c8b2887fb217c1258e2887eb3cdc79c83f507fa2e422b6ced10a7a15b25a6c37501320f8a08cc13302312d1623a84731109194e720824883872dfc0e1865315912ce65c280ca9663033c1098b30966f2e1406043bd81060ef21cec8ff08a20e722a6c4290a992cd66ec8a6c9663033444287e70c6d2cb62a385408b2316442984b2b820e1ffa120c09104812ca67778a7a963b2cfc1758456841b083432b4b198a460e9a58bc1e303ca0572580cb85071612fe25f8b8483873cdc79c8ac907fa0fd40e14af58dda2bd2371ca0d0dc5230654c8c3f153909fe79c8f0d04fd1bb648288c086833c8c1a083f71de6180c53588b91e36184479786ec89032ac42404aff96fe22140838ae295f70e9c700427784fa22d413b4af7874e14da3d4cf371e720ffc3d44af597022bdc57a81e10fe92bd65bf8145050e09ec0c48af495ef2dfc0a2828703be09ec0c48af5941a2dfc0a282871552234459089bf15c605fc2f3830e95cf0d441a785989547190455147418e82) (q (ReplayFast.packedGroup 6 0x1bf415b8a931516034c0b781ab02d6187c2cd8093011620d44228999164a234a069c15f0a0a066c3df85fd105203c452188d505fe28744ae407180e23f4c3ee8a1505ee14145dc8ab102de069c0b5861f030a034c48f808304a2085c1d28b9905fe2a3c543892881a73f4c326815f01a603544148831112a2dda069c64d0e4624d47e9815f1052270c4da40718f7e01c47e98423142a11bc2828bb91562032c068815f143a28b436680d314661b1a038c935118900265bf81ef0faa2dfc2f182f71fa614145dc8ab10c9a057c5b983870e4e204c16a80f3178a2dfc2f18ab105aa220c06a8fd302be01c40d881b5055e2e440c8800907192f160ce85fd11f92dce5bf82f71fa6057c282893516e606c41c347d58e2a1ce20d8cb7f0bc63f4c282872701aa2edc0fb87d5036205940c28167120a046a5b9c7bf118b23144144a33914217f40cd4a2d855224144c386de92530aa44a8491f8e062c8c3c7899891a7020c10b459b94ce166a015c093011603c44cc8a43164a235401542f785b20bda427c8d505fd20be60b892c8043187c0b28021033506d60d281b503ed1a263e187dd119a234a0dcc1650c3e06e40fb44059706156c202882e8d0b1b3436786de8cd31bcc4954349970a3f4c1a48909064e28b4545860e86932e147e9809d131e2e0c4ce891b133619a47e983491516183a334c419142a108c4868669121a2e147e985d708de2e042828bb9156224a446a82ff0bee22147e9846f1702243403b848702d21a2420781c516fe0284133867e8cd328b4545860e8693072c2218b848397244451640a18e5a08ea04fcac70d0902765e4899b133a2f144c78b83123602740f087ef0bae183c7e98b810cd22a0c545809f03de0d245bf8bcd047502767e98b8102be2f2403b899b133a2f144c78b8318c2246c5e58a830ec22a2c548809f03de028404e8a5d06922dfc5e68685170a2dcc0e584431229072e326891f064e072c44f8a3313ba28245098a23078a213a519c92916ce28cc58741cb950a072c4ee811a979b2e147e9807711420ab434283270396106448a8a1502362a125e5c60f17910ade45082a7056d2f2640782d2978f261c0b34bc59fa6243454484ca97832e0c2a9837f07652efe563893e976f067c0118196976b2e04450872716fe2b640ccc33717aa06621dbc08307da0eda5d9c70b164604ba586cb2316192eb63858b2314892e665928553161d09160e9828704892e1e0bd86a90d46021c50a83b296e7032c5c2462583a605640868624892316dc2484ac186de2b7209dc39314aa04ec5608b9282af0a6c43a807d02ae009256bc727037d260638588d286131c341d34203861226041014aad970205145df4851970621441da473f8b922e046de8dc5175900b66ff8e190e7d00a60168029076929060d88b80944b2ac4557817c8ce710bc339436f848617246e28b351c020dbc556822e93932ac4165478b8bc62ae43c544bd941a2722106c657041a17c436140eb947e291c07584bc91e325c447840dd81ba29024c1c373170d248e50e864313c120fe41f85ca919f3af45cc48c58e4e067a31fc63f039d198647286608eb3373c6e88b810eb22eda27cc7ef09f1210e5bf829b022a05da3e2c7ef16111e8e08b82be8d3f2414563858e8cdf07bc54f419390f22c6c0c9458f91d228744ae455d89de1572229c905156213844d4444d967e190441843a7889a2ed2117c2430b92371459a8523074e0ff46fb8373045e28942c743e589c21e8a06cc0d9064e2e12184c70d1306080a082ca0d0bc61a7a074cb211615036606c8b650b11036658088750f8a0c24231850b0e9e1ad40af84d51562137c2f18a0d01d20afc1f280d9020a274c46288cb08a619bc5b947c596ca1d3c44a8922871b24141c6433791422eca184cb85066e0c2225fc8cf108505062af8140866f21d43358bc1123612fc56b844315560cda1d6c8950fde248a19bc3ad0f890c2619b8b2116ca0c245854b9b87122e6a5e1c3690c050cde580867717822e145908aab10ea2b5c221838b066e0eb63358875075a10625e0ca0d157223442f1830e91e70bfc4794bbf9282067a373c2a30dcd22ee50688ba866f195c52288a7066d02b60568a4481ff075407f4bbd941a178c187492390ea248a5ddcab90e020b2a5dcc15f09a92ede0d8816480af015c4794609955628fa184c3770e620c2227acec50a263b7c4e285f51e5e180430484f4820b28344b94011820a0474008428582ca0a1402c8364976b16a45c94bb38e4e065a5d7c1e30cfd2eb63aa87ab16692ea64ac8955166d2e9e3838a6714851c7e2b88b908d7f1c7c35f420d94c2298c1064b718ae2113a35fc5fd00be1afa597cb2f16e12e96273822c8eab14b43aa898c839322540e44ba382b6078c094881a8df31c5c37c49738bc62abc4e989288897017c225897306c91c864b8872097432414526caa914992d1e7148248966f297461a8a58963b20345a34af595461b8a56cc18f158e268c01f4a4f8e2a1bf438849a3955224144604993932e2492464c5df0d9e1a8a2c5c64d105515b644a88fe86831fbc59f89f2807f00fc0c7848484ff3bcc300404b96061e9201fcb85149e00fc0608aa9120a028a01fc03f149e2dfc5c08145050e2d9c08a818902fa2e7c5818898807f012c5c0803f0a0a293c0598a8d14fa) (ReplayFast.packedGroup 6 0xa44c1492596ca0c1a40bc7610c1d04265c08b8516ca09c4137892510ba1d3c3af81c516fe000444289ef0212289c59f82f10e4e1edc412882d1516205a492cb651249205e4728816924b24145548ac7153d1aae4ce86aa9107289c4f78b3f15ad1e8e2b089f70f4608621c8c54f06f215e42a0403d807a00dc0d042238722257a02ccb81034e0162014cb830ac2045404180290445212617485388e77110c328465997060dd434545878c4a2cfc56b881a831f137c0c784d48ae7178c2b9435386a62e1406680cf1252249216dc2db05e50d4e1a988730cee2d9444187610ebe1ff43ae435396ca09bc132892512622e1450d82710cee154408a88930ce622541c5873b0cba1fbc5a5869306a600145c0845313050d4e1c58551022a08640438895088e106450786bd02ce190444a8451141a161c1a98b7f022a15443398219010e1af44f8816710aa212432c49838c3e2e5a349c8450d2524c65bf865c92530e2c0ec492788861062492cb650b11247e2eb88f4830301140c048158c722052479c10d0ffd238e6de8b811a461f8c4ff48d3989a24aa1a6c5fd0699231618e8b8489eb2e0c787838309e9120e5c086290341072650e81c8852711a40ae829305be2b4a150c5750541031641680c510490d765bf828702e903be077892706ba120a34ec9051175186e1bf861a820b1a7443f863918560412322c64513d22782456c65b0e3207b451741a19702067c5d581a08bb31d1c2ec875891071fbc456486983ae1502431cac716ad02b65bf870b15561f540f780ac909f07c4513484385a60f7a41fc6990551208641089e481d32654074483b9572260214ec4e7053a1a12418c4fb0a122e42417c9710555204e59f8b0e8feb246c1ba87f517051ca64b887288fab1c2c555812e8bdb21a44308406838317b40e04421958e09ca06cc0d908422dfa3decac715291ed65c18375076d01d603c80750f3f2b1c3da479d85521dee32b871d14bd1dae45a83831e811ce6347863305511cc65a0871e8b7b243c2de471f931e2b7a10ec26f04ca087238dc727025a209238acb4b0aea1c8c1c94711969615d452a42cb8536064c0bb811705951bfe4ef83e10c9e225416446d595aa0d0a35ac08100f6045c38846a58c5a27c21a1ca2106851a8e5c085050f791a3e4178930832b11140ca46898ace1c7a22ac2d308a91a160a4877c8ce715440ef84888c870aa415542298452373c05b81cd1b52369c5ed8dd081d702bc07540a3920a028a31fc7ef132516864c1822e8b371fbc49245978e361dea1b7c1c50ce503c619380f084c7098c1b7449984c62b020c8c875032100ae040802a813f01d404f43b7876e2e0a233c4e1139105560aa883e832721d442140119426064a006c00d0021112623a8ba288430c545d24407961e318458540ff88ce03fa01fcac7007d0f964ca873087b72c7c3cf43af913e287a1d2c08310a10e5e03c8081167a0eba00ac019002a1d621c6c01d00361d621a4cb8305ca0fa41dc43378d4a0a6c4fa4307958e2b0a17bcac717410b9e5c183e9077201a41f042c58562277a15ec6270c7d05d60ba8b7e856f0bac3ce40dd94ce037452d425f964610aa0a0c28b0281095e471827a84ab1b344574251963626ca02bc05711e5085e0cf8bb707b506e65c182e9079902fe36680bf0d8d06d67e38fff135906c623186b48337161435a40bd9f3602f20c8c29b159d00ae5bf81ef155e00aa0c3c9710b41036e06d8b6882df109420e89408227116c0b2842105ce1262085cb850892106205ecfa3017903ce22881670c861b1a078c46f0a05035e3f28b23161d034e0af846f0ef902f67d78401107502ae0b189d3090e175c08d84510d45016602c819a80132764004409d8216044c496407190ee033406788850b0a18aa015c6ff0f8500260048b808043116c19383e480130d241698173170a3f4c43b898f1706246c5c28fd3017a0d241698173133a266c175809d18c2032c237888500122e0c7e98b8508de05cc44282f70a0a2ee4558864d02be0bac51184070042061c38a82b70e722dfc3ee8a4f0dfa2a4c54580710356187c015859a80e3066c3df85fd1052257401588628043288c5c18fd3170a11bc0b9888505ee14145dc80cb0c9a03440af8071170a101c7e9846f0196034406780bd004200145c2840714463f4c282846f17722ac4065864d01a2057c45082af04be099c1518935056e1dac362872701b603542fe819d0d1202ac5c1855b04ae101410f803d037102ae21e841708721a1418382bc80433f4c2828bb90c9a057c055811701ae03541c38b7f087a00147e9815f0a0a147c2728287070e008420280d3088a2502069c015050e139c511815f0a0a066c0bf87bf0bfa013441486c700a2095436a8063058a0184224841681570254002808f144619347e98505087a02ac5118ab10e4e036c0cb819f0bfa1b1c0da844501a6101430f81b9148207da069cfd30872105c342868f057902ae2cb8a931516110c37d407188a21b1436388a10bfa0e5c4ab8337105201c42f886ea80e301c45588fd309ce0a1c0d3816b0c3e09440c2808302ce085c5cc8a8f150e021405280ab1462213c496407196fe07bc1c340098832109450a841d084600243268173110a3f4c23780d102be141417580711fa61f7417b850517722ac41758715149e))) (q (q (ReplayFast.packedGroup 6 0x21e45ad824e80a336f45c08b7f1b520142199c45106650b36193873a847f2cfc26641c986c22e4c58a8b1280cb1c9c2518a5680bf2cfc0e48a6514ce2e0411f827104da19dc563890500ca127425181970bfa257402f84510599019611f81c9158e295439389050c7a2dfc5328a6716ca09b433b806501962e12032c45100c90b3624e84a3032e17f41cb406595521e9454f84c70cea217403241c9970a2d9411f81c9158e296423780b2839308fc031827104da19dc393838f158e2e140e48b65098e02ca0e4c1970bfa0724166435196422b920e4c44317020d4459b889509421afc0e44397912a1b0a1c7c23f1696127c5638a5c847f08fc5c0436f8fde16021acc57510d5096e08b8a42847f2e14031836f06a220cc5bf827104da0e3c5c1823f06b21444360851f04b50b76031837504de110c06682e3110a1cbc5cd82fd13be0e7c20c42cb8cae059c46689cc84b70164158423f86de08fc19386ec847f2d2c1c78b8306de19dc06588950f020b2c554883316fe09bc39d8a2d120a205c3f5823f00022e6c16e8163128e2e2211fc8850cfe096a0dfcb4b0e4e08fc0df438f802619dc06588950f020b2c5548b210e661b8a1a8c37507160e3c5c1835085970e5c165838b071e0d42165c27106de20cc1cb8313088610645b28b2110822654165863e86a32d942f542cb95520d3c1a882ca872f0dbc2218b8306ea24521b7cac70cee2e14065889506de1e0438e8377920a2dea1b7cb3f112a067c52f416b825205aa1acc67701962b1c514419f94ca0d620b5c19f02d6167a1adc25f0d9a0cca1acca6711fd010e2f8882e80830104021817c867b23545c3433390e60d4a099c1330d1d088e54f8ab10a0507261118b8080c72e1433b87ef1682018c065826d04e22b1c0e485fd17022254326871b032e14145b280b28583059c22182c0866315cc5bf40638662018c4708ac7166d018e0318b84866329945c2806380c6032c3d342c193ba1e3a12dc71d14ce295a031c0630c9a225438e82c0844714440cb416d96fe178c2c640638662018c138826f04da088c3ff816d130a2dfa111c67700c62e14065888504461d7c3fb825a84472d940e48b410fde17dc38f822305a62e0c32585770f890cc653388e9158e2d2452e416d96ca2e0429d86a3046a05b45bf8aab0e9e21d448b42f38abe239a171c1270cf50afe16c82f284b71c5c568423583561f345bf413b9126085c10f4089943a1bba031cb6500c621841834063811228240318235002224145b2813b04de19dc1328407162a25f404386ab00c20e5c5268abb04a22e4c43789f0811308d45b28089164a101c3fb85ed11f2183c1694089846a2d9404488610ebe1d8422a408984de099404480630432021c5548905046a2d9409d82710cee096c54f8337167a018455d8251080e2c4442a87f705a6175c167425b898627ea11ac2351709006e00e801b16fe043c30f8ae2846b033c066841b0dd908be57181a716fd018e5c280cf019a018c20d86ec80c72e140658033110a000433b822f08de2d9450e8aa9120a02cc34884a5159a21742f681c504a2018a117cb65170a032c59e8863042a1084072825b10ba0c1a110c7270341064e5588aab0ca9055e401856e827703045c2403d807a088401d8043034103f63698a170d8902365238c2f148502263f28b85019e0334376841b16462cf44f940658bfa1b0a031c6490d8901865a1889b158a08d2029c941112d01463a2822e809f10bc3de4025822a0092009cb85019e004c0668b65158e1614059404d8d9e177c5c3402f969614a200fc065003e0572014cb7f09e22dfc318862905620114346401396ca20cc5bf811504e22dfc2298ac704da09bc0148b85019a032c01780530182007c1328177004a0cf4026805100c60184044833d009a013c19985e716fe004c1988a270e4e05cc5c082e3167e220c07e836e81130cbc3764053970a00a4066827104de09b4017808900a500be193872f06b20d6c0b9883316fe2e04017819711062cfc17887270f6d02265c280c110e600a420687d90812033400f827104de19dc13287a1011a206c39380890c721a82044c3b70cb202244048805161624a459f889510590226086887313e21b443698088811b2e1401480cd065e1bb2044c81b0112206c39381730daa1dcc1bb8a131702161c2f78b3f02c6239409d884081132dfc229803880a72e1406080cd0052007c484827104de19dc13287ef00a609bc5c280c1005209c433b82650112023413783e50fde2e14014890904ca215c43a87bd0c1e2dfc43b89f702e6021c2838162811b1a84043862f12fe1f0a044c56104de2e140148409081a24241388265076e1964044885710ea1ef45bf8b9f065a114c08a89f70912010c0ab8164811309bc13287a30ac21fbc5c280cb018200a4484827104de19dc1328b810f86206c0868625167e25fc393821f010e225455189f1104a1a4c35886af0c85014e5c187a1057e0864449808701121a84046885710ea014c3de8b7f118a21dc229843b009a064a3d0cb250aa22c2a350c6f10d422dfc22987a08f47152404387a28f8703344848885065e00043cf43538c6627c217acab90e161f0a15fc117022a0afa084c54f054100a63f78b8516ca0d4c5c1827104de09941ba8109124a1d3c5c08b7f1106221417082f508a6) (ReplayFast.packedGroup 6 0x26545bf8b0303ed0dbe2b38b2c86cf0dcc13b435f85522f1a0cccb8111421c9c0cc4359956213844c8830e86ab20442908fc8869312441b3411d97060dd41a441038206047423c859e868b0204169883886870e2c15043219646097c0b38c4d10bd0bf63ec88950cb50b763a28b80859307843ca42c58bca00544558a0485830e141294175868a0d1c0ba429d9402274a142c7f3154909c65a489c684db29842d5426595721bda03ecb8300fa0f3211ec55f053210942d34223863a135210fca230831087623682168383174c0e041e9865a0c92095c1e90256057210bc1df02d507de5578ac70cdd06fe5a082eb161106b63c686a6832f1b4443d881482af21bc0ab805c82df3cdc4fc8f3882d70de41ac414796fe2aac0fb410f821e36a46d387771ba22cd43f181471a46090c2e481bd1a6e032c5c24147970a030209bc55315522e745c1410f8eaa090c6918b850181035e5a0858a817b00b432940bb9552231c1d5404f93d2248a020c14910a500de27b8501172100be5bf810f0082087a013cb250aa60d02002c26d00c62e0400280d7170a03040278013005e2aa41ba805f144609c413782650cee009c05d8567017a1064328816f01b2068439386ed0a160c8401b835f0dfd02f65c28aa916ca24241938ac7153902ee4388b84804f19745bf4005826e004c01384011f5e3d347cd8063009e0e0c791826f005e0d045908f0f1b7a08a45c280c11a46090c39f8e05019634dc4718e010a7e002c2e889371d7a17cc59183fd0492203424083690c0622e43088df717022d947ff83750fc609c4132826d0e8a05ac705865d1b5202ec0288fd31d8a142c19384d50a26016401b843f09b613944e28f2f1e8a23b442d8fb9017a22d43a9894f09fe093454d84e305f2001209bc83316fd03663c7835a809f017c4a68b83002600bc5908b81170a030402f86771552234457288a71566298c027885710b221e44378a9f152e051c06c8b93026e1a3a01ec2b1074a059201bc059056200dc5d8803c82d700bc16e413b9e6e3ce41ff8ac9107a000c1c740f192822b9a06bc51516e1019e17e806713bd00be56389a3098e00ba036c647146900be01780cd170901764378879172500ce1d68812805f2aa4017827104da01b4019801f06aa00d40cb4033805e0174078802f05f22d943f7801304e209bc132826d0cee2e0401a81a100662c8c3e8840901ad03c64428b8480db00bc17c805d002609c4137826504da19dc5c18b21114e01b45c280c1009e21cc01940d7967e133432f82c516fe187c0c28b8516020b02019c033006a04ec592852b068101b64428b8480d3175c306403b919a1a1a017cb65170a01a403683bf04ca09c413683ad0a5e2d2c02f8a2304de035c22b802f170622c41f4803b006a00cc09d403b910a007c000841900760e8c0df821d042d00ee5c1829d16fe00de02c8483056200ec01b821e80db01a4297800596960994138826d075a004c02f8a2300c609bc33b8b8501961fd41f088950dfe193c393871d032e17f43c386c90d9e114432b8005119a2d9455484cd005e096c09d4069970a01a45b2885710f221bc013805f12aa25644a683431432015c5508a9e80d3017c511806304e209b40348aa900262c840608677114e013a034cb8306ea0f641f1864f112a19745bf84830e4e08f4164405786c60f3a027ca0d11a219e446486dd02cd009e5b2802700be25644a68b85110a268c5c0851104e209bc136832708de03c4111874f02d62dfa013c05f14462e1403183890002033c0668305004e015c24e84a3093e003c1f1864f00be09c41368677176e01b41588ac7129a013c03a8b83113a01a2013cb8500be288c19180630712106450a827104da2e6c5c0802706de12b42b5857b164206845c1865d02de2dfa034c43102c5009e28888d5060a288c013806900da0a144a181ac89630a44279854a891311d45d744818bea17e44518edc8797090c291415592de25b40aa83cb0b95114e3ab87370819014e5bf854d00a510ee48286fa881b0aa44c3876688132334532808c80d723c44b885df11a501a6034806b07c50fe66e28b3485872e4453482c2875b07843f7827a873f178c47b43979c2e38b216bca6f14e62e4a163ced10a7a2d3a036c51f0cba2dfa02fcb8516ca017c47288df00da1fbc33b80cb0ada2254163864705ed0b161bc895e853b1a0c1d641c991561762036c05f00da314c0e441cd88360c420e4cb650f05068e1ba82c480db01b40658b8481772e0c6de822900162e045bf87451b5207346e28b351c0a174406f8a7b1c0214fc1fe824904d2018c79180131f362e147a6893701823af4691880d09ea1f8c028406d80da1bb2027cb6510c21fe43fb804e80db2e1402f8c530cee01b42378a2880db2d94482806d170a0334067805f18a62dfc5c088eb04e209bc33b8ac300222aa443081a3170209c413780bb10ed068e0d186d5127625bc4b6888d0391068e05d888504260b5c46a868f053a28a205dc127149501b65c2806d08162dfc02f8b8104e209bc0d1891b11d60b5c46a88e518a62b0c5268aa910ba265c05d8b83127618ec34741a391022212036c91b16fe017c62988eb00c609c4136867714522e042bf812d0d4614142588bb7034601b21c7cb7f07fe0fe43d4861f008a225c2cc8117090105ae0b58b8086c3)) (q (ReplayFast.packedGroup 6 0x2e0c170862b07820eea0ebc1d70211065615a81948417237c4b5820a8c933af4768853d163915de5b285768c871d4c3a042c79d8a0b1a15cc5fd057118fe17b86b90d9e0de2312c74711561892199c66b01260cca2ddcf230b7510a65c28429083118be55d870c8b7716ec2338f2e89ef3c8c30386031e5e0e0c786857288cf10c427b846687bb3b445ba862e812302441f683dc85570aac4b18a2316a118f67638ed9104d18ee29e898a8c6338844228e1e8c5f14f4595462592f21d62300cebd14d614d423345018a0222d22ffc8cf13c517e65c18f0f0706278a136cabb154209b22fac50508da088a2d5c5ab1c2517b642f82a908562b1c5408a2e8a5736a429545eb958e28aa2b4c5690a81088e0a482228bb31b5c36245d7919a29222e9cc1d00bd173e59f88ac833b17f4393819c808317f43938040859b0b345c240978116025a2e5cb490e310cce04a83328b9319ac436421591d22b1c52e80e5042916ae1cb87ab15f510b6375842c83630c9c0d844558ebe1152116c3270459169e46a82e90d1d10b621681668b432ca42334599941225b4495458b91a22cba235cb7508d5161e3e585aa8ae73b142b944c7958e131a2bbc5770b111606193819a8aef2d9401f875c8ae70ffc27c456f91aa2f022b6ca790cc90cc65bf870b0661158e563889c8abf1c2c3c545578aae20c2032c65700c914ee38489448a6f2e0c174854f076514ce0458093012f025c19045239206148a098c1310b1114b622b803f162511ae59587bb08d510466fb849086f321cc352433582d237dc016424f86f210420fac335142a23720f1c32f0fb9040e0af877c8203206c19740a59d8e14d202bc8e502b203ec0808103158e2aa402b89710149015e0ac803f170604045788b03170a23940fa80cb158e2b0c0d78aa9167e078c4a88641012602544b7896d03e203445518a351142227c447827b0536093c10e805683eb2e140008884814b02944b141e38f3a2542052c0a51259056e3368822818b03143eb410382b200fc48d80fb15e22e145c088e50a662b1c18e8b830846106423c815b0aa6078c0818871023a14b4388803d05d21c9c0c981f48a67000444241f583ea28fa296cb8306fe21c41e183b88a57155446745298846087a292c66d066d148e463881e818719ac0614521941a22a20ccc82b033220a2289cb7f0292139c32a45079f8229d47e1422389ce088a280cf230ac510de13f84f7086d13e6595846b09ef228c76c402596fe0a1c01243738bae0dca209cb83132e104a27ac3270a162ee2279c1eb10cd008e5c0815f0f7e008c4ab433196fe2ae419844e384f60892263c42f127d130e5b285888487090c4c68dbd079512463f089bd079a092e1258490848b369c1228e0a85f334dc17c44b585a623e217cc7e30a490066221801905f2068a213c427142a1dca258caf70f560e8a256c14516ed128e55c872482632c8401f884081db1c1c0768592823f047c098892c8923382c57b44819c262d1a1b9c4b51705037e06f898d1b7a2db216ec39715f60b746d340bd8b9e02f20dec373037911ae77a89c488cf3bd44e744379dea1802218cef3139d103e461848087ff230c76f43fd901a12021e7c80d1dbd09267158248879b38ac56e422984523812005c229001502de05b8e02877f02dc70243ab816e002a1d2c7c10a650e8e3e08536872f1f047004243848614b215dc2430b91037e06f852c82a320845c1403d807a2e0a095c151025501de03b86b485270aec149426384c616821acc4df06b1040e0ad81028593077c164404180822e020eac1d511e504261bc8108871f0e2c3fa434588d6213a0a1c7f112c903760a180dc80f301e41a24285932e0a12073c8a10c9e039c36442e3886612c204fc1d505c501865b1806080f701dc04f402b80f600aa0acc9030cc100360ac800c871303045c240bd8ba202f410241f7922207da1b9c0df0b910d1e5b2853a83ef17dc20741699c1615941cb40b3816e002c70285d081472d9427c403f807e26544cb8b0305ed00fe01f8b03158e02ca01fc03f02e62e1443b81f7007e2e045c2816916fa05141b980c101460344273846715621bf40ef823b11422bd2051c4d50146077c11d8189173d028e56380a282eb026c45640a396062aa40518ac282d305cc23b8884807f265c4e98b03007e2b1c3d24137958e1e9206ec129086d00fe3fe81f718be265c4ca891b007e03740a988a116cd03765c2813716fa17dc243878708ba0e9201fc1f7071e1ff45c2837315fa2c1c62f8997132a246c01f81f70ffa05a45c289971236110c1938419019a285420d83a309ce2ac42eb89d3173900fe1c48b8b02a600fc4508b66807f2e1401f831d0182183c50685d7090e24041b88a830dc500fe0a98b85158e17dc5be84d5085e0dc401f811911aa03745c280c081bb121c3c38451088e059c2e981c102f62a0c5c0829b01ba10645ca817505be17fa06ec5f70f0e235455a80dd043e0d1c1ae43a588da0e94273868517010e963d983a4826f11b42ba816912120cb418e8869141a175c09b43a5941a1dd21aec9bf06b90e8e1168b80871f07dc5c0814516ed0376468892f01ba0aa21c4c4e7156223445ca437387122c1c1b943898ffa265c4ca816905190dce380874b12c907de0fb8b7f0e962c1c5bf81f7070e1c8c0fbc997085e) (ReplayFast.packedGroup 6 0x57c7a68b8508c62e0c30d8b4b057602dc01687e3094613e4124864906fe14f475e86a70be60ff476889d504fe015c69b855108020d0c1c18faf147a1814476827d0c22043450a86ab0cb21d6413a88cf0b6622dc5aa8fcb049e0f444ee8ac70201093e79185b10b6a218c7d28261058104365a5868517060dfc23185511572178c1878a37119a0e541c987270e3a043430686a5079201c2077cb7f1572178c0778b8116fe2e1432e824e81df2e0c2cf803f11a2283459087010e961cd407744a3970a032a160c617095e130416040ef894603bc2c9459f970622ec4688a0d1642104c4e94509955e15da27ccd231a6e0be425843cf879e13e20c0cda7022a13c414381450301131e04084c688cb17bc44241958a12065216fc2df08ca063a0e5cac7143a23a440781cb04e1043608681db0b3d1ae63a5814280fb2e0c174807c85172e0c2b0828b013214822cbcb830a420f1c276456d8ff22674584445b9a46165a0f2c45b170a0794261445b8cba2dfa0fac1f5076910ee08a86310e6e10ea224c5ef0fba21da150c45f1109079622d855108920e2c15081e50ad9165e3f18258808f29b445080468877283448286e3055228942cb81ab11962484351816684e719ac21d4135967e24145638a1d11d209cc10a864d101e0aa44b485f70be20b4c0b3813513c11a8e36781868a971b3c5a9443b912a2a8a20ec155145d086e4828ac7143a23a410a872912f60af421d41018436033408041878be2061a123c099083a0ee2080c7270201090646a868e82ff0a1c0a2817e825b15fc0e982a7025a091c12044ed88462bb212ccdf71b4e090c6ff8b7f068a09641fd428b851613b22a1c8c90d7a0a6c2a14491801a22121fdc9bd07f637dc24889bd0e6e18921dbcb8306ea15841db865902c9150e043873c88ab0a140f78a0d0bc6243454489d305d61b644b286f9022e114422a44dd81fe221226bc1ef0dea1bc448689d30ef20bac4b2445582f61a8c45742578ec211520e4c1c90a61093e1bf815f08c60c9c27a824f09ae150c21f84dd0ae21b9c12b44ef853213bc212854a81072e145c180830d6b0b84442432b970a033c19546b1970a032a357c5e312122a344e9865102861de416741f591aa07d2041cb830ac2020c1f6837507691aae5068a150f691a9e05b85c680fb108c03e46a591aa021c4dd83b48d470a6c4e8422b845616ca31dcd231a6e18ea17ccd2305f1092e5a3824b049118f631e8f168d433c8c2dd85d10c251a4e253815c8d2303cc336467791da3c8c4f1865e8b9b045c2e6465f9f4a178427b827d0cbe1004135465f933e19dc2df8f9b1f4616e42008fc683b318445aa86551f96076432f46198b8a3e8c12985e10c311a3617587948d0f24143ba468591a22ae45de41b59f9606d232fc65f0b7d030e5c28375018518ee3f1822a8c0f3e942f0840104d6181a2f6c8b702273e8c2f084b90c7617b2012c153050e1584270802f02a60a1c08a80251126044a31dc4011f9508e613582388bd33b4431d44b98802175a180cfa30bc210042eb85e8806f0dd411e8153129211bc2bf8877110a0c0425c83eb07ce105c01b84d48cef3e942f083170b8216fc1c2861704a611742af43818d9a27c212ac57d1f8e19da05fc0bf04a901f65c1838100f91a0e7a686128bd317147e585e904a506d62eb81b48cf3000c2164389943a0e22296cb270fbe2cfc29644a583de129233bc4af0abe094a0e5c2d313b2072a0cec19d0e55176646a82e90e162c8c3044221830a1ec430f82208a2b010c0ba8b7a800f223c003444f8a2a113a106ca6314c21764106444f855e113a0dec1bd0485176632085d88ceb3f4c2e0466f9f9612ba332c88f06191986447889f1725197e7e38f9b0e850396072882881c30384414443189f62ee21fcc53d086108e62e28238837b1eac1fc40df81be1eac0de46558c2a181a2f6c5c50bd9192e2af82528c7f3e8c2e9462b9da214f42fd4239847218667e585e88c2722e4476861113ce181e2e28fcb0bdb094c2f4c5c10abd062e7a0818a8b6f16dc7e4426b84d6184a2f0c26b1f75175e42d86128ba7216c7dd45d19e5e181a2e5cf2f1e8d0eae1d585e88b8f0eac2e8400b801617422e2cfff0c3115f67ff85c68abf3ffc2e241cf810e073a155c72b0555115661f8454832b15f40ca452190922e0a230c0cb17090e9643f855e803b14845c14019803a0062076c0ed16fd0d161cb83a4847b139411e41d588c207520a6c14d068911ae23583dc872f090c1cb4577958e1eba2b6c4e1065e1a1229dc729087506f60de8b348a53195c2eb816689032a8455d88c0858f3af416343898e521bea06cc97101b10de65a485cb107d0d6e5bf85e10dc90cce70585650901030e5c2831d0185025e59f80970fca2c8c4f942fd8e062dba04bc6ed012e11e423b8b851109036632b853b0551025e04b88328187108c04fc21f00bd025e3768b7f170a025c273831d158e1a142e9809e812f2e145bf80c3000a030404b40c387122c8c1a086ed0cd6004c17e800500ae2c8c5b2863e813f1f945c28b3f071e22542bb8801154e229406185291705025e59186ed0cd6004c1998097013e2a0420480d908a2244c1bc8906813f004c199809716461bb4335835b0ada288c328809f10ed15b6035840d189a17b21adc04306660d6c04b856c856b))))) (q (q (q (ReplayFast.packedGroup 6 0x29e5bf8b6704ba2e2c02388a112ce177c03587210cda28844ee80a7065a1c9c49c4395970618e400e43859e460e0c1d0436582a2032a09bc905026d0aae155802f007e2c9c4b040ef970a03ba155cb8505550c462a2856885572e0c18880ef859a2e0401780ef048f2dfc15582f481df0dfc22183270832109407784f5087e00140af828309b61a2422785410a8a091a1abcb7f03de0bd2198cb7f155e178c43f802b06621c2c59187510cda0334067861d175a1e645d983390c5a2de21a4c905135102ee5bf85e310fe0cc405d81ee8623241455489a8861f059c31982ce85ef117c06e888485eb0bd45bf42ab8bc61dcc05d862d03dd09e670f8e210ab2114c42586f284a316cc3b5420d870628f2075c3830c0901b650688d115521b6c254868e805f2aa40368b85005e08345c188d1141a2414065845d04e603ac590420d805e08343764227912a19ac42182510a350836036846d02d507663bf89dc80db07645638801005e1bb45b2866b00ae2cfc17b80af00da032c5c241d9805e001207acac711d2148c16982bd099503162008faf13ce3f2c30288b7117209ac0ec40af94ce27aa053c393018a20b410684ab01ee1a8a00ecb83007e0072037c9d3123d01265518abe805f01bc1438049170a00bc5a2816a80932e0c506803f1642007439a80870e7a1a1a017c06f050e00bc5c18a0d007e2c8400e8735010e1cf4343402f970a2aa4037802f171601240a58576809300bc297806f170a032c1bf8b670cda22840248a15120a2e0459f8ac7008e200412e80a7156a2a9c15484470d9e17c410f80e707b20d5c155404980de2e140658b81167e2414035825c805f01bc0178145170100be0378b850196154c1bf854116962aa41438b670cda22840578a0d142a284c60b86ab120a00bc3368b670aa60dfc2a085670ae22d2c14386730e7a13bc5c086590092021c10a861f172e2b1c431825d154e1144351877713e100be5c08ac710c6011c12e80a7156a2a9c22382a900061b3c2f886a3043e1a3c07388d505ce2e1c0b2877701ea00bc255876d098a226438a888915de12dc1138944815f01bc3368553170a0dfc2a08b4b01962aa41438b81120a02bc12ecac7008e2942123c327087e08b620b822c842b13a42498247172105463f18d371a4637fc06f8b80815f000c35e86cb015e021c46a815083b316fc7d18090839b17bc442410d929e0c3c2f240ef88ee11e4442406f80de20cc5bf406f81de2dfc0378b831776167a048cfaf08021d6a037c10d00de2e141bf87e31d7a348c15d8df70d4e02dc6d38243005a17cc71a865307fa03bc7cd8b7f07060c440e68d3704b23b141ff843701220b1c34284671e1e181478b8a3d04ba07642398475110907660fb89051fa63ebc2008ac70a122efc025874b160a2be47a681590cda0334067816311da07644db8f23143a085415e853a81232e140868311012211cc23a8884812303bc7cd8ebd1a460aec6fb86a7016e369c121802d0be638d432983fd0fc6073469b82591d8a0ffc21b838316fe01bc10d8f0f0ae618141a48f230e0a09740868579170a0dfc04880190eb23f4c7d78401019a033c6de853114d63c5c795827903b23d3445b4349821a0c445c2834908e611d44424349970a2dfc127866d019e07dc2918135051a0d0e17582d3057907365c280ca821b0e0c75e8d23057637dc35380b71b4e090c01685f31c6a194c1fe8b7f01de01bc10d8f0f06d22e143f18f9b021a34dc12c85730c0a0b1478b8a3d04ba0d0c0378b85039a05ac239847511090d0e7918f2b04f20d0c0b5847308ea22121a1cd230fc634dc1628fd31f5e10044f38f4d0c22190a162cebd04b23b145358dbd0581086e45d8bbb050a274a0e6cb7f0a1224140fb8135158e148c40781ef05d6012c24382bc821b2e14065406f970a01bc06780cd039901be0378f4d021a34dc71a80ef1f360e0c10e8faf058a3c8c336821d08023ebc69187e304b20b1c5bf86851e1e3c5c75e8ec5057637dc05b8da7048600b432983ff08ce0e0c51e88ed13ce3f2c35385f307fa10dc30288b90c222cfc02b8dbd0582233c2d988b71f463ed47e385bf001207dc175821a858b100469187e304b20b1c5bf86851e1e3c5c75e8ec5057637dc05b8da7048600b432983ff08ce28f447689e71f961a9c2f983fd086e181445c8611136e3e8c7da8fc7095e0e141298dbd069217fc160cdf71b4e382c1d18b7f058a14c2037cb850582382c5c0815f0502142c5c2837f064e10fc7a68ebd1a460aec6fb86a7016e369c121802d0be638d432983fd0fc6043469b82591d8a0ffc21b855301de3e6c5bf8ab90bc60b341c1821d088619b406680cf1f5e106420d8401084a02ec27a85410d1206ec0378dbd06ce29ac3008605117218441a183d506ca04d450e85fd017d0d0e79185bb11da279c7e5834308aa22ea1a1cf0f136e3e8c7da8fc7095e0e1412983490b6a16c431d830f920a114a160c311019a033c20d410d970a032a077cb7f01de2e142a8868517060dfc1a1810c849f1c0435c410d967e2ae42f1890510c615dc563874b00962a9c0ac845103de121c2a48627055228b42d38697170d03be0778887170903be5bf865d01dd04065308a630cc2067a077cb7f01de1a147878da71a4636f41e58df7048637fc7058e131c6a0fec1638f171702) (q (ReplayFast.packedGroup 6 0x1c00f80ef151e2cfc26640ef803e133c2688b85005e0dd43ef8aa9164609745168133142a1b3c2f8821f02b502e65918b7f021221fc3ea862d0cce2de200fc01f017205c408484ad170102ee554869511921e5c0b389d30e0604ba05cc007003e2c8c46b899d02122d043ef8aa9170a2e040a280cb0c9a241450e832d010b021434c86bb0c661b3434c897713e102a6554891305390276003802f11b23c3c71a8ebd0aca348c15d8e0b07560c2c5c08dbd037a0efc0b48b2311ae26740848745170a051406582f915f60ccc1fe8369112215cc0758ec50c9a266c3ef89d7013a253c78b820d016a031a04ec7e31a6e38d469185551b5221fc38587d503de0e9421680a9050e25d200fcfd3013a007a01ac78f0cd900ae31986cd0dd1007e5af8aa91646007c01584ad170100ae5bf810905ea21fc2f1870b0faa2eb43f4862d151a163409c880b0cda04f407b86f30055007e5af8aa916461f7c05c8e351d7a348c15d8b811b7a06f41df85c7061605a432983fd000e1f7c7058b5f005e0e0c7918aa907b63d345c28b231f361d140658d3705f21f8c16e88911d8a0ffc21b8603117202b478785730e0a23b406380ef170a110c0178b81028a0dd418280b5120a277433680cd003e00d405d86cf093e1b043d6862909060d3407340ef858e241407740b996fe042417a887f0bc61c2c3ea8bad0c5a2a342c6842d101604e407b80b9027a19a2077c9b71f46181c2f085b5097216c42e288cf04a615542af8da90b8221fc2f1870b0faa3f2c2cc842d0a0e0f5c35140c79f363ebc200868281771f7c5548b2304ba04ca05ac305170a110c0a2802f06ea2aa4591866d0f1e10ac3ef86330d9a190441b86950b4a0a6c1f7827b0f2224d2056cb81028a1f7c2d78351050a1c0c4e9825d00d902760038b3f099901be03787fc805f2c8c5c185db0c7228342d789970e06274c1b988f4800f001c01780971701001e5c28007005e15e41c5809d170212b4003409d86620e52003c02f000e026a04acb7f128a2ae419c402b818e02d40b34007812a00bc58186b3000e00ac04a8b850716001c5438a8f152229fc0178b030d662be45828153074202b450a8c17059a0aa4307868f12a2027407c816702c61ca40b98877043d02b60178095160a2be4003815307422e145438a8f14fe0aac22e8b81036204641af402b96fe04145c180ef00ae0872003c02f013602540038b7f005e2c0c5c28b5f15f22c14056888f170200ac12e81610a1100ae5bf810517061acc084802b13a6178c43f80bb023d02b604a800716fe00bc0828b8315de21fc58186b3160a2be437080ad170a178c5c080bb021d047e3598aaf0bc60f6c0b38123023e1e6c50481ef078a0c0c184410996fe20ec46383568177000c36780bb142a19b408440ad96fe20ec46380ac821f00bc04a8b0515f21b84003802b16061acc4e981670f360872003c007170a032a084c38b0a9e27c45c3808705c212443f64007800e05145c04007805e025458186b3000e042454687db13a504260178095160a2be41d083110c9a0c3a003c02f012a2c0c3598007151a1f6c4e94007805e025458283950522042412e809b082a0e0c7918b8506fe153c5548b030d661f8c69b8f4d16be0f6c7e98e351d7a159469182bb1c160eac1858af915de19b417e8a0d142a305c5048f0f073e023c003829b021e21fc43d827b077e36a41b180cd114205a41cb84470ca622444ee83fd0ae60da438282030e4e05345c08dbd0e5e1d1476882c704ea26dc2ca8676840720b43178a5a800f1b3c5c389f10b4e1e1405c820313120fbc0038363074d0e8637088a116cd0e7e60b86f685fb02d40b38657119a046c3fd82fd14910e0631983808267198c0b388cd02650c465b580e2861f2aa41964291852205145c04291805e02545af83db15de0aac504830f10f60a42187c02f15522e1415589050cda28545068533081211444f880870ade1ce2155c02f012a2aa457c8b0515de19b43c782ab053609ec45086e108550aae017878f012a2aa4577869508550a461b1880712890a3e1578b708247178c43f839f061d029e21282910ab902565c2802f014e025c5c04085810a025434840a7805e029c091828f0a6613cc1ca428f87422e02091c0a7170200bc09b828f09e600bc1558b81026e029c3e4866d051e015c1bf80cf019a106c1888b2302450e8648282a706921ef4557816116ce2dfa1a9c96b055211441a9412385362e04153890515522b1c204845113e218cc3168739059610345bd821d11aa000c50a82910f26087c0ca83e7056213240918aac851f2e0c31c8a0d007e2c9c082828f16fe11445ae87c6867b177c351409b8fbe2cfc04d8762865b2874154840d0d1e305c46686f708a217c4363866c814f0aac01780a702eb022c48287df167e2b1c0ba425d8d9a0cb210ecb7f00562b2a053c137014e0aac0178b81043a1174053421d8a5a2e0c2a7838b01962cfc4828ac7023211440af87df1552087404286330c82196c41b85a504ba22841f78b7f04f6083c0fa421d9706153c1c582a9081a29443bf85a7142a000c4ee83bb043a21da196c6330cb622845c6827a843b003415840a7805e0e541bf8aa9170204dc065815f055624141ed87df014e00bc09b821d0729029e59f8ac7081211442a980a710fe178c41d866d0679) (ReplayFast.packedGroup 6 0x1a9c18580b702a214fc32983fd0fc63f4c79184011e9a0a1c00382f909f2104476283ff086e13dc06c85bb08ce23b413e80e51d7a007c71a87451bee054417c84111d8a348c15d80b70a7e194c1ff80071c161f8c27c80d90b761a9c18583fd086e13dc7a688ed04fa2e147e98f23080203dc00f8287170a051413d88a1019a033c3368aa908862c844688285137e02b406e8681110a1cbc109800105b62e6c24a84931126086430f808702fa135c35788ba81ef2e0c4db82f704d63e6c30c40e59f5e1a8404e8f9b136e140450688d1050a03946d4843b0c750396127897281b33af46fb815105f2104476287e31a6e2aa4691894f069215dc48285e50a622d7c5ac80b59c4236a413c81550ed209b2056cb210e660122049c52311fa17dc17580e30c9a241450e830f0cda1ada042c98f11a2024c486808481530c9c0a9846f0a06136c272828704f60c142218281055e08b42b58b4c814f23b413e809d96aa1952049c98f16422344346890b010b2c8425e83510e6601b2021c015071a068a017c62d0d51007e5c080f901260a9c13d829b005e19b40b8838100862e045c2809315522c8c00f8085095a091a021ca1d120a148c59e807b158e010c0b183890cae1c5c3b84093805e2e045c280cb1552241432687df01f2026c12e832c805f2aa40498a15141a2e0c23087e31a6e0e0c7878c171e46001c591801f1e9a2e1471a8ebd1a460aec5c08dbd01f2037c17c83bf05ba171c29f830b0ca60ff41b48603013a0a9c13d866d05360e040178b7f05ea016c07785730e0a23b413e8085058e26dc05a8fd3152208fa04ecf23012628345c183831e1e38d475e8d230576285423087e31a6e2e0406f83bf0b8e0c2c6de82f905ba14fc32983fd06d2180c0038f4d170a007c70588911d8a15cc38288ed04fa02a43ef8b8101f224145548093142a28345c18b8506ea305c00f809d1fa60b34336823b0ac22284355868b0136097456385cf0c3e0aa43678b9f0b4e21fc5c3409d970203e41418093141a2e0c5c2801f014e3c8c1c18e35142a11843f18d231a6e037c6de82f905ba0aec1df853f0ca63af478788910ae61c142e3830b07fa0da43018f4d11da09f400387df120a2aa4200866d050e09ec45082af013a3ebc1b88ac7167e19540f68ab516aa1a3c4db8a3717520b1a054cda705ea02a44a789b701b23f4c54880ac81b310041358b85141a2e0c1c18f0f1e463d3400386070b8a16d412985b10abe233c2e0873b06463f2c4428b550bde3eba05ac40104d62e0c5c285c504a6157c2e08fcb16aa083c1088faf0762075435a4085819a19b450a8a0d0e760214397405b920a2aa43a388ab0ded00be5c28b81019a033c1538f23141a2e0c1c18f0f1c6a3af469182bb142a11843f18d3701be0efc2e3830b1b7a0be416e853f0ca60ff41b4860306ea10047a68007014e1d1414180ef0ae61c14476827d00b63ebc05a8a0d17060dd450a873b005e1cba05ac2c7136e2d5432a8fd309c216144f78877110a277426a843d0aae0ad202dc0a7019a033c5c083750afe04ac192805b0816277c2878629013213f43df40ad967e1332054c555002a0e341db409d9706158408a80cd019e0dd406e8681110a0b841dc83eb07ce085425940939702024c256824681272e0407c890500d62aa43ef809b04ba1d9a042cb8306ea2e0407c82a7024e09ec0d0829b070200bc5bf870b02da0d6c11a8528805f2e040938b8313de120c23e847f0775007e00f8533017212b45c0401f803e2e0407c8b850196287432687df16822c8c554890500760214187401f9e9a3e6c791801f1c6a3af469182bb170236f40de83bf02d2194c76889d5000e00bc1c180f90fbe2e140658d3705f21f8c16e88911d8a0b1c2dd88ed01263f4c29980b9013a024c7e98b81170a03e400f890515521f7c59180a9150e097406c877f145a03344a8865114a60cbc4fe89448153001c59f84cc813b1d147d7809d167e097456383771f46133409f8a91000e02e43a287e31f3614f471a8ebd0aca348c15d8e0b07560c2c0de83bf02d2194c1fe8ed113aa09fc30188b9120a2aa41ed87df1646279c25c8fb51f9a15f4129855f095e3f1c2db8fc11f86141c2da8a7701522834389876f0cda0d4a054cf0f0b62233c2aa8da910fe178c38583a50b320f5c216409d9e46382c4db85010d3a14aa049c5331e9a3af471a8b811a460aec6de81bd170a032c3f18d3705f20b744488ec5077e05a4329801f1da2275416385bb11da3e6c791853d0aca382c1d5830b07fa09fc003802f0706180c45c80b9015a26dc180401f970203e400387df170a2c8c554801f1682235c004899d0196193401d809d01520974196403b8116024c41a80e50cc5007e5c08aa901f2007c166866d0f1e00ea00fcfd3000e2e145c0802f07063c8c71a8ebd0aca348c15d8e0b07560c2c6de81bd077e05a432983fd1e9a3e6c29980cb1a6e0be43f180b905ba1d144488ec501ee0ffc21b80eb0e0a04245c28b81003e14cc05c80b50e760c8c33f888480771f7c591803b04ba0c82084cfaf0802184a07cc161028a0bd207bc2bb170236f40de83bf02d2194c75e8ec507fe382c2b986011e1e155434e8da881df38d424c84ad1b4d007e2998b8501de007c2678b81120a2aa43e4866d05360e045638a2d0efe1942077cb850196))) (q (ReplayFast.packedGroup 6 0x1cbc5a0895f087e2c244ce800913362aa47a68a8b152607bc1d78b7f1b5208f43a28275129e3c5c10688ed04fa007c008c251018e00447cd84491f5d007e00381db170a077439781d31c1638d46fb8ebd0c76114c13c8a15031a042c1264007800e1bb400f40118802029a003c01f000e00445c18a0d164223442098a0d004a1fbc5b2871301d2115c4b7896d06f6071459d8b3300ba222c2e44011804e02fc06480a916fe007c5c088950022001c01b8b3f170a0362064c005003d00460088027970a032a008c01f0022025c5c040119702009c008403796ca1622013cb21141a007c13981e50d0d009658d8ab706c100460548da91a4634dc6fb87e3068a007c44a866b1e1e3af415d8243077e171c01685f3170a0dd41c18007017e3c8c5bf8f4d170236f40288b190e8a3b1412483cf07fa1c141b488ed0c0609f406482c704e626dc20086d516ca00445548027120a0c1c563802510ae3e6c7d185e1036a16e42da85b1119e00dc70584ff1c4218c40aa8a2f0d1e23540264037970206545c0850502921efc4ab81a50bfa00da064c005003d031e7d185e1080208e205fc01f00c502b659e8b21131e0db2054c01f106502761be82fe80932e142f782a0803f2e14065804916fe007c02dc1f7120a148c50e8b410bc62b1c474824f090e010c2a5877b04c900c65c28443064e3c34787837508de221420c83a90061010e1a18162803f2e1406580431f363d3475e801f009238d469b8da71a46116c76282bb1bee02dc121802d0ca60ffc04e82c70b7623b45bf86851e4626dc353830b07fa10dc27b827d080209ac0038b3f01522e0c1c18b8506ea3c3c5c087e30bc6016c7d78863015e2d542288fcb0afa094c2af84af01223e942da85b1119e02b42b081910cda13741708b86815b0b046de405b970a2dfc3428b830bde07a444240439e9a3af400f80491c6a34dc6d38d2308b63b1415d8df7016e090c016865307fe027416385bb11da2dfc3428f23136e1a9c18583fd086e13dc13e840104d6001c0548b8307063c3c5c08b851f4617847e5857d04a6157c2578fc7012216e42da85b1119e36f40af804916fe007c3428b830fc634dc2f18da71c6a348c29882c1002a0e3402d82a70cda04b415c81650d9a208c17d8a23008502a600f80491c6a34dc6d38d2308b602741638b7f0d0a3c3c5c183831e463d344db8ebd1d8a0aec6fb80b7048600b432983ff0b762e04353830b07fa10dc3f18b851572178c7e989051b7a166409b8b3f0a122d7c5ac8677119e14c46e887b900b622cc336876506c61b3458a88470b5203244f8409d9c6a007c0248b7f000e0064166866d167e024e55c85e3120a2b1c495806b128e24f44a180bf0ef61b7a00ccf2316fe1a145c183831a6e369c691845b1d7a0aec6fb80b7048600b43298f0f0ae61c1476283ff0d4e0c2c1fe843709ee3d34476827d0fc62e147e98b811b7a100459f809301523ebc431809d136e0b144a780190391024e7e98b850886348c15d8df7016e369c121802d0ca634dc22d8ebd1d8a0ffc353830b07fa10dc27b87e30126031c29a83050582010c29840a9970a17bc22f888481272dfc127859f070610047e98d23057637dc05b8da7048600b43298d3708b63af476283ff0d4e0c2c1fe843709ee3c8c7a68f9b043622e478785730e0a23b42eb85c504a6157c2e08fcb0ba63e8c41389b680930a1c5c08145095a09ec45082ad0cda02b45c280930cda02a45c08287028a09ec1568b3f11422b1c02480d91b7a3d347918e351a460aec00f8df7016e02a45c08287170a051413d82ad02a214fc3298007114212b459f80930cda2b1c0248f0f0c922e0c1c1870511da100429e8ebd0d4e0c2c76885fb13aa09fc302827d1c16384c3f184f9079a0b1c4db826b06ea24145548aa3019a033c69b8745089211bc7cd867f1f46057419785e10c6e3f2c46a857d0d1e094c4b882a912d6157c0e38ba7095e36a41aa40d997060dd44828ac7155219b455180cf028a0a1c08c80af145a1dfc154839d142a194434789510c9e191c17384cf098a21dc46388eb07c205cc33d810707da0a3401c40499546283459080490d0e11245534093803e02a45c08287170a051413d82ad095a22847a68e35026e024c5af8b590cda03645548b3f141a2344024871307ca2e5438e8155073103666de80b597060e0c7878aa90aee3c8c09b8b5916be24147e9853d1d7a348c15d8df70d4e0c2c76885fb016e054429f865313aa09fc7058e130fc634dc5c0874509f20f3406c8ec50b7626dc33b88cf0bca02d413b40f78586096a054c0a9095a2e02072c251022502a65c280cb01522e04143814504f6228433680ad8c9a2aa44748ac7120a2a8c1a5832c815302a42568b808153007c5548df7170a02b41b28e0b1c6a3af469182bb0d4e0c2c05b853f0ca60ff4143815311b61f8c13d88a1019a033c33682cd064e3c8c2008f4d000e2e046de8745033613e417c84111f363b141ff843709ee22e40548faf0c2203945908733009103965c18f0f070615cc38288ed13ce3f2c2be82530abe12bc0488fa3021a26da054cb85019a033c193819b050e054c13d866d11b611bc33f8213015222845908733009102a65c1843f015102b60568b85019502b605684ad170102b65c08dbd0e8a05147058e351d7a348c15d801f1bee) (q (ReplayFast.packedGroup 6 0x13dc2dd88ed04fa008475e8e351a460aec6fb80b7170236f40de802d0ca6004476889d50012001c0e98e0b1bfe384c5c280cb05f21f8c69b84b1079a3b1416385bb0a7a1a9c18583fd04fe13dc7a688ed04fa076c0ee832f03be3c8c0f08401071e00943a281e31f36175c00c85e5119e14047d185e11f9615f4129855f095e3f1c2dc81d11b521a142fc402597023af471a8d23057637dc05b8dbd037a00b432980111da22754004800703a6382c6ff8e13170a032c17c87e31a6e12c41e68ec5058e16ec29e86a706160ff413f84f71e9a23b413e81db03ba0cbc0ef8f2316fe0b0434288cf17063c3c4db85b1070609ac2da8fa50bc23f2c2be82530abe12bc7e385b91f360c9444240219f5e10041c7861100321794467850116aa3f2c2be82530abe12bc0488fa31f4a3e6c00f8a0d11a222ec45e8b2106b22dfc2f3835c803f3c8c2fc4019958e241455486310e6e07642294011801238d469182bb1bee02dc5c08dbd037a00b4329800703a6382c6ff8e13170a110c0ed81dd0e5e0784008838f08322854554890508a626f475e86a706160ff476283ff086e13dc0ef8b3f015e218c28b84011f5e3d34358866d09f2024c06785e516fe36a44a787450c7616ec28088ed16aa029c13e86151f963f4c2be858104a63e6c2af8fa3012212ba008cb8100321d140a28905000e2aa42888009170a076c0ee872f1a460aec6fb86a71d7a38d418580b71b7a06f4016865307fa074c7058dff1c263d3439d80cb08a634dc17c89bd0fc612c476285e507fe10dc4a785bb003e38d469182bb1bee02dc5c08dbd037a00b4329800703a6382c6ff8e13120a2aa45c2800903b60774397873b08a626f475e8ec507fe00640a280cb05f21f8c69b84b10bca253c2dd86a706160ff421b84f71e9a23b413e87450a22077c79181e300623e6c0088da90c7614042d88fa30bc212e42008fcb0afa099c12980590a3e157c5648818803f3f4c59f83490cda2d6404982671b52016428f863b1592140433b8f0d1e1e01243898351128625b40804011970a1cec34286ad170623541ba80108033241400381df155214440048305170a110c0ed81dd0e5e38d45bf85e30d0a2e0c1ba8419142a1ab449588d508960064008c2ff11090026003826f000e008400f8011170a2d640128b850012032a012c421101e032c2918a1d026a121c0e589ed020100865c1898f16420b22004c01f120a2aa4008800703be2d7c5ac8ebd1c6a348c15d8df7016e2e046de81bd005a194c76889d50d4e0c2c1fe853d04fe148c7a68b8503a6382c6ff8e131682078469b82f90fc6193450e84b1079a0b1c1fc80eb006e2e0400f800703a62874326890500222d7c5ac8523168207847e9800902be2a44543850505922c54012869f0dde17f401040258c1e19344828aa916fe178c2cc8025004e058c1c380d505aa051c43e83d305a2067201bc05d0e8a01044828aa9000e07845908b151e1e3c5c10680371f3628ec347896f02aa25b433080d6806f23b413e8b211e1e382c01b805a80830b244c7899d1e1e3c5c10680411f36112434f86ef0aee055406d882880bb016c5bf404191da09f44c78f0f1c16016c01bcda904ea233c072402182aa066200fc007003e2e0c4c78b210591007e5c28007019607842918a1d00ba24145c08dbd000e077c75e8e3503a6382c6fb8d23057606f46ff8e13170a032c3f182f91a6e12c41e68ec5016e00b432983ff0d4e0c2c1fe8437003e00843a28fd315523d3401b8b850196016a01bcda904ea180402081db006d01067cd80851e1e3af400381d31c1638d413a894f1e2e083407588ed04fa1f8c69b81db03ba1cbc0ef8df71a46010202ec135101e1b3424388230bee03d2020c3830e7617b4229822a806f0a845c24021970a032c5bf805a803f0044548800703c2148c30780a9170200dc3a28b85047a00445478d23057637dc3538ebd1c6a0c2c05b8dbd037a00b432983fd000e074c7058dff1c26076c0ee872f03be032c3f182f91a6e12c41e68ec507fe10dc5548b5f16b23d340108f9b010a3c3c2b980eb1172007c5c280211522076c3078a87151e2d7c5ac804115d60b4c380860911aa027444240419552178c2cc8b850196183c50e852303a607841648b1500ba009c0b18387059a19b4133806b02360104079401f9b5209d44a78f17041a23b405f891b001210fc00f80e4817f2e040af8b851552074c5ef81e105922c5405f80e31142223c27182d10482027205fcb810a16057c5c281db03ba1cbc55482cd06ea099c2378885145a147c02c82bf09a502a609a880f090e03d202ec0e3111e198416882d70b0d00de5c280cb00b62dfa013ca1d0bc6199c15e854b04c900965bf870701da03840a34011826e001c0f081df0e623c3c5c1802516822c240048b850196016c71a8d23057637dc05b8b811b7a06f401686530c92001c0e98e0b1bfe384c5c280cb0fc60be469b84b1079a0b1c78b820d0d4e3af418583fd06d203ac7a688ed04fa077c5bf8da90e8a09d44678010804b04dc0038b8503c2077c2038b151636032c0128a1d15862af4566895b0f12208c33640259a460aec6fb86a71d7a38d418580b7170236f40de802d0ca60ff400381e103a6077c3988f0f06d22e0c7058dff1c262e1406587e305f234dc25883cd0ae603ac76281db03ba) (ReplayFast.packedGroup 6 0xbca071c2bb037a2e02070cfcd0ce9037e7e5857c81b73f2c33a40d99f4a3ed206bcec707fd03567e9858281933f4c2e240c79fa6170a062c3690ba102fe13f8602817b0e5c29f40bb95f614fa05ccb291e31029e2ce85e8813b02745c24011814e004205ac4f9170102ae2768b84815312c45c040a780920b7204ec1df02d611cc4424095807e193450e8b4100d629b402384ad0e1e228407188fd0bee0baa049cb7f038613ac1fa409184d218aa042c0bd0c55020e01f8b2116ca0f7a01ec11d007901be2ef893280db2c844c781f70b7a1a32035ca1d0cda152a033cb830bde158403e87e70b2d01965c280cc80bb37dc5c08d23057636f40de8dff1a6e0be4008405b8fbe2c3202ccaab0949012606f8b8080832dfc0d38afe807711c409481db029d00e628e80f0806f369c6fb8dbd17020d9c160812d0c4900d618d8884806305cc2e6867c805308040ff83b0804f0ba41438029077100665a480ae801307040b140018002002404b8b80801f1c745a4800794ce2b1c3b84001800e077c00381d3000e07840048001164e1754007852c80032e1400c800703a60004482800907b6287400381e11682193456386ef0a2a0de44b784bb0c661b342d2888f113e0c3200cc0cb003100965bf8b810e8a36f46d48e35095a164200cc00703a63c8c78780011a461f8c00c8da91a6e2dfc5c087451c6a36f424c8b830706382c13a88cf0576090c1df89db05ba14fc329853d1da23af42e3830b0bf60da4301803100023c8c7878d230fc600646d48d3716fe2e043a28e351b7a12641638f171e562e0c1c18e0b04ea233c2d8818b0576090c1df89db05ba14fc32986490e0a14f47688ebd0b8e0c2c2fd83690c060e1413e8f4d003e3e942f080271f36100401240319e463c3c00082c71e2e3cac5c183830b62062c3248705070a09f47e986071e9a007a012c317004a3ed42248fae804f3e942f085b91f9a10040124019800e074c00c8026805719040154027920a2abc004887f0bc6001c0f082470e162c8c50a820103fe0ec446a82a5149224b419c896b0859006671a8b811b7a00647e980271e9a032c0008905155e2e0c1c18f231e1e348c15d81bd077e0cd432986490e0a1d1429e8ed11d7a382c004856507560c2c2fd83690c0621fc1ba800703c20be457d889108021c2c59182c7040207e40ff89b703ea029c1f78faf041604940ba86790561009e0048b230e16182446a8b83155e0dd4003820103fe0ecc50a84270a6618cc5164019970600045c08009004e0064003402786ea00243858b23155e04bc2f18001120a16641ed887f000e07842998451085a061c03587cf0fa628541768b0f150e1ca410f81db10ed00961358254803324140f0844903b607741978175167e2b1c08c887f0e162c8c216806b0e421942000c00103a6001a000c00703be001c0f080090002006459385d5001f2cfc59388d11552003c38187230fb629245468a670f6201b200cc0010a5a0022007ca0d132e01ba000c001000e09ba000c00703be001c0008b850e760ca4191872c8003000412380088003001c0e98007170a000419483230e59000600480011646235c00c800703b600240ff8201170a2e0c48d8b41170205140f089d90e7600d4133888510ca0b841da83e9090608840324001970a001c000832906461cb2000c4431702051400c8b83000e00045f181e7110a219403384830462003a000c0190e762e0c1ba80091702051400381e1040207ec0fe81ff03b6020c133888500022194170809b08f60ed41f484830e4e00e41598026801f08cc007401980122c8c00c8b7f0bc621fc3858095017100665c2800700320ca4191872c803300640e98006803300643368b8500122c8c00381e115522d04326803b0e7619340048b2311ae05c4554878f0176308412f86cd106e272c2d24019800e074c3368b85000e006419483230e5900667a68f9b17060e0c7918f0f1c6a3af469182bb170236f40de83bf0b8e0c2c19a865307fa0da40048e0b170a110c1ba874500322aa47e98007087e032c39d841905f2109401a8afb11223b142b9802111da097c31988370d9a19043b981ad0b4a36a42f383ef04ea29ac78b8f2b018a1b042bd856b128207f40bf4019804a0062013caaf001221fc2f182cf0c5a02aa012c1df000d006600c8b8480433c8c1c1870480332e041938019001203e4554800703ba076c0e981ff04022c8c5c181e10baa2cfc04d891b099a2a3c22186510656099c4428035026608841f482d90769006600483270e76091a008c4110e8a0962004c00704de00647e98905000e2aa429e8d23057637dc3538ebd1c6a0c2c05b8b811b7a06f4016865307fa004476889d504fe074c7058dff1c263d345c280091e46032c69b82f90fc612c41e68ec5058e16ec47680250e8a008405a40259d7a38d469182bb1bee02dc5c08dbd037a00b432980111da22754004800703a6382c6ff8e1305f21f8c69b84b1079a3b1416385bb0a7a1a9c18583fd04fe3d345c28f2316fe0b0434288cf17063c3c4db83830ced008650688bb08a636a431d81d10a02197a00cc905000e077c554853d1a460aec6fb86a71d7a38d418580b7170236f40de802d0ca60ff40088ed113aa09fc0e98e0b1bfe384c0ee81db1e9a2e1400481e101960cbc69b82f90fc612c41e68ec5058e)))) (q (q (ReplayFast.packedGroup 6 0x2e14000838b013a110c20c841f019a033c33684291e9a077c59f8f0d06d63c8c2008ac7170212b40a28a6d0506382c45082af1b7a009406b8b2b0072024c06287051e5623b445b827d16aa184406d80f11f8e1d0c7cd845d171e023201ccb7f0e8a34dc69187e31b5237dc0008ae9007203a204ec001026e02ec3368b850716108c20c8a230a96005c2a983831e9a02745638b811e46348c15d8df7016e34dc3f18049005a100459f865d016238d4787803d03be01940678653010a2f0c00a80971b4e09641ee802111da037413e8f2b0c2222dc5aa80db01e23f1c3a180a71f3503760888dbd0a6102ee09b809d170602c60fb8b03049e0a140858162814f14841e1861c813b2e145bf8ac71702000404e80ab1446034402f8a6d114203ec59f8ab4813b04dc04dcf0d1706005c0ef8b7f170205140008b850a9a3d3469182bb1bee1a9c05b8d370fc6012401687451b52276c1a2824b01222b1c7688f2308022d945af8b591c6a12b45368281008e19b40088e0b055e0f7404980c50e0a23b413e86111b7a00940888f2b116e2d5406d80c701e216d47e385b10e86029c7cd8e210c62241450685430839025e02380fb14a1022600a83bd0eb1021e791838300b501d65b28b3d0ada2b1c2b188c100ea1e7c16984b5147220e2033cb85071603ca00bc017012e2e0202dc53d017d01367688a0301c1012e5a48ac711d2152c2f58a5104e227b40804029857601241df80bb0f5602f200bc461002e000449b8028805722e4086402980522e0400b80010056012c46c8b8500ce01ec46c8001101e072c16983ef0baa2c94290402b8052012c5a480170002133402d899b126e2d645af8b2302e21f7c03d8ac7143a003c0b187db0e061c8c53e8a8d148a02242c7848b14c2123422686650055012e0008017126e012c0148001158e2874007890506ee0224319891d0ee5012e5bf802917022e1400b8ac7169201ac0ef804714a22d1433f809c805311840008b85002e24dc56383750846241404d887f155e04145c081f7009617643ef8a99005e06bc2b080290372083c13d88a1054e19b402685ce809700045c28017126e026c0fb8105120a2b1c1ba8423009614dc0438773123a254447288bf0d66046c581404b813607dc0588aaf120a2b1c385804b16461acc3cc409b8002005c5c28375084603740878b3f16fe24145638aa9090a016c0a58b810246026c0138a0d134e00ac10582a900de059a06ec10f1a460aec69b87e300920efc2e38da9017a000400b89371c6a194c0488b7f0a7a3b441c18f231e9a3e6c5c08dbd004a1d14034849901ae280c78780bf01c2044445c80211e560e1406e40698a660f941428068821f005c0008b85126e0dd421180a50252043c0928905158e2cfc04d8b81023211445bf8145000213c401381150c722834292412996fe00045c28017126e2b1c2008f9b1a460aec69b87e300920efc2e38da9017a38d43298091120a14f476883831e463d34299804b0d6605645c08dbd004a1d1424c80d7140602fc07088b9004223b42eb80691e1e044479588b70c7e036c0788fc70e8603ec7d740699552102431c85af141a162c381806881f72d1410b402f967e1f7c058887f15561c2c591805b176626043e880fb08a210b445f84870bba00ba093c4a70bde2212092c4a703ad048e5bf84ad1701043e5c2810f0199046e563893e80b3131c02c410f83d611a41c840dd916e0422052cb85019d005e00b810517050236149811b01ba1a6c0a640179702005c5bf8b83114a236400ec5bd0129005e00b81051705005e2b28f231e9a348c15d8dbd01c60efc5c08b830c723c3471a800116fe36a43a28145079602ec32981231c162b6c4de801d164e14b45af8b590baa246c45280250136035c092836b01e62cac3368a15032e023400b8705021e23b45748ae11e9a2e045bf87451a4636f407182bb077e36a41e580bb0b8e38d4329826915b626f42078b85004a035c000836b1656031430580cd019e100413580c904a6157c06d8b551f5e129c2f7815c811b3c345c08b7f0e8a348c6de80e305760efc6d483cb0176171c71a865304d22b6c4de840f01ae2cac0628b83164e18e47cd88b9011a38d469180e316fe1d146d483cb15b626f400080a515e62344554834f06b902365748f2b0b9623b408488b71e7211640b789a510060232092c01d02462e0c00088a501362e140128b8116fe1d146918dbd01c60aec1df8da9079602ec2e38e350ca609a42b28e0b15b626f42078f231e9a3c341ee8111018a3cac2e588ed04fa0494084840104d60324129855f01b62d547d784a70399043e71a8d231b7a038c5c08b7f0e8a36a41e58adb137a00040528af3050e188200bc00109e2043c00b83f6811b100c04641099f3610040844125800222dc00d83f6803b2e0c31c801c82472e042568b7e81f32d5430a840101f1047e0888f2a823707c40f9829282272b84088ced10c79043e3d48ac90d9e044419b410d8e0a184447680f58192279c07a410b885e16b2084c5d70c7e03e606480f581b6192a079cb850626249a06cc611116e279c06c40e18a7a168205cc53d017103663a180db1f8e03c206ac0490b55031e06c80e1018e094c06a84011f8d03c606380d504a503b6140843881d72e046de87450a6103a613183671d8e0822072c4330532) (q (ReplayFast.packedGroup 6 0x13601c8b8300832d940984039914a2e14000801d0072108c1bf80650832087c336854b00022e1421180a5002e2e0400d81f70fc6077c71a8b3f011a093c6de805d009a01041698b590111013671a8d230576005c6fb80b70fc634dc024802d0ca63b445ba8f0f07ba2e14052808503be2b1c5c08f4d11f60e342008f230042021c1c1809711da369c13e853102223cac45b826b004e3ebc5aa801e80732e04000801d00362e0c049401f81b6031c078801f1f8e17a43a18e0b12523e6a013c62302d5007659c8027003a00e40588039004e01b400ec01d1f5e01340468038809b2e0c03280a50c46085a01cc001009a2e0c49b8027007202545c28001009a2dfc5c084ad1706108c326837508322d2405387230fe220944508b7f050e05145c18423078e1434271404d804e19345a4800f11d22874035808280732dfc5c2802700c600e45c14027804e0004026893701262e0a026cf4d170a348c15d80171bee02dc69b87e3009200b4013804d0cba38d43298f23003a3ebc0008b81010a024c5c18f0f070602ac5e18a231b7a01741ee802111da09f402f8093002e00045c18423023a3c3c5c0865d1c6a1f8c69b8df71a46044402885e5016a382c256812d1b4e1d6406e405f9e5622dc08484a708c9014e2f7869280a32b1c318873706ed013600e8faf004e15d45c2808d1706077c4388065014a188a013cd230576005c6fb80b71a6e1f8c024802d0d4e36a41a289db16fe2e043a2824b04d2009c000804d170a24dc5c184c31c6a014420784ad1c162c847868145050e0dac7a68f23003a3ebc09b8b5f16b2014c7cd813b178622e46de802501ae2cac38288ed021222dc7958ae901d23884318873715522414506815500de0b2a026c6ed170a00747d7802700b20dd40008423043e005c6fb8d230fc634dc6d4834513b60aec05b8049005a2dfc5c0874504963b4471a805116ea1a9c0488087070612b47058ac71e9a3c8c0298f9b117236f4075804d140600844768109116e3cac05c85e90c621cdc1bb4059802e37dc6918da913b634dc3f18b8517022dfc0288145050e0aec35380b7009200b41a28745049602447a68f2300022e0c78683dd018a014c7cd813b0e0a23b445c8109116e3cac088802480a7129c0e64027970a2cfc1c58b7f0002009c01f8b0716062e0c5cc8423083200f45c08a2300062b1c02f8096804f2cfc1c58b7f003a3ebc0008b81158e009c5928b211706108c20c803d1446000c02f8096804f2dfc24480010a9a0e2c2ba8b6114da077c143845d028a0a8c1578b450a822cc42a388d5123201cc27e84eb0352014c0bc8a0b067e149a00ec027003a016405180b1849e029c5c189370001029e5c1864d000201ec4748a1d170a0b4c1ba827108460fbc1dc85a3090e058c34682eb039e252a051c093003901665c281df004e000402c8b591606028c211837f00ca029406880890831028e00e80931705022651183d110e2188c0254059803a009c000805908460dfc20c866d008101660498b828083093c3268b49011a07dc02c82d30fe60f1c0e783f0803b2e145bf8027003a2e0400080e5084619345a4800f11d2287403583750832020c2118b7f088a10f41e3850d00822bfc044803c812b193444a866b00c2028c1a08b650fde03f44ce899b162a095c0ab859a8113156c4a04083931e1914387406380c601165c08ac7169201ac04b40398b7a2e040418094803b2e0c00e84c316fe0a1c590898f073623bc0f08b81028a19b413d88a1001e287447f401d96fe2e0c041801d1701009e5c28039004e197471a80450fc6005c0008f4d126e0174015c0171bee348c15d80b70cba38d469b87e3009200b40428f230706024c7878bc30002108c08e8b811da2194c200846b004223b413e86110192094c2af80db13ce2d547cd88b705d215841db8f2b0112060406e4027804e011449b8000804f2e140158f0f1e4601141c18d230576005c6fb86a7016e34dc3f18049005a36a41a289db16fe2e043a2824b01222f0c01c84010002108c1ba80a707ba00847a688ed028a09f401386111f3603d2053cd230fc634dc00b80508057348c6d48b7f008a0e0c01c8f230576005c6fb80b71a6e1f8c024802d0002130c71a8b851e9a02ac49b865300a2288c7688b81010a2dd43a284ad00b6382c068854b1b7a00940268a03004200ac476811504fa08bc07c8a05116e17a405c8f2a808b2e0c0228093849e0a1404940459e4600e469182bb002e37dc05b8d370fc601240168b83098638d432986a7040a36a4028840f16fe0a1c000801106d63d345c28f0d158e2e043a284ad1c1636f401280d7165603140158621022a049c0228ae310022b240d5870511da09f407c88b71e562ba4074833d038d00465c18285013a005c6fb8d23057602dc5c184c31c6a34dc3f18049005a02145c086531e1a2dfc6d489db00220f74062802b022a2e0c00b8b811a460aec6fb80b71a6e1f8c024802d098638d43298f0d1b52276c00883dd010a03147a68001045e2b2438288ed04fa03e445b8f2b0222009204ec24f012707dc0b187fd021500ae5bf8145050e3d3420080011f3604ec01540398072000449b809c80732e0c01c808d850a02c402c40399a460aec00b8df7016e34dc3f18049005a2e0c01f8b2116c238d432986a7040a01442078b7f050e) (ReplayFast.packedGroup 6 0x2c071801500220cd471a865301223e6c5c28f4d0046000c000831d1e1a38d43f18d3708022e046de80091e46348c5bf8da90a26006c01284e70e8a2b2424c8bc307ba044445c87051e5623b445b85d70c7e037c129855f0cde3f1c3a18faf01a5008e142809c8023000c0008011004600440048b650b11008e0618b8280232e040118011000603fc0af8001170a0c74015401180222e12015c0271109008e0118029970a032a011c003000200dc0618d231b7a002c69b8b810fc60be40148e350ca6024401b83831f36074c00484010006057c7918001170a3d3418e819502820dd421184ad05022dfc6d38023170a2e042568b7f019e0024016802a80473c3c08e8bc31172008c5c2811d03761d642028918804700e40018b8503a62e040af8001006a1414096846f0046048201cc0ef1f5e0f74308802111da279c06f82530abe19bc0fb8fc7005e1d0c2988112806f00245c184c3170200245c18b85019e12b45bf802b005b0a14001824f03ee2a3c14687fd0b5900ae2568b7f019e0a145908b3f0ce2115c4ca87f105190046001815f03a60a040008195019e03342c280110515009e00182df0001007e7e3866f0abd00760008003063a01940678017800600041748585031d003625f80af02cd00260068b65170a0004001800900ce107c1c581df019a033c20d836f1702142c0af84f5051e03b2004c00d16ca2e040018057001a2c0c582800903ee093c0b18aa5002e2e0a005c00b002b038c1144009970200345b2800300022dfc5c28149158e17d40658b8b095a29b4143822315f2015c582866d1142062444b8a91151e011c08c8371073a045c0b3864702860022006c00d0006000409880c3170500365c2800300022e040068067019a033c20d834f09e900360018b8100022e1418e800d00ca02ac067843d0836005200bc00100062e1418e80ab087a0194067841b002b0044001815f000205040ef887105021a22006c00d1706000c02b8b21007e07dc15b40118002000c18e84d9086100365c08b85114a00340008003063a0e2c211821f0cda152c59f8b7f158e025a006c00100062e1418e8b7f17022e0c273815f158e17d41c5851303be15345c5843516ce12b43368283044622841578ad909f6062459f880112320a5c57f80af088e159c02a83e280072e140658001003a2e14189800311d2003c5a48ac717022424326858f143a17c400680750106029c3a4824f0e461fc45bf84ad028a0a1c5388236801b000400e8b850626000c03d8909001a01842408b650ac6089a006cb85001a2e0c00e800106320c7c58b83131212000c50e807b008a2dfc031824f177e009c1698b59009619b2006c01d00022e1418c831312122b1c001858f0be2287403d864d11d2003c5a4829f13c20a540b9888480072e14065800d0706000c69182bb002e37dc05b87e31a6e01240168f23000200745c2831317023b4418f8f4d0022013400d8e350126194c0428dbd00ba3c3c0288b7500b611ac0888021070a3cac13e88b701f204247d7807d00a5004600683830006348c15d80171bee02dc3f18d37009200b47918001003a2e141898ac717023b4418c8f4d121200441a38093091e38d402e8f0f035e194c042802b16ea016c2358faf004223b413e801f1b4e00dc00a80dd1e5622dc0848464806f2e1400680170006000400e831300220d1c5638909091e06bc7a687e31c6a01740158faf003e3b4469182bb1bee02dc69b8049005a194c0498f0f08d600840428f2307062dd402d88ed04fa2fc408e83b702ca04240c288b7006e047a00fc001003a1d245c0828106ea0c6414380e504f6102c44282af020e0bc424e84a1093e126c1f18b4d056213ac0db4011800200745c28b8116fe0a1c0a28319110a041c19d400d80063c8c000801d170a0c4c5c08b830986024c00d801100b23eba001c0390706005c5c2801d00020c6418f8b171a460aec6fb80b70fc634dc024802d1e460c4c5c08ed11e9a1004001804d003638d40468653010a3c3c0318dbd00ba2f0c013815d00a211ac7d7800d022200847cd83851e5622e406c4003970a2cfc01c8383002e154c1c5801d00020c6418f8b171a460aec6fb80b70fc634dc024802d1e460c4c5638b811da22fc47a68401008202341a38f0f023a00f43da8e351b7a01743ac80030ca602145ba846b00b6025c0108da711da037413e8f2b116e09ac03180271f5e20045aa8261003d01062a9838b000200745638b8117e224245bf814500d6010402f406b80022dfc171801d1702051459f838b06322b1c5368097055e19b42058aff0d9e17c40738183036614bc49c4063970a033202fc8c1032600f201ccb83000200745c2831317020c640498b7f003622142448faf013604da00ec01d170a032a00ec06b003a00040318b810036093c49b803900be029a031cd230576005c6fb80b70fc634dc024802d00d63d3400e80011e460e0c5c0804d1c6a24dc329808500be3c3c6de805d178601441ee81110e0a0e14795827d116e00e45c08b8500020194052806280d72e0c000801d1702024c00d406381f204240298fae80bf00740008b810126006a026c0010cba006a01cc04d000224dc01c40518fc634dc47d838d1bee348c2f28531048a02d2026cb83003a00045c0801b012500e601c8b8500020134211837f013d))) (q (q (ReplayFast.packedGroup 5 0x2e12003c00700121774047808b003623bc0f080ad0be21b3c3368a8512ee05ea004c013000e263c59e8b2111d200245c280cd019e013c0b384bf002e0042009ca67167a23a438e8ac714bd00260018001063a2e12003cb3d00121c7400340098036000c05688ef03c22dfc004866d0025006e0068b84802b01fc04085188027193459f88e9143a152c041401197062c841cd400d818203340068b83007e032c002864d167a23a450e89e100220a7c336854a8023003c002400d800a0004211837f03be000c18e80a50832106c1e88870801724444878a8f037d0026143815311b50016002800b0012000449b84c3170500160058001126e000c0058b8102be2e0c0008005062a2e1401380230019001600280cb17090016008800b000900460058001126e2e0c011800300122e045c18b851e9a2c847868b3f1c6a002c0af8d2305761f8c69b804901660efc2008f9b00020c541b58f2316fe36a4289801b09ce0a1c3a284ad158e02f45648e0b0ca609a46de80250932035c20780bf165622e438288ed0bae00447d780af1002279c22880df04a6157c3378fc70e8622dc7958ae900d227046fb811701d22b8c0bb8a050356179c0c340118006000427380d28017002c009800b00062e040af8001170a0c7400882e90ac201940a083750156007429c80a5087a0fac1e089a1106201c40ed828080232e040018b850002002c18e815f1706009c011800d8006000418e84df02be2dfc5cf874d0142062406689a0801700a400580090006000406184c31705002e5c08009167e00040018b85063a00ac33683750846087c2a5800d023a00b40188f4d1f360e0c7918d231b7a002c071801500220cd471a865301223c3c5e188b908023ebc3088d3705f2382c3f180d5158e20040fb81c7005e26f46fb83dd015200842f288ed0222279c79580df116e094c3a1801e8063000c000851300362b1c0b2818514a100b65c2800100060c74055843d088a0dd4052814102be0c6c01a80d30e5a19f426c8ab1050210e404c855b0ad614e442888d5040e03da006c003005600045c2866d063a0dd4211821f0a96002459f8b8116420a14016800d00022e1400180a5063a0c6c01a80d30e5a00ec558803103ee2dfa006c033001a254c50889b9140e04044264033800600045c2866d063a0dd4211821f0a9600440048b3f1702057c5bf85130036139c1438ac714a22ad40c286350d9a22840b28823075a0b942fe85f707e62ed43fe89ab152201dc19b402d964219b40018001063a2cfc0af844108ae26544d889ab135e0bac14485f7006622840cf82ef148e207455880d3072500ae5c18d231b7a) (ReplayFast.packedGroup 2 0xc18e8419078e14344428173085e26740054013800a00045c280071706000c18e8013078e02aa009c005003200045c280071706108c1ba83b90a1a235403c85eb002329942288b85000a287423080d1110a152c41181730cae17dc021400d801a2e12004c49704b5001e001800702be2e02003c0070196)) (q (ReplayFast.packedGroup 1 0xc18e831b08320f1c2378225110a2e041dc81030cfa2354007801515620044004400b800a001c5c18b8506ea004c006800500022e140038b830846) (ReplayFast.packedGroup 0 0xb850182002c0008b85000a001c5c1842306ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808a40400a00000804000a000000004000000008000000820000008000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808a40400a00000804000a000000004000000008000000820000008000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808a40400a00000804000a000000004000000008000000820000008000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [27, 53, 59, 87, 122, 157, 159, 174, 183, 205, 207, 218, 226, 229, 231, 235, 243] 0x808a40400a00000804000a000000004000000008000000820000008000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ false
    have hv : Q7.OrbitH7.ext p d 13 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
