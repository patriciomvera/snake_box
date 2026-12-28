import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1578fe)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1ca1d432863) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1be33c4f85f)) (.fork (leaf 0x17a2744a81d) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x18622c41803) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1622bc56831) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b633c658c3)) (.fork (leaf 0xea1cc31833) (leaf 0x11b806))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1b235c6a899)) (.fork (leaf 0x1aa2d44a893) (leaf 0xf15db256))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x5d03a)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ca334648c5)) (.fork (leaf 0xde1ac2582b) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1822844e899) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba3544a855)) (.fork (leaf 0x19e2bc4888f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1e62ec59893) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1de33c6584f)) (.fork (leaf 0xf21dc39857) (leaf 0xc758730c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023c4778d1)) (.fork (leaf 0x15a2ac4682d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1f636c6585b)) (.fork (leaf 0x1b62744d893) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xea1941a825)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 62 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ce1dc37867) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1da39471865)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3a43c86d0d61a834c61052)) (.fork (leaf 0x15626c45883) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16e2d4598a3) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf21d439865) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x105145) (leaf 0x1d239454869)) (.fork (leaf 0x1762bc568ab) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3b03e0700d91ac3504c058)) (.fork (leaf 0x13225c4a889) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x15222414809)) (.fork (leaf 0x1722dc4c839) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1a232463889)) (.fork (leaf 0xe21bc3582f) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ce38c63867)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1b235c63857)) (.fork (leaf 0x340580a012223846010) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x2023f4768bd)) (.fork (leaf 0x1ea2f45a895) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021e42c839) (leaf 0xcf597242))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15e2ac5382f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3746689d)) (.fork (leaf 0x17a2744d895) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd619431843) (leaf 0x20230440841)) (.fork (leaf 0x1822f45d89d) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 105 [106, 107, 109, 97, 121, 41] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 108 [107, 106, 112, 124, 76, 44] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2bb)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ca19422825) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ce394718a3)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e635469893)) (.fork (leaf 0x19226444809) (leaf 0x12581a))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1e22c457831) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a23346288d)) (.fork (leaf 0x1e61cc31833) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1d239c54869)) (.fork (leaf 0x1622a452889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1c23646a8c9)) (.fork (leaf 0x16e27c4c897) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ee3a473867)) (.fork (leaf 0x15629451883) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x16224447889) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x3f43f87e0fb1d43685d07a)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xee1cc2b837) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1622bc5588f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x1622bc1882f)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(start h 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(low h 125 [126, 127, 117, 109, 93, 61] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe21a433829) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x14227c4e891) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1aa34c62895)) (.fork (leaf 0x19a2b44888d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1762dc598a3) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1de3446788f)) (.fork (leaf 0xea1cc2a835) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1e23bc738af)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1b22844c889) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xee15c1b817)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1d236464889)) (.fork (leaf 0xde19c2782f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1be35c63857)) (.fork (leaf 0x1a626c49883) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x2023f460881)) (.fork (leaf 0x16e2cc53897) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e234467891)) (.fork (leaf 0x1021fc3785f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1e634c59873)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1422744a81d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xba16c2a853)) (.fork (leaf 0x1822f45a89d) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2b3)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1ca1d436865) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x202384688a1)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x13224444809) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1822c457891) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1da374668cb)) (.fork (leaf 0x1e61dc39863) (leaf 0xb956b236))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1e23a4738a9)) (.fork (leaf 0x15229c52889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x2102202402803004)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ca35462845)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1c22844e891) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x128820))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1de33c6388f)) (.fork (leaf 0xfe1dc39857) (leaf 0x120890))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023c4688b1)) (.fork (leaf 0x1da2f4568a5) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1b62744d81b) (leaf 0x130830))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xda1ac1682b)) (.fork (leaf 0x1f62ec5983b) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(start h 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1a631c61883)) (.fork (leaf 0x1ce1dc33827) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1b235469895)) (.fork (leaf 0x19a2744688b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1762d459893) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1a233c6388f)) (.fork (leaf 0xfa1d439855) (leaf 0x11e88c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1da394668ad)) (.fork (leaf 0x1762b45582b) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1422644a889) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x7a0d40e815)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1b232462889)) (.fork (leaf 0x1de1bc35867) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1de39c53867)) (.fork (leaf 0x1ca29451825) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1be35c69857)) (.fork (leaf 0x1a625449883) (leaf 0x12a824))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x2023fc7e881)) (.fork (leaf 0x1722dc53897) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c2344678c9)) (.fork (leaf 0x1021f43a85d) (leaf 0xd159b244))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1f63cc698b3)) (.fork (leaf 0x17e2bc5382f) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ba2744d81d) (leaf 0x106605262))) (.fork (.fork (leaf 0xe619431823) (leaf 0xbe16c2784b)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2023045e8b9)) (.fork (leaf 0x1ce1dc33863) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1e639471863)) (.fork (leaf 0x14227c4b88f) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e635c698c3)) (.fork (leaf 0x15623445883) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3603c0600b115c2b048030) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1d22c454889) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1b235464859)) (.fork (leaf 0x1ae27c4b893) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x14620c11803)) (.fork (leaf 0x1822e45b839) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ce35c638c3)) (.fork (leaf 0xfa1b43582d) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1c62ac51883) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1a224446889) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1722d44a835) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x106a0b) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1622bc5382f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 88 [87, 86, 96, 72, 120, 24] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1aa334628c3)) (.fork (leaf 0xde1b435863) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ea39462865)) (.fork (leaf 0x1822844f899) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ba3646a895)) (.fork (leaf 0x15e2444788b) (leaf 0x12781e))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x112a23)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x19e32c6388f)) (.fork (leaf 0xf21d42a835) (leaf 0x11f88e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1de39c6786f)) (.fork (leaf 0x1131ab) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1b634c6585b)) (.fork (leaf 0x17627c4e89b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x10615d) (leaf 0x1422741081d)) (.fork (leaf 0x17e2ec5983b) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x19e3346588b)) (.fork (leaf 0x1021c437831) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x16e2bc548a7) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x16a2644a893) (leaf 0x12b826))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x85)) (.fork (leaf 0x16e29c4b837) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c234466891)) (.fork (leaf 0x2022043e861) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x17a2844e81d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x1b23542c855)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x18c7112ae)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1ca19431845) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x2023846f8a1)) (.fork (leaf 0x17a2744681d) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ae35469853)) (.fork (leaf 0x18624c41803) (leaf 0x124898))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba334658c5)) (.fork (leaf 0x1e61d439853) (leaf 0xb8569236))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1d239c72869)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1aa2744c895) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x7506a)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1ca354668c5)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1422744c821) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3544a855)) (.fork (leaf 0x19e27c4788b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1111b3) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1be33c6388f)) (.fork (leaf 0xf21dc33857) (leaf 0xc8589310))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023c4768b1)) (.fork (leaf 0x1622b45282d) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1b62744d88b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x620bc1682b)) (.fork (leaf 0x1f62ec598ab) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(bitC h 24 1 2 (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1a631461883)) (.fork (leaf 0x1ce1bc33847) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1da3a472865)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1141d3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf21d439835) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1762b4558a3) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1f637c6e8db)) (.fork (leaf 0x1722644b889) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1822e45a8a9) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d232463889)) (.fork (leaf 0xde1ac3384f) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1b235c4b857)) (.fork (leaf 0x13625449883) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1ea2d44a835) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1a233c66891)) (.fork (leaf 0x102a03) (leaf 0x122894))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1f63cc718d3)) (.fork (leaf 0x15e2ac4782f) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x13a26c4681d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xbe15c27847)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(bitC h 40 1 3 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2bf)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xde1a433847) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1e6394718c3)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x11e23445883) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1822c456891) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1da3446688d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1d22a452889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1c23646a859)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x11620c05803)) (.fork (leaf 0x1822e45b8a9) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfa1b435865) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1d239c63867)) (.fork (leaf 0x15629c51883) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1b235c69897)) (.fork (leaf 0x14224446889) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x110a1f)) (.fork (leaf 0x1722d452895) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xee19c2b837) (leaf 0x121812))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1f63d479873)) (.fork (leaf 0x1622bc5582f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1c23746a89d)) (.fork (leaf 0x17627c4d81b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(start h 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d21e434867) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1da39452865)) (.fork (leaf 0x1c22844f89d) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1aa34c4a855)) (.fork (leaf 0x19a2744680d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1a233c4784f)) (.fork (leaf 0xf21d432855) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x109147) (leaf 0x1fe3bc738af)) (.fork (leaf 0x10f1ab) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f637c6d85b)) (.fork (leaf 0x13e2744d893) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xba16c0e81b)) (.fork (leaf 0x1f62f45d89b) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x19e334658c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0xb4561234))) (.fork (.fork (leaf 0x10413f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16e2a4538a3) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ae31c4b857)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x2023e460881)) (.fork (leaf 0x17e2dc53837) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c2344668c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x123896))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1be36c6789f)) (.fork (leaf 0x1422744681d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xbe16c2b853)) (.fork (leaf 0x17a2d45689d) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2b7)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1ca1d432845) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1e639c728e3)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b635469853)) (.fork (leaf 0x19224444809) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1e22c457891) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba344668c5)) (.fork (leaf 0xe618c29833) (leaf 0xba56d236))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1722a453889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23646b899)) (.fork (leaf 0x13e2644b893) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x2402803004003004)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ce324638c3)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1de3a473867)) (.fork (leaf 0x1c22844e821) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x12223c46889) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be33c4784f)) (.fork (leaf 0xee1cc33857) (leaf 0xca58d240))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1b627c4d893) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1f62ec5583b) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(start h 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1c632c61883)) (.fork (leaf 0xd219c32849) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1d239462865)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ba35469855)) (.fork (leaf 0x15a2744888d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1e62d4598a3) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1de37c688cf)) (.fork (leaf 0xea1cc32855) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1762bc5588b) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f63746d85b)) (.fork (leaf 0x1b22644a889) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x13a2540e815)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b234464889)) (.fork (leaf 0xfe1bc3582f) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ce31c53867)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ae34c63857)) (.fork (leaf 0x1a625c49883) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x2023fc70881)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1a233c64851)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1f63cc59873)) (.fork (leaf 0x1de2bc4782f) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x17a2844e895) (leaf 0x107607262))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1a233c2884f)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023045c8a1)) (.fork (leaf 0x1ce19c31827) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1e639c718a3)) (.fork (leaf 0x13e26c4b88f) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e636c698c3)) (.fork (leaf 0x15623c45883) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1101b1) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1f23a472869)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1f23646a859)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x12222408809)) (.fork (leaf 0x1722dc54839) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ce33c63847)) (.fork (leaf 0xe21bc35867) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ee39c718c7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1be3646b857)) (.fork (leaf 0x1a228448889) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x2023f47d8bd)) (.fork (leaf 0x17a2d452895) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021e43b839) (leaf 0xce595242))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1f63dc79873)) (.fork (leaf 0x1de2c45788f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ba3546685d)) (.fork (leaf 0x1422744d895) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xce19431823) (leaf 0x1722dc1c837)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ca354628c3)) (.fork (leaf 0xda1ac3184b) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1822844f891) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b235462895)) (.fork (leaf 0x15e27c4888f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x2023e4748b9)) (.fork (leaf 0x1e62dc59893) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1be33c6584f)) (.fork (leaf 0xfa1d42a835) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1de33c5786f)) (.fork (leaf 0x15a2ac5282d) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1b634c4d85b)) (.fork (leaf 0x13e2744d81b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xda19416825)) (.fork (leaf 0x17e2ec5583b) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b6334658c3)) (.fork (leaf 0xee1d439863) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x16a2744a893) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x87)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x12622c41803) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1622bc568a9) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x17a2744a88d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xda19431845) (leaf 0xda1ac32863)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x18bf102ae)) (leaf 0x1822fc5789f)) (.fork (leaf 0xca18c22825) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023846f8d9)) (.fork (leaf 0x1ba2744a81d) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ae35469893)) (.fork (leaf 0x14624c41803) (leaf 0x124818))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1822c4578a9) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b633c6588b)) (.fork (leaf 0x1e61d439863) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1b235c6a859)) (.fork (leaf 0x16a2744c895) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x6a054)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1ca354648c5)) (.fork (leaf 0xd618c2582b) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1c22844e899) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1aa3144a855)) (.fork (leaf 0x15e27c4788b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3643c85d0b416628849032) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x19e32c4784f)) (.fork (leaf 0xf21dc39837) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023c4778b1)) (.fork (leaf 0x1da2b45582d) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1762744d88b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762cc5589b) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 62 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 89 [90, 93, 81, 73, 121, 25] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x18e31461883)) (.fork (leaf 0xde19c23827) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1da3a4728a5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x10f1d3)) (.fork (leaf 0x1962ac45883) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16e2d459893) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf21d439855) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x109145) (leaf 0x1e23b4728cd)) (.fork (leaf 0x15e2b45588b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1101d9)) (.fork (leaf 0x1422644b889) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x19222424809)) (.fork (leaf 0x1f22e45b839) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b232463889)) (.fork (leaf 0xfe1bc35867) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ee3646b857)) (.fork (leaf 0x12e25449883) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16a2944a835) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e2344678cd)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x122814))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17e2bc5582f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ba2744d895) (leaf 0x105603262))) (.fork (.fork (leaf 0xd619431823) (leaf 0xea1942a845)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2bd)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ce39471863)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1b635c698c3)) (.fork (leaf 0x1922a444809) (leaf 0x12589a))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1822c4568a9) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1da374688cd)) (.fork (leaf 0x1e61cc29833) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1722a452889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1c23646a899)) (.fork (leaf 0x1ae27c4c897) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722dc5a839) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe21b43582d) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1d239c638a7)) (.fork (leaf 0x16629451883) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1a224447889) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x17a2e45a835) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfe1dc2b837) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1de2c4578ab) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x720dc1a833)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(start h 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x19a324628c3)) (.fork (leaf 0x1d21c434867) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ea3b472865)) (.fork (leaf 0x1822844f89d) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea35469855)) (.fork (leaf 0x19a2b44e88d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1762dc59893) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de3446784f)) (.fork (leaf 0x1ea1d439835) (leaf 0xc4581300))) (.fork (.fork (leaf 0x101147) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3543a85d0ae1582ac5102a) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1be36c6585b)) (.fork (leaf 0x1b22e44c889) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17a2ec5583b) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1de1bc3382f) (leaf 0x11a804))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1a62cc49883) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x2023e470881)) (.fork (leaf 0x1ee2dc59897) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1a233c48851)) (.fork (leaf 0x1021fc2f83f) (leaf 0x123816))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x17a2844e88d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822f45689d) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 117, 21] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2b5)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1ca1b432845) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1b635469893)) (.fork (leaf 0x15224444809) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1822c457831) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1da3346588d)) (.fork (leaf 0x1e61dc39833) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1622a453889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1b235c64859)) (.fork (leaf 0x1aa2744a815) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x610a212422843084)) (.fork (leaf 0x1822e45b8b5) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x19e324638c3)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1de3a4738a7)) (.fork (leaf 0x14227448821) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19e27c4780f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1ea2d459895) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1de37c6784f)) (.fork (leaf 0xfe1dc39837) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17a2b45282d) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x17627c4d893) (leaf 0x1308b0))) (.fork (.fork (leaf 0x10aa13) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1f62ec5589b) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(start h 2 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1a632c61883)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d2394628a5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1b235469855)) (.fork (leaf 0x19a2b44688b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1a233c6384f)) (.fork (leaf 0xfa1d439835) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da3946686d)) (.fork (leaf 0x1762bc558a3) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f63746d8cb)) (.fork (leaf 0x1722644a889) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xba1540e815)) (.fork (leaf 0x1f22e45a899) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d232462889)) (.fork (leaf 0xfe1bc3584f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee39c63867)) (.fork (leaf 0x16a2b4548a5) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ae34c63897)) (.fork (leaf 0x16625c49883) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x2023fc78881)) (.fork (leaf 0x1722dc53837) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e2344678c9)) (.fork (leaf 0x1021f43685d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1f63cc69873)) (.fork (leaf 0x15e29c4782f) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1c237c6789f)) (.fork (leaf 0x1422744a88d) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xde1ac2784b)) (.fork (leaf 0x17a2ec5689d) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2023045c8b1)) (.fork (leaf 0x1ce19c31847) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1e639c718c3)) (.fork (leaf 0x1be2844f897) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e635c69893)) (.fork (leaf 0x19623445883) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1ea3545a875)) (.fork (leaf 0x3603c0600b115c2b054030) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1d22e454889) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0x1f23646a899)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x18620c21803)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ce35c678c7)) (.fork (leaf 0xfa1b43282d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1de39c71867)) (.fork (leaf 0x1c62cc51883) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x16228448889) (leaf 0x129822))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1ea2e45a835) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021e43b869) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1de2fc588af) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ba3546689d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x103e00260))) (.fork (.fork (leaf 0xce19431843) (leaf 0xee1cc1b833)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 88 [87, 86, 84, 96, 120, 24] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ca334628c3)) (.fork (leaf 0xde1b43584b) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1c22844f899) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ba3646a855)) (.fork (leaf 0x19e2444788b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x2023e47a8e9)) (.fork (leaf 0x16e2cc51833) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x19e32c6384f)) (.fork (leaf 0xfa1d432855) (leaf 0xc658523e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1de39c5786f)) (.fork (leaf 0x1622b45582d) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f636c6985b)) (.fork (leaf 0x1b627c4e89b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x7a0d416825)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x19e3346584b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1aa2644a893) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x7)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e234466891)) (.fork (leaf 0x2022043c841) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ba2844e81d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x10a163) (leaf 0x20238440861)) (.fork (leaf 0x17a2b44e83d) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 89 [91, 81, 25] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 94 [86, 78, 30] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x18ff1862e)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1ca19431825) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2023846c8a1)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b6354698c3)) (.fork (leaf 0x18628c41803) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1622bc54831) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x19a32c6288d)) (.fork (leaf 0xee1cc31833) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ce2dc53827) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1c23646b899)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12c828))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x79072)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ca33462845)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1822844e891) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19e2bc4788b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x16a2cc52895) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1be33c6384f)) (.fork (leaf 0xf21dc2b837) (leaf 0x120810))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023c4748b1)) (.fork (leaf 0x17a2c45682d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1762cc5583b) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 63 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x19631c61883)) (.fork (leaf 0x1ce1bc33827) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x19a2444688b) (leaf 0x12681c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1762d4598a3) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1be344678c7)) (.fork (leaf 0xfa1d439865) (leaf 0x11e80c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1762b45588b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1be3746d85b)) (.fork (leaf 0x1b22644b889) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xde13c1780f)) (.fork (leaf 0x1822e45a899) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1a232462889)) (.fork (leaf 0xde1ac3382f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1be35c698c7)) (.fork (leaf 0x16625449883) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1a233c66851)) (.fork (leaf 0x104a07) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1f63cc71873)) (.fork (leaf 0x1de2bc5582f) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1c237c6d89f)) (.fork (leaf 0x17a2744d81d) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe619431843) (leaf 0xee19c2b847)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x63e)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1e6394718a3)) (.fork (leaf 0x14227c4d897) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1b635c69893)) (.fork (leaf 0x13623445883) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1e22c456891) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1da3746688d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e23a472869)) (.fork (leaf 0x1722c454889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1f23646a8c9)) (.fork (leaf 0x16e27c4b893) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x12620c09803)) (.fork (leaf 0x1822e45b899) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ce33c638c3)) (.fork (leaf 0xda1ac3282d) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d239c53867)) (.fork (leaf 0x1662ac51883) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1b235c69857)) (.fork (leaf 0x16224446889) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1141fb)) (.fork (leaf 0x1722d452835) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x121892))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1622bc5388f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1c23746689d)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xea1cc1a833)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(finish h)⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1ca324628c3)) (.fork (leaf 0xf21a432849) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ea394628a5)) (.fork (leaf 0x14227c4e821) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x13e2444788b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1762dc59833) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1be33c658c7)) (.fork (leaf 0xf21d432835) (leaf 0x11f80e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1de39c678af)) (.fork (leaf 0x1121ab) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f636c698cb)) (.fork (leaf 0x13e2744d88b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1f62f45d83b) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1b633c668cb)) (.fork (leaf 0x108a0f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee35c4b857)) (.fork (leaf 0x13a2644a893) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x5)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e2344668c9)) (.fork (leaf 0x2022043e879) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ba2f45089d) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xee1cc2b853)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 103 [101, 99, 111] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(bitC h 20 1 2 (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2b9)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ca1d432825) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ce394718c3)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e6354698c3)) (.fork (leaf 0x15226444809) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1622bc48831) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da344668c5)) (.fork (leaf 0x1e61cc31853) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1d239c64869)) (.fork (leaf 0x1d22a453889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1b235c4c859)) (.fork (leaf 0x16e2644b893) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x640a813024043084)) (.fork (leaf 0x1722dc5a899) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x14e29451883) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x14224447889) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x17a2e45a895) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1de33c4784f)) (.fork (leaf 0xee1cc33837) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1ee3d479873)) (.fork (leaf 0x1622bc558a7) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ba36c6689d)) (.fork (leaf 0x17627c4d88b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1622b41882d)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(start h 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1c634c61883)) (.fork (leaf 0xd219c32829) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1d239452865)) (.fork (leaf 0x14227c4e899) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ea354698c5)) (.fork (leaf 0x19a2744888d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1e62d459893) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1be3446784f)) (.fork (leaf 0xea1cc32835) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1762bc5582b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1be36c6985b)) (.fork (leaf 0x1722844c889) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xea1541a815)) (.fork (leaf 0x17a2ec5983b) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d234464889)) (.fork (leaf 0xde1ac2782f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ae34c4b857)) (.fork (leaf 0x16626c49883) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x2023fc60881)) (.fork (leaf 0x17e2dc598a7) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c234467891)) (.fork (leaf 0x1021fc3b83f) (leaf 0xd259d338))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1e638c69873)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ba2844e895) (leaf 0x10760740c))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xb215c2a853)) (.fork (leaf 0x1822f45a8ad) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x202304588a1)) (.fork (leaf 0xee1bc33827) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1be27c4d897) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e636c69893)) (.fork (leaf 0x19623c45883) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x103145) (leaf 0x1d239464869)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1b23544c859)) (.fork (leaf 0x16e27c4b817) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1322240c809)) (.fork (leaf 0x1f22e45b899) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x19231c62889)) (.fork (leaf 0xe21bc3584f) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ce38c638a7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1b235c63897)) (.fork (leaf 0x1a22c448889) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x2023f4768dd)) (.fork (leaf 0x17a2d452835) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021e43a859) (leaf 0xced96242))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1de2c45782f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fa3746a89d)) (.fork (leaf 0x13a26c4a88d) (leaf 0x131832))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1822f45d8b5) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1aa334648c5)) (.fork (leaf 0xde1ac3184b) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1c22844f891) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3646a895)) (.fork (leaf 0x19e27c4888f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1de33c6588f)) (.fork (leaf 0xea1942a835) (leaf 0xc758723e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x114a27)) (.fork (leaf 0x17a2b45588d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1f636c6589b)) (.fork (leaf 0x1762744d893) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x15a29416825)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b63346588b)) (.fork (leaf 0x1e61dc3a873) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1aa2744a893) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x5702e)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ae354698c3)) (.fork (leaf 0x14622c41803) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1622bc56891) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1fe37c6789f)) (.fork (leaf 0x13a2544681d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xea1cc32863)) (.fork (leaf 0x1822fc5d89f) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bbc61b86f087b723844718b9287a7182c612860883e304cc1be821703e222621dbcb8703460eda1e8c9db13c62e0c173839a879f07c410b43cd91a6315446843cb8fd60eca1dcc23917010bbe1778b82876f12bc24d4235846a2e021d9c9cf0b8e182a1d8c683041d0e3e5c0824b035208ea1c5cb7f0d021bba1c4c36506c2084a1c2cab7157205ae0b58b7e86ff235462888d886fb239446f821686bb0784508820e86a714c4472889e868b0fac2678494860325f41a242ff85fe0c0410642ef85de25341a2c981042d0d0e5bf86f918661bca19bc4d109290cd64218a81147d0cbe47f8903041d0c9e24a82f985f60be410642ef970625240f8894c85db0bbc176820c864b401c80b428d851a39f218ec28d1cf50c661468e78862f0a3473b4315851a39d212fc25f1b250c4e12f8d908623097c6c7430f84be3632185c25f1b15098e1318d84860f098c6c142eb84c63602172c2631afd0b5e1318d7c84e709cc6b342d384e63592167c2731ac50afe1398d60857b09cc6af42bb8016355a15cc2871a190ade1438d0a856b0a1c68442b3850e341a158c27919d509fe13f8cda855b09fc66c428185023332144c281199509d665e828904ea32ba155c28919550a8e5bf86f9182e1bda150c2f504190a7e31e863f17250a764208a8114810a6e4208a8110e50a661128581121615d214bce8f10ba3a42146ce71000239ca141c78b0f1a1e3c3c8821704fb23e447d8b9282cf059c5bf427b80ca016a13bcce319ca01ce2c58073170509ce6ad82271ab9098e6bc86871af509866b48bbf1ad5097e6c3822f1b1102ee6a58d491772349a005c00b1a72351a005c28d01760a1c68782851a020a0c678827f19c2098c130827304ee09ec12f800b202a404c638400b801631fa12fc25f191909ee13d8c9684ef09dc652427384e632d2130c2611989098e13e8cd281770a1c142827904fe0a046918d251a26343467e8cff19ea33b466d8ccd052e09d41318cad195e32a464e80bb19350a5e65e861d19710a36143828504f234d469b8d270516347c6868cff19d6338c5d68ce48517349c6888bb71a250a261448c990436326a144c26319390a1e681822d1a090a1613c828319dd09e6142828704f209d41318cbf198232e46568caf1952327405c8c9a850f0a04667428584fe3372141c283050209f4668428384fe337a140ccc70006332213fccd5044a335a13ec26104f2330a130c27304c232ca139c27704e6328a13bc27b04ee325213dc27b04fa404c8088c6e84fb002c63e427b84be322a13cc26104ea32c2130c27304c23282139c27704e6324a13bc27704f240448078c6c84f3002c63d427784be322213ac26104c6327a130c27304c23242139c27304ea403c8068c6a84eb002c63c427384be321a131c261191e098c139900b2012319a139c00b18e9098e12f8c8284c30984131900d201631a2131c00b18ed0986642825f96f63202005cb7718e500260048c0b001509560048c09001509360048c070015090e0048c05001508fe0048bfb0015001e0048be1001500160028ba3000d08be0028ba1000d08b60028b9f000d000e0028b9d000d00060008b9b0005089e0008b99000508960008b970005086e0008b950005085e5be8b79171d084e5bd8b771719083e5bc8b7d171508365bb8b7b171108260058b710011081e0058b6f001108165ac800a8407282400541ff940e002a0fdca05001507e6438800683ef21bc00341f590da001a0f9c86b000d07c6434800683df219c00341ed90ca001a0f5c863000d07a6430800683cb217c00341e1905e000a0e6c82d0005071e4158002833720a40014199904e000a0cbc81f0015065640c800a83131a6c00341878d32001a0c2c697000d060e34a800683031a4c003417f8d22001a0bec68f000d058e346800682c31a2c003415f8d12001a0a8c65b0005053e32c80028293195c001413b8ca6000a09cc651000504de2d98006826716c4003412b8b5e001a094c5ad000d049e2d48006824b169c00341138b4a001a085c5a3000d03fe2d0800681fb15cc00140fb8ae2000a07cc56f000503de2b6800281eb15ac00140f38ace000a078c563000503be2af800681db157400340eb8ab6001a072c559000d03862ab800681bf155400340d78aa6001a06ac551000d03462a78006819f153400340cd8a46000a064c5210005031628f80028183147400140bf8a36000a05ec519000502ee28b80028173145400140af800e144c00240a9800e144400240a5800e143c00240a3800e143400240a1800e142c0024091800e1424002408f8006141c000408d80061414000408b8006140c0004089800614040004087800613fc0004085800613f40004083801213ec005408189de002203cc4e9001101de26f800880eb13740044069879a002202cc2bf0009015e15e800480ab0ae40024053856e0012028c2870001013e1428000809b09fc004404b84f20022024c2770011011e07e8004808b03ec002404381ee001201cc0f5000900de0608000806b023c002403381160012013c08500090096041800480470204002402180a6000200fc04d000900760028023000d006e0028021000d0066002801d000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x108a17ecb8705fa0cda14dc00505350d161a28b868bb3352c31b8d4885331764394829884772e042498bcb047518760a08bbb0285127624e8b868c371bcc5bf46198df22dfa24dc49b170d125624a8b868c2f12745c34609800e2082303c6f516fd180e37b8b7e86530ca45c14601800220c22fec24d168113b6002887284ab095427645f78fae2e022f9c7d3170117be4a78b828bdb252c5c1428f80020a3a2f5c94d170508fe11f8a0a8187089c061432b86562e0a196c32d17050cc61988b8287ab08fc1ea45e9845e1a7223dc22500b500a610d802882db05b45bf4243848611ea0b4c16916fd11362268b84888f111c5c2444988922e122f3c2270cb9113e2278b848bcb09545b1400980122d9a2f1c7d91701125e24b8b86847b08f45c045e1844a15d22efc7db170117763ea8b8089eb1f445c042cf801213d2140c2cf0502354c6a486371a950a0669c82808b932e043e98c3b0fad0b0e16182c9041917063f285890c1d16d66e487011b9516ce4fa887711b116c61f1820c8b5f002427a45ad9326266c5c945ab889a2e122b0c56119750a061408d408aab15547ed45a98aaa3f6213bc27719cd153e2a78cf68b4f2e0c42289dd129114de3788b7e85d302740d382e8875f2e0c1d7884512a10ba611282e90a6d169670c87931c35168e79289831e4d168670c87991c35163629a88a08b171c3c0c98217000a084a2bcce57102a39522bbce271c322f7470d45739dc2239c7714571932a2e4a2b7c59f00fe1df22b6c399176a0e822b5c80b0fa115a62e987d08a430df4290821682df05bc5bf456785b60e7a2b2c97f12f62e4a2b1c3a5077a0e82292cb810222092411e442f88de041c22843c78a56226a1a7cb81049e124a11bcb81049e08dc169c1bd0376083215dc3c7056f167431042b1885e2e1a145cb7f0d0a1392143c11109250a1606d8259027d09e606f80ed113109ce10d852484c70d3c78a42618cfa1e343c0425f9216241c107400b84c20b4c12f826304fe35dc13982b70562002c13c8285050e355c6ac828b0576344c6a585dd19c90aee6758cff0576344c6a5861719e90aee6868cfb1a1634846988d391a850ac61588d1b057602ec69642b7857602ec15b8d311a8a002c6ac42d3822e3682130cdb31b620b4c1308da285a709fc6b9830706260ad608b8d9e84ff0b4c15a82811a8a09fc15b8d32856b35541408d391a810a0613f8d2f1a5a0a2c13a8d1684ff09d41588d1c84eb0ad42b1856504fe0a042b082748acb09dc67445638a9e33e22b0ccb70a9632e22afce63000e39922aece9d000a3a7a2adceab10f63ab22accf5314023d522abcfad15563eaa2aacfd709663f522a9cff704aa3fe215ccfff0012400215bc2b11a420ae42a7828519f90ac615b855304ee0ac22a9c54f19f5045e6ca8d97022e2e122a8c685100a1e1210fce19043e386a2a7ccf30b3e33d22a6cd491a96192c32282168a773b6c7768eef1dc23b8c76a8bed1d9914de033805a8a5b21fc4e785291135148e15482c3051d148641f88a28a3f12cc24e451d8f1e1e341be451b91d223bc10b45198b22188c09587828a2f2dfc379850f01df03bc10b4515948231345214513824a04cc3114511928e2e0a287cb7f09ca0584379450d96fe204433f84e48a1701f410945099e4a3c9c23c899d17050a8617882a0893312645c345079016188202ac35100aa0d5a0afcb7f02be05fc37844b389662e1a282c62509f2140e31882168a03041c0d0c0d302e6051204bc1a100b5024e0498097041913fe1fb83f5041913f62298459172113ee5c1894d189a253a27cc6250216188227bc949170513ce25683df093d13c63238649172513be5418a7f14fa2a0410b86410c862e4a275cf91150a3e4a274c999133e085a273c19703fe2e4a272c6ef16fd138e5c2844d17d6111a270c9e513e62e4a208c4d10821137e2bf860a89bb1ccc39884db90fa083a26ccbc302d9135e3cf8b9289ab0df444e44c79b9e3792105ce190416386a262c9f5138912ee2c887828973305431544b797021a843ed44b5970a0fac232848a894f25445c144a181e604ec107443190b62adc1e643d987b210c21e7cb8507d6119c24541f1879e07c43044493846e2e02248ca7318a229da247c6650cb911165c2844517fa1122245c4451709122607f81270c4d12167df82431f81120e5ec823687f72e0413583fa88ff0f7c24e44799e4a0d9c79344779f223e4c5478a91042d11d610b883f12a111ce16f849888e30e745f8839888d33bfc78844639ebe08fc7b044359fc210d222ec9f508b70bcc1cc445587d61252225cbf3093510de1ef84968817102c7f5443588163fa2219ca7f14fa2e4a218c4ad093910be24e8bd7092910ae215862683e707cc0fb889884732e0411c8bd5046910b60f281e9113110ae6098628885321145c144278f1a1e1a1e7c129079e085a212ca010a921012211c5b50ae910863368216883f12c420dc1a309310f3e1e781f511311066393865c882b12c424c44079666101a1e7c129079d104e10b837d10ea20cc44f44118346127a207c89b18aa2262205cfe5049a3f9a201c5490805101e342877c880b188461286228807202c2dc862088031fac2dc860a87ff2fd41cd43fb970206d411a43d1939e0f420b8c17116fd0fe60d4823687cb04ac0c0821687bb) (ReplayFast.packedGroup 6 0x10be22b842e8fe32e0c4228b1909ed1f5e3eb8b848fdf14cc554889a8fc316642f0445188be11423edc9db0a6616243fa860a8fb32e1408f848a8faf047c237848a8fab1a142ce8b330ef91f4e5c185870e591f4631785830c1d1f3e380871c8f971f8c25b47c9812a026410647c1957211223dfcab908de23423dec20f0ef209ca3ddc1b9036e1afa3dbc67d0f091b1e0da86c68f6b167c31047ad957211223cdc141177a051a35ccb8709a20ac205bc37d0f361ae205ac0b7016a2e423d5c6af022213d23d4cb8709a2107a3d3cb870966068c24c47a589ea30e42fb479f835e06b435f47998b2218bc316479396fe2adc145477b8a5209ca3bcc6ad0d56083a3bbc6f716fe1dd635784468ee30434106476f8ffe203c219476b89f2189407687008eab09ac120451791a223540f485168d4b1a9c352820e8e8b14ac13942f5819603a4061409785ea025404b4743819604040614741845e0e2239fcb830b022c64396473d8ba61f943178583139e183a39cc1130256189a39acb19108a28fa397c6a5091d1cb65c188450d511cae2c2862f0c1d109e33e84268e4b085c1be885111b51c765228a4310821c6e33782168e33271c4e684328e2f283c508820e8e2b20ec300470b8b221e3c384c787186a1e0a37cca0f0df11b1e04d86c68e032a04541821689b320ec31f416b96fe13640b546f9907a18fa37bc447179a113a2d8c3e10b611bd6012821284d309a41388b908de700b404c810500510f661ec8b868de32e1c258873709311bbe5c384b1035e126220fc41f170d1ba65c384d1092a1b8e0dc81b704191b7e5c384af035a125a36ec7ff0fbe17da36dc17302ee0e2236cc13d178a04fa365c1470d9305cc0bb82128d8f09ac12781030481025e03f8063012d1b1612c80cb027d1b0e2e585e0876b0ed44ee8b828d7f0b2c166820c8d7b01bc5c146b987b61e541be46b790aa18020e6c199039a29ba35ac1e1033629ba359cf2f1e6211e478c8f031e111aa65c189c909ed176e5c086ad0bb613d2351cf071e2d1a7e7728ef8852f0a5c768469d9d7a3b422afcebd1dad156e2af855a8c93387c71a46479c3e38ea322c30b1c11190e6fa8e088b1737d470742d785ae379208bc1171b8115e66d38dc08abb045c6dd43159b4e36ea172c2ad0af23b9a156c2970aba3b4a14bc297055a0b9418a8e86852f0a5c75f42ad8ac20ab43248e4c8ac3155c3238e368aaf15543228e208aab0c2c3218e0a86170c2c2b08df686170b5c2ab8de685af0af41858dd0857b045c16b8dbc84f7089400982ed04f5045e15e81171b51154e383818b0b1510663558a11044e1a0433384188a9f2afc35c431396aa268a13ac27506250a2613a8d3d0512154c6a842bd84ea0af42a78d3e890b12142aa464b8c96155234dcf8f1f391a667c68f9c8d2f3e3c7cd46959f1a3e6a349cf751f051a467ba8f808d1f3d0c18c468d9e463cd2345cf211e691a267918f328cef3c8479946759dfe3c4a339cf011e2119ae76e8ef08cd33b7c77846639dba3bca32fcedf1de519761888ec8851b3904146465b9c860a3232cce171c55195e70a8e2a8cab385c71646539bda3802328cdef1c05002e0058ddc8c9f002c6ed43139a7a0af213ac31304ea3462189cd151a550ae67f782b8860f3fb415c42b59fda3fca13fc27f1b890aae13f8dc2801709fc0058dc685030aac6d5427f8c9e0ad41898307050209fc6ba464f855636ba326c2ab1b590ae67f882b888173f8c20545559fa215522d4cfcd0b5112167d484848c973e9c242431d9f4a0c722accfa306390c667a88318862f3d3c18b44639e9a118c2ac8f5888c7118c7b245799d9e157614b8eba86233a34188430f9d160c3a175ce8905d5156e74282e4852f0c542ad855d1d060a5c749455d8aba3a822adc55b1d5d0a36729828c857f394415f42b39c9e0aca2afce4b05590c5632483150abe39242bc8e588abf157c73346499c66191e70e86459c0e190e6f985619bc6155e6e6830b9b720b5e08b8da4857b353c14441178aa6045c18582d71ada353415e4117822e36622a9cd3b0a9f34546944277995209da192cca704ed0ae619282b90aa63ff215cc2b920090c96192854f0aa63fea2a7c2b9200512162428fbd0aae3eca242c4851f8d0c7618e8fbb0aae3ec218ec4851f890c6618c85591eb90c662318f68862f0c5c2ac8f5a862f118c7b3431186220c5c14b8e9a862f157475443118ab63ada187c30f06220a5c74c43118aba3a9a187c55b1d690bae175830f052e3a5a187c55d1d490bae2ad8eb285cb0b9417582971d290bae2ae8ea285cb156c758428d851a0b942bc8e6085cb157c73742bf863a0afc2bc8e5e857f157c73642b386320acc2bc8e5c8567157c73542ad862e0ab42bc8e5a855b157c73442ab85560c441408d7105d50aae08b8d9c85130a2418782e5057e35ba144c1171b3509de159854f04ee0ab414482ab0ac119067da8ab91f6d0c9e5c384cd064d15c65c384d1064d14267928f270a1215c231fc0011102215c418457b970204441a743af87560eba2bac2250af615d202dc22500c6016a31ecb81101615a230fca01134e0e7a291c0010a4511fe5c384ad08fd123e113848e89e3089403f805a812f089404b44ef94fa29fc27884ee85c3089403282e100b5137e2df84de88bb280422e4423844a))) (q (q (ReplayFast.packedGroup 6 0x85a528c06f00e61aa2526c9d113920cb2525c0db14750cc61ab8be506a90cae5c1833117560caa524cab114ed232642c88c8948f201c3be4a3994f230cc5394a378fca16243054a27944e2e0251ac00306e2084a519c8590c0128c60658a2f84b2076a516c87d0e290f2e29983ca944f20142ed4a2581b6050a3f4c7e30fd20502510c5731dd1287645180e503ea085a3f0c5cd0fc1286e5c381b5066d28664ed89e317060b6c1d0419385b6026c1e08966831737246e5818b0326084a281c62f0a05285e09f8039028128563128c1f0c51010e0ed804303bd28362a48624941701fc1704437970e12b421b410f821e04fa4d3cb8714160fdc4d384fe94172e1c258849b0c2e06b417649a785da1bba4c7cd39017526362e786a70a8a1d124a6cb7f156e0e2c49a83cc865312c4194422f845e085a415cb83129a17b2320c6411f161a6c4d3882a906316e42ef43258c8226344c78eef1dfa3ba44184281864a36dc5bf8da311f60a046df8dd28d1f1904415464d931a1a3a231c98d08c5156e192864c8aaf21cc2ad42eb90e60baa13bc32504ee155c71d430f90e60c3a32ec8730cb90aae19282aa94130c94140411784ee0c9408b427f864a09fa156c32510e609dc156429784ee0c9443982968c8b0c9413b86448aab0c9413b855485cb09dc192887305ca3be22aec277064a15722b0c32504ee1582503c277064a155c71a42d7864a09dc16b42bd864a09dc15e40bb864a09dc05d430b864a09dc1858e0e8ca7002c329465180161942325c6410c9512163208484863b190418e45598c821562349c98f0d251a464c78690862f263418b4319931a3d1418c4a05931e3dc2501c98f1ee504762df85c3041d007e09f801f0289046608c811d041915ae2b58b8093fb04445c249f9814614f428242af855e0d420e6c2170e02214453a40c58e621ccc5bf88050d0a07341078779018a0a2a4f9cab90915225e42b88968bd717b462485ea81d3119c074816682d305a45e6817093d32e142378121091527962a48ab711a10dce70c821d1c350dae1b583731721159e1d5856688372e1c268841a93bf352c31b8d4893a734442de8d1292132e0c7828479121126a6135823c934f13ac7cb49719f2225c47c9491593da2712038c06f00e213da25fc4bf12290ae620585a9086a0ae24d1c77f187a1df24cdc8070e6609d24c9c87510f2083a39dc7310e762e04327c09b049608ea1ffc3ff0739002e192864f001623ec6da400b8556002a4c7cf6b14263db2192cd6901b635aa13bc2770a6a0c924c6cf4913c63d1a15ccff50571262e2e685970bc126262da8da2930f00b422b898581b204fa4c1c09b109525d65c18587133e144201ec0fb01ee1882015c03d005600a21eccb87099a0f624b8caa1153e085a4b7c3bb074514662c885190efa15141d8496b8b3e16741aa45d1940227c41ad42738ba2150c1394833906621343004931926229da4b3c3ab074521264e4884892bf00b4014495d8c4e03443104959842e1c7442081f711452556318852f1002306430649518c6618d45c9494f8c5e1644315494d9836129a4a5c2170a7e14124a4c62f0b22189a01dc02b007600a24a3c3c114020df44388724927722844518535155604fa211c597084524e644e81ef113524de2ce840487bb0f745bf493590ae083a0b1c1630a6d017603d805c926307b4537492d8c7618e45c949299702093c08883b8924f2e14088891f88ae111a48ec2c50cf30f042b642a396fe1bf433c82a290633bec7878f1d1061246e1be82171082228a437c86f11451e262ce878890c32e04135886092331bf410b4835906a180248ac06f1175244609380ff0c45243e70c879d1c35242678484bb9e323caa144c37d0a3a12ea13ac5970ef902ee13a80bb051124067608ed491f737240bd8dca91f33c941bb8f2691e32dfc33d8a77030e180a477cf791f0d23ae3d0821681ab2dfc145868501a923a66e4870f1b9523366f88df891972dfc33c8603030a1e1a464c85d06b5231e5bf86790f0a061430148bd8226085a45dc0d903b522e6257849e915f38643d08e1a89d33c942748f26915b1e0c0b1877c914f2dfc33c8787030a14da452c4a7025213da44bc8390c01212642480e483630b1c160820c834f06c40d9820c834b06940d3820c9123235462788d6911f14fc46a48879b921c1c6e548739cfe211c740424784a6091c5c840d581aa180a438ca010a7e0dfa418c68d0d661a3c79f8691062e20c2433c78b10cd21be60888a090db28042a488d490d719bc5418a3a8f6f1e343db48698bce083a433c7911725219678688639e3a3cba02ec05d08f51f5e5c282c50fad218608f823490bf1194227485580821bca427c37d042e213c46d484b87560e6a1a9caa906a520c634a8f73105620be7be882d9f123e5a415c64b0ab2102c2d482b5086a0c1a414c0d701da188a413c78f042d20961378b90904737e470646f78dee2e12410cb8508ce1f62218c5490861207e2c38952903b14ac107481b93f616742a48620903328f40c18a4483131e140c481811475205e2938272902719e43c6878482fb06240be8784901318ac610862490072114072c89b01ca228a23acb8305de0c042c38474900314bc31886108ff72e1408887f9970a115c27147f78c5e164c31347f5970e06a43f9c4b1092d) (ReplayFast.packedGroup 6 0x28f25decb87056206b417c4bb9800e2e425dbce251be2190a302c60511352ece525814697631cdc4e9855d11f6131a5d7c2151721191e32382b2881312cc2048845148901664fa8a0c808f01640238212975b165c4404045808a078a28bc4f90a2d2eae4228b6a97532a547664ba79fba2cd47ef46518e6e37ac32846139c2615da10ec60f181e184a10cc21d0432084a5d1c1a90cb11cde6ef8de1035706ac39b8b809743284c5294b9f970e0b9c21b4b6d970e2db432c4b73970e2dcc24a49bf93b626fa45cc4d111712e7616d87a8935726dc4d584a69107295c7c448819102220c1074b9b950229123b8c1150ee12e663248556972f214446b4b9586b22ec41ad4a3983d207dc51c4b8f87120b7c1994b8d93a6277c50241f983d607e451c4b8b955611225c4c30307312df64e789e307410af64e98d3913be0af24c7c9d3131d2ce66fd8e0d167111ce268847291bb27d446e4b7b95a63b625bccb8313b616242884b77895a0f7c21b8bdb0c2d2dd626882df083d22e61ef82f311712dce5ff8498861b0c341ad4b718e4e1ca41074b6f87be19625b6c1a90e6e2e022f6cb830a2231642f647fb970a0f7c3fd4b6b970627242534b698b3a25e24dfc529114126c64d889bf0c4102d605a86248eab047c3aa4b6794ea314c53b4b6581b6036451e4b638236048417f439d874e0e723eac8110fa90a1e5c08249170206a4143410f805a043a117c371133208ba5b0c03111412d7e2a385c50ef52d765c087e50b912d6e1598e231c711e563ca85e890e7067411e42b390e60aca2abc8730aad0afe43982be8cb721cc32d428d90e60a32156c87305590a5e439829685cb21cc1724a8d8b762a325acc5bb139e2712117c22f04250b7616e82a5854a0a3a5aac35706aa280442e88da8d373e141888f890d361a3c2758f9696a316f440d451793ea145a5a7c4a904a92d2e40886850b22268a26ec87f09b9009e1ad802706a12d261248754968b0dfc29f872496870b14417c46f088919ce7608edb0a76197c77e86731e1a19dc78e8a9d1e5e1a54561882f0d1d2d065608af6967f16e43f287dc967b168c78a48cd9c4e15dc2d288cc9677150c58e48cb9196308c463450f96fe1524405850e91e73b844798ee29673082c711481b9022206a596c4ab04a924fe49f893d1475217e5378c6114e112d65c2885f179212d2177c2ef17052cae00282169653280c18a4a538eea138a177ca5305dd0fbe2a183ee95cf2e0c4be8ae6964f1a0c2f348739c8e0974722427f90e609fc5928dbe84ff09fc6eb4b259b92372c6db8bd11b692c7e77b82f71de92c762e1877a96370b9c4254b0f8ce22114586ca3b18c228f23bac9fd0eea2e02585cab9091503e607c8149041d2c260188259028d2c1e55c846514ed08e640a880704712c162ce895c96072e0440286af09e92c0643f881695ff2e1c17687f290bf0fac42f4afd947e312c5214afb8b96173c1074af982f205d45c845e18afe178257bc11f04812bd66d185791ba6375447d8db50629120e5c0848307712bce598800895e320e412f860095df2dfc2a483ee8eab06743aa4aed900e16e43134aeb9e563cb42d18f150d452ba603781da95cf210c4154ae59702092c04d849295c720ec3f743ef96fe204414543ed87da0fbc5604ae193f624da56fce190432386a32ccb87095e126a32ac6590caa386470d8e1117ba381256ec4ff09292b6e30681270c152b661258ad783520902150c011002e0a8415483c106a1280e69c89d301751dbe385837f06fa02dc33e878514ba29641e646938ede1daa348c43317262c4c51f464d8c9a1a4a18cc3190d250bae18c869085670acc17542ab8556375a439c27f1bb11a4e50186928623280c7bf430f861e21cc1888eca95ab0c3c7634ad3861e3b1218bcf41062d2b0604e8ac0957b028455e4837909a20da565c24b0136047c3aa49f993b62b2a418cb81101620c248bc0a113f1225e43a889681d3046c074486d878221b2438c3c110e118ce2dc87ff0c6618923e5c7cb17011dde3bb8b848dbb1b745c046c38e52160436142f582020bd226cca0f09b109ee006827a8fc3245c3f04ad187c20b7414a85228bd717ac5c1416982d22dfa3d2c7a517011be648386f8959f12cc24c45798ab615e2566cb8709fe125a565c58915892b2629788a0958f13fc1474ac5908a2c644a94ac39e7e0c5a020c04100512b0604f820c957f026c0594abd8e0219bc51f4aad9502214c53949d59262085a11fc9d5047d186607580d10c312a961f383e904192a8604e847a953f21143f74a9d8c9a1a42502c2bd05ae131c47d8db48047008c01281de92333cac231ca051e76118a019c033006a077a37fc6ff12312a6e3998731041d2a5e4238a408be7177462185f2906f1c5c41b8600952b3b845f68ee2921b243416f8b8289b721fc26d449b970e125c5fb849a952727d4548c54911a92a3e4fa8620951b27d44e589c495172e0427a8c270bc52a2670285a5150f38347114a7b8ab220be501882e94db0b9c535c4b1093d181e5bf867b156e14dc61d860694d3244c48b820e94cf386470d85a10f462e4a2bbce290aee381470644f385be13442794a658e0229da52dc90f115e085a0c8c24f028106360c68191172118fe31f820e94af280c7be4a4d8fce2a9c2f246bd93921af45264a538b0a)) (q (ReplayFast.packedGroup 6 0x155a3eec8050e3e1f72004cb2f00112ff6711864697730c043808bb9042d0ace0518bfc84ef09dc1594873970209244394b678b3a2ccc4a4862712ba1c045b38a790cfa214c28144ad895a126a663cb81049206a411e4bfb8a062fec28248bb895e22ea662c6771e3a2a747978ac319873e147bb84eb188d20b634a882c998326042f74cbf898e162a4b1c54309c925864b0896310bd2ee6429884309d92e96599859d10221a144d1486597a6219456144bb89760c5a284cbe5177214220a1c145174a050a140c28117a92bd657a8bd4997b16e44038c8a997716947114cb9824a254a156cb7f1b6e23ec1564c6986fa2a4a0c6c18d042506c60d886788ca3368c504827f0ca22f646fe86551c22389c32d865d0136280c7178af517aa31a2361c5970d8532de41f88df114132d638587b7042d32ce59a851e99632cd45b94caf8ae6316a656c57306492dce5c382f316e503ae07580d10a6d32ae4a8821c8c9319242ab4ca986fa2e5a3cdc79b028e036c51e41f58a5e2fd20f6c85103da29e20f7c85111ae07d40f78952994f349c6d18d3913be2812652ca8110a229e238dc71b0a29328e5c381b516e5328605780a3015207322b4c8070ad1095e0ba8256993f0c447c44245848a0902324cc6b0c912c7e6938da3163d327642b89e48c1702f43054c2d985a182a64dcb7f1b6e23ec2aa4bdd9b462dfc6db88fb18f90d3e5c08093069d28865108bdc99332e0404d834e992f3b546414c958a16082c7114c93851a197462d4c919e4a3c9c647c36d06ea2e42629cecd0ae6314a5d1cba3170d2fbe5c384cd17dd07de6db81651b6907b60fb81ec991b38f415f4c8b8e3e1f942fb422f86ee08ba25ccc0d0a0612e2644cdd317a9321e4748a5a990b154c6e54c738b0231ca641cee917b915d62c7857499030a7c3804c7f8a7e234a63ec315098d31ee0d681af041931e60128035066131de38085148cf30bcc33c41e783ce078a63acf091e3131ce391898a98e31ccc2114c6f8266254a339cf030ce52eee33e8a830cde1e342f441dd83ba2eec0ef4c6d898e37ea635c4c70c8531a66fc8c5a980b142c71184c706e6062a4cfc591180908be4cf822e98cf3ba45ee8f0891e303544784c658e0229d2631cbff18bf001452d4c5d9b92372c0c5822d0e1d316e78a8e11119a38f415f8ad31c1a388c3348ed91c723bb41598bd31d8219d4629ced50649142e6fd850a8573295c7e582b8917b22f45bf4bb7856637ec71c850b9c0a2a247068bb6854f0d6c1ab82a70a15314671c82b2989f131c6fd8e0c80bf01fc278805500be084a626cd271a72277c32242b99f123e5c2ac82b885530aa414747378fca1cda624c4c1094a1262596c25b1659275656082408ac315842ab48f191e22752623c69514ae20b6416868e988b21741a84aeb8a5e2272552cb87154a1962151cb7f100a0a8a3f4cf0b1e322bac2d48f2a84af095c0a0424d8fbe1f9c3f48b93049a2be2291c52304192c0629c8b00988316643614c3d901615ac61f85dc98770eb45c8469d8d3a1a7a426c1eb03ca129a390c7210e46083a1cec3bb073920365c382e716ed012611a8049092500264068008906b213441a4c31981230c219bc2f3066d30e65c08b7116b930de42285108bc31ccc2f04c11986a3042619c2170e0205fc28a483d9b6a20f45bf4c3198223032616c0df0c1d309e4f189cb073517862cd85e0984b28046064c1384ba09242ef483d8aba304a35bc83d0d6d2f2e2c48bca9847055c30e4c1f813e069260dc8f90426306679283711e4d305e0d68bf0917b231c2a88931117a1df2609c4c713122812608c0a301522fd2606c9491295302e051894a946b3c9479388f9146a13a2604c0a1014a2fd2211c57f08451c1e4218b9a8c0320f442b86008c0f2dfc3838606980f20f427b41ed83da235a387c7070e1e085a602c0a9014a140c3158c1512912ffe70c82191c352ff628189170a7a2fee610862a97f327c44e24bf58e0229e424888510cfa085a5f9ce191c452fc606580c297df0bcc158461b81a203ac30d4bed8cfa12423f9cb8705ce1fca0b1c18502c52fa62a28a14978f2f1c10b4be797020914132823c97cb3c941b68f268b8b1714294860a968b0df45a24be38b2e109a5f0c1eb14e9235e46b8c1511b52f7e29782168ef715143bd4ba78e46108a5c6c0d5042d16a623c8f028a470be429144358b5210d24e9c2f312391cde2c487db17a204fa14bc73713a6349c69c89df052d2c7e39b8b8c8ce72c7c5d386728d372e9c34d4a058e6e274c5024641974e1902192cb1f174e0c92347cba70d1d1a7e58f869e84ef274c39b82768ceb2c7c33a4469963e11a208bc9d3022d19164e987370c8915564e987370aa915764e9855c8ac3274c39b8560940f274c39b8a0685af274c39b82d68177274c05d44c78e6e131a185c73713a60c2a329c7370ca5002e39b800b1bda380a205cba7081510d65d3843497bb2c7c77d4bd98e6e37aa5eac7371bd12f4e58f8efc97a3276c29a860a9797276c3f84bc790a21c9460a88d6978b201c2818bc38972189a5e0c54511a12efe5c3861717b6125a1d9c60b076617541cc48278f1a209a172c5b913f61fdc4a542ad8e6e2c7c4e982ad0d3e2ea417242b9974e121415c41518416381209dcb83108a04ec107825f01e61cb209dc13b02a2) (ReplayFast.packedGroup 6 0x104416e469f852e27e458c8b851972119c23789c9108a2ae46968a1307be2af4608869f0b8e170451b813317bd1a7e0838d0887f72e0456083fa852f2e1465c82970d3e0bcc3d484671572041c2dd887314260f7c26882f30f4e1cb42bf84d9108a304437889b5169a2d1c4038c31181a2c8c5418be88de321dc546469f85e61ae214bcb851972119c7cf846f020e2ae46848d2d14260f7c14b82e713ea201c6388c110b8e136443b89c9108a27145a68b471862303459a8b2315061bc44d38be90436251410786610a2a2c9c55187b119550a5e1ef8f77142630447e585c711f6368c4c78579191237c46fc8e05141209fc6ff8e130aee002c32a84d910ee15cc76688451e06330478a82f3194e27d45468c71100e142c3218b4d168e30c460682bf166a30d4591890f15060c3c323866b15aa11a476c8eed17b23c743468be9159e06ac0d481af1c5e13fc5cc821b1d86083c76a8661190621a43598db705d60a5c661869f1a5d34c65518a7d148921ce5c0826b10e534be023831697d3291457e8aa30cc225445f4820e9a5b27d45c28ab9197211bc23381071a120bcc1588b350b8e21dc4e489c5169a2d1c6388807133e30c438b85450b6e1efc1bf8cef8f8a297c6774cc190ee272442289ed10b6330465e88db0cfa0df2684c877108a2e041438cc70352175c1ca8397013a027c40a89f509fe267c6838447124e2d145558d0d150634245224d2b8392070c39b4c13921e15325afc58d0c39179e40286850b8e27243bc8b5f0e2e083c54d85e71826036c0a281470a6a2d0a28bcb7f101627d428b496396fe202c4b14d2995aa3b62692c02f0c3921967768864845f08bc1ab4d2389fe148a681cd0316fd348676a8f770649207e4c0881e83f707ec3104d1f9702044441b4d1d96fe20143568543051521a63bc886895e72d344fb8af29a232e0404d828697c31c5c516820e972b284c1ef8abd17c10b461688b94966f2cdc64a4cf785d633da680cd391a2132e665c8b7f1572347426c88bd1426304468088050b8e267a680cc711a0122f61798c71117934065bf8685100a1de45af80d51536083c6808216917b2dfc3bc88bc9a3b2e146008bee9a372aac22b8a45147a060c50e4d19800e2e4a68bc7011a2b1c5c53b4d1396fe201429780d50eee2aac44d4cc18b0a3302688c9df0ac1343e5bf868501aa180c67682169a1b2aac29649538b0a26044a9441189620b7c2084be197c2085a308c46917b233121acc59f06b109e629782790c2132e65c28b8102222dfc42282870bae027404f839709fe111c4938aab0a5a27d45c08111139221141438cc70352027404f8395102a245c27f8cfb088e2aac6848707148a2a0c38085030b0a32e42154d098e2e1fd46844d0b841e1c5c3338a3c9a1315fc3964d078966126a682c2d3049e0902681c779041e151c402828a8ecf1c7c41387669a0319842f34cff83ae074c09f4cfd85622cd4342885e917b2dfc15886b9166a2014145868501aa151c38b8a9b117933ee2598496860f1a1449842b5856a0c1a650c685197930466088ca099f32e0438f88050bbd281e5608a0699ef0c5c6614cf59582117263fc18b19112eb65d68a8e905327ec2ce880712f20c044148c7e882b0b7c20a4cf38afe13da5dec4cd177a0c9a678c9f116cd186e30d82169477061c51d4cef816e1e12544ca8918a133b6381870517252a864ed8529146d079e0f38aa098071fcc6018c9499d7300c24b4c8b8c862e641b98c8a99d31f944184ce781760c52672ced919c73bb45ec4cdf85e6337a11dcb8104922b0411d4c9585ce1052602cc95180a388c2638005190d26a65c0810313513386258806f03bd1a3e7e58c730d122a7434a868f1f2e3e2452b8ac31e5e3c7c78482f30f523c0a59fc71f167d337e266849495c315244088ae086ef2e046da81f706db040c663418d86ee0db40c64cdd958a167c1b3833099b73ae42f74cbd9666216c42f4c1d9be237e42c58c9496d73c7c797418f9b92063c6e545ef8abe15cc64145579be215545cc81510aad17864e48b6b183a17ba2dfc5bf0bc12ebe70c8e1b043e2eba645cda31732155c4578c85990a3722542cf91150a3e4a5e9cdc90e1e372a578c3c108b5286643e808f15e11dee4e78a188b6f21e42db877a906f2e040d48ae48cb702240468836861f196c187428d851a0c3a32ec65b0cb9102e146865c856b102c15a467597a619d2639cbd31e1d2f665e98f0c85570aac5ec427f84fe2f6215fce3f057d2f566ea8bd496ab0cc45aa4add95ba2e1a624cc8b170115a62b48b80987b31245c34bcb987a2e02300ca0f0c011ade47f86b696ef2ddc5c34b7596ea2e1a5afc87f16bd1026555840888e711cc5c348b9834622e259dc6ad16752d0e5558845081d2b2e5a18b84957b029455e419d833a2b2a5d3ccbd17012ce64858c72931b15f45d342dd97962e0a148c29105b91fa643c898c81d303a45bf472f8e622844341872e808f1fa44844035806a011a07ccb390a15032606480f899b313e41be4cd7800e0f6a66ac9c91229334e399859b100a101a668c53d0c49333e3418a4683b706bc03181da8a7314e440b4ccd8966169a523c59d148d1e2659986830f11332e25784968d8b13bc38085850439040608086c4999327ec2ce850315d92d2640382e4940f040c5a44557940e)))) (q (q (q (ReplayFast.packedGroup 6 0xfdc4148a071c5e368c504827f001623ec0348d27131e15e46448dff0caa11041ef8f771426119c275846f0ae63e147668f37108a2ae426882f30f4e34e465381ef13be37ec60e8e130aee0afc628830f15aa19ac76c8eed0cea16dc78a85a3086236dc2ab8ec31daa320c34745b788de15cc7668da3141209fc47d8069131e15e46448dff07ea0fdc6538dfb1c2615dc005865515722114509844108ce0f7c41482f309a21e9c0f78c1d057e0c3c3358a071c5e314456a8ed91dda19d47bb85b6847708ec26882f3056120a62208a1308ce2ae440385b910521b0c78a482980d20fd41fb8ca71c0a2ae4237846714260f7c2208829108a2c640f748299be215cc76688fb1b46263c2bc8c89141209fc6ff8e11119a002c32a850b057e0c3c3358d3918223ddc2758f850ca207dc56a8ed91dda19d42db46c393f62d9a2dbcf370d8507de47d8da318a216dc71781f704922d02361c4eb0ae63e1475c8ec11daa0c947e5465187be3ddc79b81a91c5e3f2c6288ad51db23bb433a83251daa3ae47604069887210fc1fb83f508da041c3e487bf09fe06bc3e487bf05fe0e6c2b68069075a30f457c80b10c3918064728891019e228211dcb8502c61b0c5c2816308ce276c0838845157221ec21d82cb059a1e7c300823b0ca232f42df86870cfa1a0c1078c17137e0bfc1be8cfb12a5194614b8b850f3e058c47d8da308ce19444c7857919123e7c2378ecd08da118479b8829170a1e7c16e87f2905337c432c423b970208ec124869e8d87276c37b8b430a5e14d422b8aab08ce041c4228ab910520bcc4ed86f7168614a4297845715562114361482997020a1c6638249035216f440a81531a0e267c0a3870114951b0e40385b918e2267c38b870117ea32cc522465985e63c542b98eb91b46282413f800b1bfe19547028e11119a197433584eb194e142c32182bf15a63b6477686750fe61b0c78e868d1f0a3f2c32c84971eee12ac54e832519863b545618ec11e5e191c5f28bae8d873c0c5ec465188ce11bc55c8d1f0ca2216c5998cbd0cfa20a2328cd1f1c0a3ae47cf846709d611bc2b98f851d9a11b423088fb1e6e2ae46d182f30ca20bcc68f825908da119c0838ab910f610ec165879f0d3e1afc3e4806308f61b0c53683470acd1b0e40382f304b21a7c3e4806308f6167c1128d070c021b0c508871705622bec2a283470c560e7c2f885a68d870bcc031847b1a0e0bcc42282b1092e30f459a8347095630241cf89dd074e229457c837d16bd194637b856d1556116422b83bb0d8634e45d78df1017615e46448da3141209fc00586571bfa3844713865d1bf2115c7bb82f3020e3f2c158865118b6130471784fd04ce2b6234fc69f0e851b0e4228b1910d61c7c36188070e16251c43a88791a1522f65c082d31931058e5c288bd02c507be2dc89db157a16243f28955146e1cac10b87cf111607ba45eca13157211045bf8897117a2bba220c3f707ea110245ecc710ef121ce2cb8620886327ec218479390b627ec4f247398b4a191a339c54909f1058e0b182f309a20ac22c7c9db0a5e2d0a2a3c547163913661be8bc688832e045608286833303ac3804163852e2e140cc8bef05e62ae468f84d90c022dfc0b1858f15dd058e179891d1572347c26c860116fe11042a481628b1f201434286ad0ef22a6c2c786070ef9058e5bf88050f262354356837d1536058c2a88607966a0ac2220cab9123a136412c8b7f140215b4220843b0c0e231467e460796fe201434287930a6e1de411286bf019605143038ca90e1d13665bf880510f615b4500854909b2165c2e5862089b32dfc2a4887509b115fe4528a1d094d06660cc8bef05ba15fc1738b7f157233f442b88bc8aff0b9c5c087f4833306645c28ab9052e2fbc6f886731e6e15fc30088bc8aff3f2c1798b7f0d0a13ac7c28da3141236d46df8d27131e0c545ea8e0504fe37fc70888cd001619546fc8e0d180a0afc1878f9f13b621145c08e3117461fd46288d39194e3ddc2538eb915aa277c64589611d82157c78a8edb0a76197c33a8cac833321ec5c28ab917de2dfc33982f319fa21740cc828f117a0bcc4ed884517020a1c3fa8ac109ee089c2bf89928ce70bcc5bf868513b621146838cfd056206ac3cf81a9035e06b442e8b3517020a3c402820d0efa086c2c885970e2e29dc514870110d2066468942b381420aca1b8cfcb1f3e3cdc5c08e3103521fec62887f31eee3ae456a8672831b0dc40c645b79c0a349c4c78315098e190c3238c1304ed13664c987790a190a5e5c28cb9052e16dc26c83f507ee1f2421c843f020e1efc04b84fe89b30fdc1fa87c905e62ae42338a13182210e41ef843f09b2041c68885d313ea201c3df84ff044a06bc02d859f0f6a257431385451536083c341877d0f0e2cd439c83e5159e21ca4a2c9f5100e1c2c3d848738e022bf23dfc02d1846257a262c5d309891ec61be87250a7e0dfa378cf151f3e041c2238eb908ae3b0469045b78b6e134417982b0862f3cac18b45b7970a32e4233829710ee34444228ab90b8e27d45468c71100e0bcc5a68b47133e0ac459a8c310e2e15142db89bf19de1efa34fc0cb029a05121fdc2df0fe90a5e5c28cb908de21dc08389c9108a2ae414b8b1913f21a7c2dd86f114260fd41fb83df157a0fec2e08a37026614bc1be8bc68de3) (ReplayFast.packedGroup 6 0x33ec3f98f0303ea0b2c3cf8b3506062f3412c869f0d7e1f2402d88a7095612942368bcd068e0e7c1d38af9016218720fac9db131e15e46448dff1c221954466865d0cd611a432c88fb1b46349c4c785791912282413f8dff1c2223344ed8eb908ce0c0c1588b3508de2f340b18fcb157223f4483890b137a179c78a81f5105236dc5ee8df101f2190c15f864715a63b0429d8d01008d196679b8659197a315c47f89030cfa1a0c288820f0b0a251232cc46f0f3e368c47d898f0af232242338ecd08da118432c8bcd0b7220a232ccdf10cb125161be89be914f241c4d789bd100e1ed42a28a9b04be1a0c2b745e7979a179a414cd2b0fca162424b8bd119fd179e0ad85e683eb211448788af06fa26fc450871703e915365c380fb00d22f341ef84af0606111c3cf84968a470e9c1dd839e86ef28443418a76847b276c58e415d90ee1c7c4a2415381f6054c2338b8482a703ec5c38b810206054c0d48249047a05940ae806882a738c407d88fb1b462e1c501857919123814504827f1bfe38444668c8d1d722b4c1bb8315098e03e46288ec1001619541878edb0cbe2e040818cc702a62e147cf846f00d2148c47e89f51f963c542a6883718991f0e62b8b788aef0b342bb47739dda19d239bcd271a7231344ef868c8d6b16f44cf468d973216942ab458f8aae19142d28b9882bb3cdc07d8b8508ce13ac47d8da3141236dc6df8c891c0a09fc6ff8e11119a002c32a8e31191a0c3c2378ecd1f0a3e7c5c081031a7202ec17b8bdd01f2314456a8ed90cbe163c7bb8b871f9606a41438cc70882125404f809d02ba1d0c305820d0d7e3c541a6828e8c173ae42b98ec11dda19d4629458f970209245c2810308ae148c46281530772307c292452388ae148a2a6ce311d7215cc43b8ec11dda19d40238b99121e22bc5a240479eee3ae42f78ad918e6011c78e868d0d6633da291c24914950fbe62c860b04bd0dc64a8842a864b3b347028eb9195d07861f78b7e81f703ec5bf8abb15dd061655580fd908a226a07dcb7f01f6061439b880501fa254c55d86850f861de40f0819b0d6a29d43b98a81150612e20c2cb7f15762bbc5c280fb0356061440a8524830b2e145c0811101f606ac39b8953030a3cdc0a480fd16fe2aec34282490926027c04e832517d62e1c181844115ba294c59a8aab108a276c35a820f019a02f444d43259c62368c5048db51b7e2e145c08111035632644c7831517aa381413f8dff1c2223346468249194e03e46288ad50926027404f84eb001619541878f9f16fe1a147c28ecd197a3b6478a865f170e11047e58aa50fe63ae47bb8f031d8211a4629418598b2241c064814904be2dfc55d80c1017a033442288a111362e145558b87170204440c28a13088e0e5c143418596fe1a1454789f50ee61dac53b40fb81f62dfc55d8aee81f70dc40c2873712a62dfc5c38303100a2aec342832501ee03ec3be8b350562284c453432589d6148c7178eb9170a2dfc35686ab170e0c0c1978f151f963e7c79b8abb0d0a3e146d18a091b6a36fc702827f00161de438b81c7033629d45408a8319fa0f7c21f8f771a7202ec18a8bd51bfe384432a882908163234569858f123a2bc46938ca70baa276c2a6850301f217046288df11d82322c29d8edb0abe197c33a8a950649229e5bf86850f0e152431588a701d604ac0e649fd87be1fe22c7c80513ca235c22e837d0baa267a291cb8516fe2e1c1818abb0a461de400081c7033633f421f83f715822bc422d8a0113c9148e5c388050d0a089407b877d166a148c5c3843f0d7e06ec24a452389b2116c500854900791366118809f15b90dc639b818516fe242c483877916fe2aec57742c1937a26ec27a417d96fe1a1406a877d02fa1e12154c2c1055106160c28b848313221c47484d8830b2dfc6d18a091b6a36fc702827f17022e1c69c80bb062a2f546ff8e111052002c32a8e31191a0c3c4a987d51e2a27f4663881503521cdc18186851f0a06140c4818517022e1c143873713fa2114220809f013a138c2918d0d1155062648e8441163e03e43fd84e3155613ac4228cfb0b1e0ac41b88b35031213a2455c22704bd175e43b88ab114506167188b7f1b4628246da8dbf1c0a09fc5c08b871a7202ec18a8bd51bfe38444148c8d1d722b4c0058655061e254c3ea8f1513fa331c40a8abb0d0a1cdc76685490ae63b6429b86691dda19d45a08b810a9227f4663881503520a1c18186850bae27d443b84f90f6206143c28b35088212525a0cf371a3e110458f80f91f3e31447608ed5190631cc78e868d0d662b0c18c8fcb1746330a58ec5c504bd2b6676685730d392a3652e8abc82fb044c0be4a4b81b20512514c8af130b0dcc642496196fe20142e985490a1a2eb428b49538e6e2e1c18184cd056230045c245099e4e0dd4284493193b614a42074829919a20a44748c88907f37c47028bd510463012414ce2718be20a2386c83f05dd1596180870d0ac920fe41f882a91ab09644c2473780d22e1a0beca77126205f410b41d383a61cda462c2cb07c2111a45ec549151d224676a8c669053389c466837318fd000e52d800317fd1a3e2c887868b6f0f4c2978bc68aef0b2c45e429797021f942e38cf884770e9c4b741ef901621dc2e989f51526152466c416390f6111a034cb85052e058c7cf823b07ea)) (q (ReplayFast.packedGroup 6 0x2b2411785ec89c30f6c270837e99df3c746418cc299cb2e142458bc9089d33560d584b3092d333e3308afc8a3f2cd428f4cc39eee330a664c1ab166a1252663cb11162a2e4a661cf150d66242467b48d39572234a26cc09d09b130fe5c38c7b0fe5303e2cf8404912b1afc58d442f87be10ba283c3a9074a2be20b7c89506fa224c56d416b8a86173c28340e3981e227a01fc16b02de00fc07145dd8bba30fc27a460f970a1dc4657460d8fca1834307852f0b061c02036c06d06cb0d941964ac7958e0832660c80715662bca651cb8705e6328a65dc8670e3e1c2265cc107089132ce57d8a14995f2aac2234cad970216e45ae4ca9991216d457a4ca182221abc5c047758eea111a634c87718d12ba612584b103522ba2647c1a90962010a645cb35092928ce41d8a329903273c4aa435590ba216c1aa4c7f956e217a63cc30b18a131c61b9818a98df01cc03783ca98bf3cb42314c5b9a4a084a62cc25915d10dd603086c8831b0dd40c645d180ae014c2e84a2f9006085a0a2c0db0ce205123d5c1070f562dfa340cb810fbe1ff42fb463d97021de431e42838d0221a208cca2f11ea0a0a019c06d00660cca020c1190081315e2ad8b7f1b6e36fc5434c539bf2384c46649cb956e3282186c5891396183a182c3050619310e2de83988617263c2ad8dbf191237ec1858cbb02a11cfe2ac873e918b2e14083845711891b362998aa90d9917ae07f81250bd530d638088ed0a7e1892614c995191e267468c45098a123c92611cb85020e118460fc453089115367cb8ad30a9a3e22290c9930d6d060e51e8a45030614821f2cecd15aa0f92564c8e5159130762c28c6f0c1d042e08587088e73155439c4c1382a2169432340d980c60362604c9db09bd208635f88208f2f1e5c05b43d7970a0f5c233844c95b33ae456c4c058d0e05ba39fc485086a0ad238acb8312161cfa176c8570e29019e00682ed00ce11ea600c7c907560b6c1cd4bf987120caa4c3c3571402234213bc259130d05464c7855b1b7e322418a84c7183a37c42aa827702a2191a5f5c1ab03521e92517c86711ee0a0a2d7caa901f9132e43b8cd481b3036451743c591fa2fe2178c3c5099616ba170c7b505c10aa617882a897d3068c7024bdf88d219da5d6c4ff0d7119963328a1114792d7e009801716bd2de663d8afe96bf0fdc4144b4593b62aa44228533081d038e071821296831f241cd4b2b8cda2a0c28a482584ce209232dc65b041d2c7e1e3857e963b23f4588897f17552c3e37f86fa953f276c54f4629963218a2521ca9b148d091e123824088431c045218707084118a65548b0e8543167c15046238c5230a43114abb93b614cc2074aa591fa207a550cc7904252a5626d8a1c8f7f04843df42f5835a0bd2543c8fb1911294e7cf855894971cbc10747818efe310c3c042d985b221dc47388a2940706bc02d49bf8cda2a0c52049538b3a0c044298b3312f1251626d87ee91e713245c843c798b2242c12f84db078d23b653e8a7f1901229e2a58620912306b40d782c290e32c64685430986460c2424b48659bf22a1c62842b7900e0ada414c46f13d2122c3dfc11b04191bc61e083a28cc7239443846599d9a19ac3318ee11dc623cc76c88ed15a6296c328ce23057d08663ce8b2b0431181e53c8c3514e9011e0238b848bcf2ccc66745c395a633922a6ca571db2219229dca83030214521f2ced907c910fe050866f0ecd10ee29786310c190f9678a860a83ef170c55041cf8c6e02ca0a9c59f0e1103ee3fe878481f33c647618890808f2e1c55c815301f6119c23780691d9a011c21c8aab08763ae42b9884501f203ec55c8153170e01a40238845155610e41818467121631644dc89af137a0ac44518b3511be343438b8c09025503e679b80f91572119c1818439087607dc2b640f993b624c45a1852f1b46282413f800b11f6349c4c78579191237fc32a8e051c22233432e866b09d60c0c7c28d39194e201c4ef85b901f2267c15f870115a63b6477686751f960ac459a8bf506ee1c5c197899b0de21a146288db71c5e313413b81a9092e191c6f881cf1c3107de50088451556276c4988b430a5e17d457680f70b221c5c5fa860683eb32f4341832e8257201c60640478a9a2e1c03480fb1572054c2338ab903ea284c6088047197a19f4664404791f6368c095898f0af232247028a0904fe37fc70888cd0016195455c846708de07d45098c1107ee0fd421f8f771f963e7c422857309d63b347c28f1503ee04ac4c78e051572119c23781f514263e7c4228303120e242c4d789bd0bce36dc5ee83e50ae63b3447d8da3131e15e46448a0904fe37fc70888cd0016195407c82bf061e19ac75c8ad31db23bb433a8f151f9606a47178c511d821cdc02341f79e6e34e465388070b7203e415f830f0cd6194475c8ad31db2182c62881f71c5e37c467a8b19157a30321f2cc11100e2bcc6188c0d16462cd4541849909662fa45538a4482570c0c0fa83f707ea1f245e6843f0f7e13fc0d7805b1572119c5098c11108a11b461e845d0cb2201c2cf81af0606241c4de88a70f6a189c4ae8c35166a151424c8a9b09661e1c09583e50a7519661cd839d075a2be4058861c8a771c0451f41f59f3e2114237857306063b342338bcd11f638146d18a0904fe002c55c82b102c6111c3cf8eb9092e) (ReplayFast.packedGroup 6 0x108e485842287c32e1c1138a1105f2311424a422b95021cc202fc5d5100e2524693898f0ab609fc00589df1a72045c02f8dff0caa3e7c76680e91e2a0e447bb8233046208ac5c38fcb0f42126c19b82f31f0a12cc702849509d6384459a88cd1d7215cc32e866b1036368c65388fb0a160afc5698ed907c23b3475c898f0ab6045c02f827f1bfe384446682bf15a63b642b9800b0caa197433589f3156e0e5c6db8f370c8a304c30543e198820f34343867d0d0a152c09587b11b6e05c400288770c8a05dc79b83e10c15206e403872f15521fa440d8717041e264c618883b01c622c440c8b9b01d9206e29987eb18121fcc5c147e1866e2e1a398ca83181912e6620849484e714fc67441f990fe09ca0fac85303f228e414d41678fca0872074c1671666201c45680e91a8a08c42ea84b9105628443418aac82cf17541188d4501d222b40b381f5013a08ac5c28b510fc220845bf41f5900e2fec6838ae682cf175469d85d510361cc41188d45115a2e0c48284951916291c403809f01d208cc11585d502ce12e42a28227064e07d240dc81b16fd291e3438201148d25f6555891a915b08c46a2844b170e2fdc3fa4843957211bc5388b7f10a61de45c6482b81d22d223dccb8508ca0b14245477b9a8e2e12398c5d501d21ee43bd87310462351425cc59d170634ec25c8545108625f41978d0710551dee6a28231170e12c424d4733900e167445640e9970a352411585d516a234ec2a585450ef61cc454d8001158203a433e87328ef716744038b3311591cce541873316661c5c3bd820e9a972dfc33d89629a9335141188337170d1d0e38b8afc81cf039c3a14d4784660b143eb848b1572347438b4d45970a2e1c1fa83f71581342610784db1a111b3633686cc8ddb2ccc52141678a962ae437681668c8f29146178a408c232aac3e745838a9618921f1ceed0c21054647d815087c32ffc323439187222e141f083e31581145e5bf85490a2d0e46493839104622e5210ec5830439350e55c844c895b12b45c347e18a961524074477b90b229ca154c2950551104e1e0877a88031fa429987eb0fa2100421d857d0826083a152c57d0fc10a4e14982a49a832ae46724bb190b62cbc5598a788e6716644038b330e6622b230dcdb716fe349c4ef8bb08a1f143c30d4d3f9016174c45e4365841e264c2a3406b970601ac1b2419184261b2401781909a7b312c44e40ed89f218940768216922328044fa839e8a27144c48885109a7727ec15b4d3796c2228c55586d888ab133422a4d35841e036c50888689a6731ec1fa82b082271e14089877c9993174c4fa84f88b5f1e1c664877e83e7092436c40ef830e22640f980ee8a5714ac2d746a7810a136c35342f184da11ac17849818b2a26044bc4d2d8e161edc1448bc69a57057440387b69a4b2e14161848a953316744f888070ba6189a327c1a90c9d094e12982548bfb2c643c88997153217f211fc991047d32e65228aab19712d664fa887716b10ee640a8805077134865558ab90899346659a86851345344e27e844c9a232aac2714d0994d228ca680cb3302f9323e0378c8e99ff12cc30b4cf790f60f3a67ac0050d9133ae62588a088c311842368b9099d323941bf4cdf87ee0bfa666c685161d332e1628af0911f23944474ca9939203f23a2cb85058a12d216dc2db12cd1a9e35387448d7b0d9c35e4c95970e33ac24c4c798a6a22825d1cb8707be2e8a622cb35099a1a0c2484c41966a133442f4ad784922b5a4f4c805096d1fb65c282c913d117964ed8b15154e1fb42f24c03970a119c1f5844c96c72d8c1e7438b96fe152455b838a979f2e1c1f58bee81c7038c45142cf87860b3a25fc259097d23ce26088f2854f13441534bbd836e06e41614b9599962e1a09bc137024a1dfa58fc5330fd618524d0c37d06fd248609981250c4515be23d8683100e15ba3dec20f0a861ef216aca0105aa0f3212ec25d0fca124a155c2ab1b9209fc5048da3179e372a358cb8306ce2682084cb7f02121ac2171cb8305c6248249dc3eb1729060e072818283cf2c7c5c141b38366079a01fc03f16fd1ce639c81508507021c141470d9706276c386430b90de24ea16bc2d706150106008804097570b5c63c482990522e1221fc0af087d2d7e5de8b86967f2e1c17384948f2f21dc43d839880db01b45c14207840e1e5a033c1af00cd0bb650782ec9467283c5194b1d96be2e12265c8fd0995151e356854695e733a45c04a19901e2bca430cc95170d21566018b86882b10545c347a199be2e1a004cab50011187e4038b3e8be712c466645dd97562e0a225cb87089612522dfc5dd1701110e58e8b82858f17cc5c0422f858e215210cc7a10431074648185be834f240c62041a181122862039c9e30c3d017e6548c56803f2e141178b7f072e0b2c16681a7059a0b2c117838d07260e5c5c386e909a21eec221843d09fe126403f847b00be01cc04b81d503a20f2c00f405f80fe11ec0398b8709a212642598b7f0f52025c0e88b830e5a0f2c0d088fd00bd069e5c081a710c117862f08b82845f2e14166822f058a0e341c9887b170e286c26884ff00fe27d42188c4513c908be5c282cd05960e341c9839710f62e045c386e909a21eec221843d09fe126403f847b096601cc3d4809703aa07445c1872d0796007c4e4884511fa))) (q (q (ReplayFast.packedGroup 6 0x33e22a9c549156e1aac277877880af09645ff802f00ad14760e587ed090e005463d450d85be243416e44ef93ea215c44088d089af2adc577448d940227d417981c0890f2e142378d248903263c18a443f912212d2214c59d13f618b21e4c7e50b122c6421f42c98356068c1588b351025079643b8549015e237c63488dd09c6079455580e2840f1aac28640b791c6238410384d7016d072e007801718f507264e78877039100de4e781c9004e201470281ab035238bc6288e231c1a37e46f882970dc20ac459a878502261e3428e80368393243c457806a83870b2c1668c7a837f171c624415990f62682055c6e70da636d46e58c7c80d70df401bcaeb1235006e00d8281171a263c5ee401d9706097c16e401b8356006c0d187d4803701ac1e48d3901762bd45c68037004e174c405801b170a10640d183df022a329c0168d39090e12042468a1303560b24385843d1556070c0e581c9028e04140558019003a05645008c090c8e21140df415980aa167c45e40ab8176086c6d18bd3098e0c546da81770d9205cc0ac895f01562fdc5c782dc86b7097c03441bf97f22e0a082c8411502191a035c3c91a7202ec57a8b8d194e00b401b80270ba6202c6f881a9034637e47178b851c0a314408a8e0d00d6388c00c8005121e014429e89f50a0901ae57a8df1034637e4702835b1c1a06fc5f9403789de0f2408283c9001a00dc5c286bf16a212340d48e2f18a2154c69c8ca70176212c214806a8aa712341e4821b170a003401b86bf16a206a47178c5107322804405811515e234e465389e5017600b42a4885715ea198c2a984190429154e02881a304b200641ad44ef971a2bd469c80ba87fb2b24472852f1a790f2663d83f5170906c60d48cf880a337c40d481a31bf238bc7028e0d18a2318c711401b80a231ec4c7801b15ea2e3401381a91c5e314443b81b086b738146d1857915ea37c441f8df9062a38346da80571c450b260e181c9027d087e277860c83630414423806a820b0264653406b90f612341cc8a0117ba2e1408a821b142606ac4028ca7005a257c2a5806b01161aac59380db04b206c40a38159129901ae10a808d1325009e0d48b808037006c1f58b84803706a40288d3901762bd463d8b8d194e2f746d18579043e121c2468b811c5e314400d848d0902121c69c80bb15ea2f7465381a3020a2e04405802d108e284c0d58e050faa014c01383fd079215b4555825900ae388c7068df91be21c2c32381c90e02051c07288490d92274403540279c0a1bec6f8861d1bf21b2470683731c45006e6da8315098e37246e580270b72202c00d80530aa61e4c3fb82c90ba215b2013cc5d0316121c2468a1303562a0401381ab03461f52013c02710ba068c41f86070da62bca0e0c6bf0ad9015e70c837303821b2a029c05300ae0d6a164c2c917091bee0e481c30db10f2621e8b84877f36fc644421f843e34e405d421f80a22d44500884703562bd45c68bdd035206bc63d8e2f043631444028ca704b200b45c287710d0a06c44f28ab70a92215c10a808b0d560e2c69a86fb02f6051a10acafb10e6083a0d8c1ab17ba068c5c283df04b220140d78a01006e284c0d883c9077e22442e9821503921c2c09f8c091556191a10acb851c0a368c2bc8af51be220fc6fc83151c1a36d4711846f1c32386c10f8449042a13f2604c9170e012fde12f806a976f32340d48e2e971b06a40d18e2f176d2d460d48b8096932ae4672416182c2061c248426d858a2e12132c26504da2e42587ca1314352b9e5c0880b096d29ce5c386e3066d129e5c188fd094d26a64d48db50aa929867088e2692933b342b98c9687b32e1c16f83d880bf017c5c2481b9536044a02fcb8700be0fdc1fa8ac080bf2e1c02f82310baa206c3f082f3092a202c3428949166a245c4cd870109222844507836494ab1c546854a458e2e23c251cc6a1161d206e11887a08c372144095450b970a13fc3eb43e397063c1423c83e289b3024453944559d722b4c1f143e18ffe189a074cb35149e297422584291489017e5c3805f01d20e4411885d508aa2e1452a8a391e6e027c04e809b09b213fc5668b3509a212cc6db82ab131e315c6ff8d390c3637ec309850b057e381470684eb16fe214442b83e102561fd433e8f9f0fae2e0c4cd820f1b6e0aac0058d27131e315c6ff86551a72186c6fd8613061e277c7c28fcb1eee3ae440d81f70cb205441f246158b12185251cc05f10ae214452a8b85170e08cc11885d5013e027426c839709fe2cd426883e1025619f4657899b041e28e43fa8b8294ab0bcc5c3445596fe017c119823114aa29845c28b8708ce11541f582df09362e0c204844c8bcb2d1c2f2405f970a017c5c383f707ea2b02539c0a1181529c659a8cb494d73c1478a8eb90ae63b047768ed517b233ba523cf1d198528e6422893082a336dc5bf8da302a12416281816688270b1420943e39eee3b342b98ed90cd60f8a20bca131572105c53c441d94261a1c20e8a72919b1c043034209841218e447648ad899a29aa398c455170d017e398805f16fe2adc2a483cc8e632e1c5c2805f16fe08cc3dc82c505e61cc2415cb87092a1a146204821970e0b141798731961633f2322c70111da33421fdc3fb170d017e3eb805e84032cd434382011335017e04d805e87c30f845408a830255) (ReplayFast.packedGroup 6 0x3ce29a83d281e303cc078877c8af315e46448bd5164a12025eec0b30b7218dc5e14bd989661262267cb35099e29e25e0cb99031631aa5c7ccbf16b628c45c6c20b0f292dbe69c89df0ab9271e47d8c8892ff279c4e389c486df23ec63543698d920da41b78af88b37166c38b44b78fd612da157c4cd055d15964bf8ced0ac9258e5bf86ad12c5220604288811781229e4f888a696d302e46544b5197021ab45e54b27908a272445142d58a920b5257ac79d0bd11e567028c6a8efb20143be471395061c4c3ca489d8a66273c44e4af39c1a1942290c521041d2bc663d890e8a2f174c28b4aeb8832007205dc0bb19122f545928ce695b7025427f4ad590da36fc5ea81c31b46339a569cb830f87211458c87c305b905f6329817c9087119442143e381160f8a08bc86d022d2b267778bd894e73bbc63946759dde19d2536ceed18e5006e56a801a949b2b5476d4a3995a6006a519cad31db50afe71282be946338946284a059c2238a2155c2ab1bf927f61558dfe80170aac005427f84fe37f24eac27f1bfd263e13f800a8b1728142c54643940a190a3bbca051bf515e64c785788ab7263c2ad40bb817615e2277c6a10eed0646081819088bf117c5c2408f811e13ba3decd33170d1ce657d87bc85af0b5c39c4283811e0a0a41ec4ff170d046e41e8b8081bb03745c140c78236031a119c5bb0465064e162819289e306f427849b1858a2e1225eca1109790fb61f68b84898f043426349a193fa2e122d8c5b117090cde19b8b86837f06fc5c04917962e293248ac2f3170d243e5b78b868d4f021c353490d89a23462484cb8709a206e417d849891bb152c40a8624833f20542cf862a81cf067c07342d595720b52176c87505d9151e43c8546854b0a9468448ad90ee272412f84c490e721f44898a3285eb21dc48a417d8caa05f2146c24f05e905f60be828c90db02ec2ad483f9c0a1694530478391be201c2c880ed0f0627fc05b463596fe1aac31a483d8d5615aa31acb7f10160e2a1fccb8104920fe211fc635047d20be2aa868c80cf004c033482190ce18223fbc3db17262abc46d47ed8d5e1fe2370cab9156e1b845bf47b393e62adc3df8b7e8f5f01bc25881ad1461036600a800d18f60362032c2f316361eec032433b859a2e0c1d582f30f3e12c4037832d06760ce450184ff14d91e665848b4302851e4e1be8ceb00d51dee4378d368d3f1a7c2d54777956e2014666477596fe2adc681471188c2344a26bc4d716fd1bee37b844f0eee2ae406a4209841210ca06ecb19186d031e06380dd07ee030a373cf15121102460518091100a1a1451c45e38bc630ac2ef46e188ae041c2d546d78a86202c40446d3941e1adc0e388968da314cc56d46cf8e3e201c3854679903215fa334cb8705e6185a32fcb8705e61262327c68518fd190600b800f00262e1c27f8a728b9b17342cb88bc89e3005400989d480cb0b2c35f87c900ca13c2306cb3316d113b64ed8ac886cf2104276899906ce2e0a2e8c83b041d16d61be837f156e150439240fb816e03ec1ed44bd9506333a12dcf771ef2190212ac4bd04b60ea412a45b1820e20ba28ec0570de1131e1fb8bf088bf16c43fc442590f60b143c943f38cce1cd21f8c2df11590fb622f8c1e80830834161802d00810f8e380871718890e463278b80864f069402d431590fe2cea119c81104650bd60888482846715244fa879883872dfc6da85b5077d05f66298c8c81df211c63c40e9812214bc077889901ae14da02bc1c300ae0bd41198b85058a2c2c2718aab062a202c04d83910462175424d87e107f620842598b8301d21a144cd877b0e0e04bc3d987af02f90c560e187d685eb070c3eb8b7e859312cc24d426d97060b746838845120e14b452a41cb907a190a0e1cb87170a0fd41fb8ac083632cd4567412f93b62114395843b1032085a055c01700222e1c1f8832680af015c1198b8504da1194245405787da2e12028c3f305e900de1d58b408037197c3348ba91db100666d18d3901762bd42bc8b8d004e072c5ee8ca71016006400d8b84803337c40d481a3035e37e47178e051c1a314441f8e23062a36d42dc8b85020e015c00c8051122e12345c2401b9a7202ec57a8b8d17ba009c4058ca70396006c6d180ab1a7202ec57a8b8d194e2f746d18a0904fe002c6ff8655003616943658bb7061e00dc0e1867905e615b45008549004e202c2dc86250bf617d41f140ab9b6a0c542638dc91b96221c2dc871105922f4c2a481b10d5e1aac05586cf025e1aac356880b037a10943e68231037a06d435586ad0d5e202c0d582c30ff632bc1e881050e2e283c33c8597042a183450c87871a3233fc4f38a4d10cd1096246837d042a21d4548412f804e221c4058dcb0b720b2421284e303562d742a4851d139e183409789b10b2e264a097cbd310823724097813106160ac40f48c408a3b070c33c41b1804e1f942dc81b0884b009c40581ef06fa070c179856d084a21b42cb8992859306ac3c7894f0b221b4436b8af3036a1e1a01bc1070036147469c80bb15ea2e345ee801b004e174c40588bd0b220bcc01b8ab918d20b221f1cae11e2a009c2dc87e50386041c79b8f9f0dee17441e78eb916862b4c1f18fca8d97389c5f48e108c1b243416f82dc806f2e14083844d155621dc0d180368ba32e1449384570eea)) (q (ReplayFast.packedGroup 6 0xdd4766898d0b2e284c75c8fcb1256058c7818b4300f617d45e1422199da33ac035858d058a2aac5518aa70c3a1c940bd8ab312a220843fb41ff970a041c48f88c5059a2bc20f8c25f106901f65c38b850a96190403e81f1012e08820f8c2f30d7101f60108b8513b6034445c81f10c521f940838b19108a0bcc268858917a2170451b872b0e0207fc5098abd1a621c74308816f0a062a9c445861d000a214414d899706ce25443648ab300fa2d52110c4ff0d7e1bca0ffc2f30d7107c63e18b7482e328441f9414f84d6093c02b81b5048100860108b8682130f04162847080f7002c32b865d0cd611a433b8a9d0876120423b8c6d0d2a383439f86510a9900862dc802080c3152c34386eb02d900865ab871f17060b7c40387e5170a041c2a28c150a9214fc367870104520df410b884110a20a6c1b380610dc200843708f771d72018429f8b570d9e1c04114837d042e21441b3829b108200145c185451f3e152460a8b85020e13ac2b982df08f23c147c2805f0212273c43b858d10de33b40718aab171616ac16582cd071a284c27f82d3044a2f6442c8afd06ae289403d86c882133cdc6658ecd021221ec16582cd01c61ec41698aa9117e2f6450984ff15fa08943338fcb041e20b467f82ec82131b3c10b885106fa0a6c4208b830e021f945c2810705be260c1ba83d108e20ffc5098a1107760f0c1d4849d195e19a459f8af9044207c425982230a6a2eca010c5f70bbe04245c281070e3e21dc1c28ced01c6089c0a786670bce2e2c35f8afd071a2f6401083568213042450881fe821330441ba88bf059a13fc377406196ae1b3c29f8229042e21441be829b100e15142a487e50e3e0f8c37081090982132459a853f16ae1b3c380822906fa085c4288367108200144038b830a9230545c281070e3e0b7c2a5805f02e2332c171887b059a33b469688bf08fa107427f816d0a0e1b24030832c85c7152c5c182df170a041c60a854916ae1b3c29f87010a8a08a410b8005108221441be836702e2017c37083e30982132459a847107360eec35283a91336308c283882502d104262fb85df070a07fc608810515662aa45538b53021107fe367871f141e1c5c2be898d0b2e255c1718709124624943c883130a9e1ac408489d703fe2c7a1bac427182105c659a837d170a2e0c4e7887700d621bc2c68ced15562e2c2d582cd070e11f420e84ff065a0dd40b846e18a7e2d5c367822906fa085c4288c15170a041c1ef8a2b0dc2236c22b81628d4b1c5c6048427820a2aac3e04385937626345f04229900e2e0c5ab85450a7e1b3c3808f9f1c0a16942a48db70016195c60a87e5170a041c38f82df08f23c142a58a570f6e109c3378bbb02f63c547e58b350b3e165c6e4847f1a721c5c4368afd056236fc5ec83f507ee271c4ea883f176e0c3c75c8a3908d219dc35282df00be08a40de82d3070a1afc01d87410c0d1a9671785df1a062aa435289be9a073ae45c182df1b4600647608a4d148e29ac39b84011d991a9641d86a488030eac3e482c50de1042e38f810a84430f44425840082e305c4110814082cf044c10b410b8f1e042c0b34b29965231b267fc9571e292d5e5c18b7496a7153c5ab8b5299df32fc6224ccd842e32d46668abc94e31f3c0828a7117b131f67cf8ca308a922fe45f8d2101c52b2e6df89c694572b2c5c24a23944628ac0714a5796661eda482c0a9120920b670285a51b6e002c32b88fb1b460a0450489d5107e197433584690cee2a744168a5715863cbc78e8c7d0ca238346368d3919cd05a62a586870dd605a2565c107159521665998ce910b133b655c846f11b533ae5c5806a99d31a0c248421f968e2d344e785c7043d334647d8c6c87cf22c446783e6999f04e419a8766999b2cd45ec442f858a10ba661caab08ae1b4c4384ca79c1a194422a4ca3858a2c72650cc8314e521c6422887098fb22c44678c7c87cf3b8c1f34c9798da2a2263fcec118fd322e6368cbe87cf3b3464b42a987ce0aa263fca4d17ed28760998a1c923f2e141ef891e8c2b0bcc5c340d181a2033c30a4c7d9dc63b342e1489d9552227263ccb87099a0fac30b4c738cde2bf2634ce3100ae38ba632c20d0ee209da578caf1170d28364058a0c97ab36d45bf8ad50aba2f52631cad518af36d45bf8d391a4e277c2ae85d898a3349c4ef811692970fac632474190a20d543a0894a8e931d1c3a486a8988b082c5ad4c379be22e3a5e5c5a31e2a3c6222fcb810ba62f2a194c06f065104365c28013001e043422f4395872a3cda24ec4c10946127260fc83f1be2314a58ecb8508de3392534cb85058a2c7230ac7e50c2928b65c38c7b10a921661078a6910b228b2141c08b010e1c5c1414c13941e28fa151c6a1054530362ea839a89ab1b4426a4235902a201c11a4b05995e2c32564c9f10ba6201c5824a479e0a3c542af85ef1592291a493cb8507be249a605c9df0c85048e0918ca116fd30264c9894697ff16e428244b7896e2e022eccd390bb22f525fcc773175219d20e1c5790386368a56acdb515a92fde6718ac917532ea476a483589b620d41074bf389a20bcc1ab4be9970e134465144f3836a13ca5eacc6d13121dda592cb850d7e0f3a493cb850d7e249a460c02f042520265c381a3121d0d66315880906b122ce5c1825f09f51df646088b31145) (ReplayFast.packedGroup 6 0x339c6db8ab713ca16d45468d2c83ff368c5048fcb170e006406b83e480ff11fc4228b19170a041c4e48313053227d443b807f03fe007c18941ff851e284c6988abd03fe15f2147c615170e134415841ff8b0e2d1c5a689c90ba626ec56285ad026604941f0407f93920a6443b89f50c2a11fc189884516322e140838b87003a190400f828f14260fd455e87c90afa17f455c843900fe1bcc01681570c3901fe5c283f510ee13444e48845163213fc371807f141607fc4ba83548bfb2e1450986f9139227d42e98877138a242c00f838d108a2c645c58cb9164e03f468588e101721a4a147c6f9139227d42e98877138a242c00f8615170e13444228b19170a041c5df84950dee32bc4f98b4310d62c3468587b10cce086c44080b90b0e1b8c42e828f12420c8c06e457d893a2ae43d84299970e0c4c26889c908fe211458c8b85020e11bc2be887b10fa21fc5c5887114aa1604485829905be33722becb870626272423f801d05e60f045c2846f108a2c64083822f058a328c135849d09fe0eac4ba807f17e50c4e23f884516322e140838b870d9e201c59c8313167211fc4228b19170a041c237857d10f621f443f8b8b1a1515f65c2846f0d9e272423f8107058a1272189c9f510ee33045d38b470afa0c4c6a18a13157a0df403d837e8627330443b89f5100e1c7c4228b1902ba223c55e83130edd17466d18a09131e195c7e58db7050227546498c6d1a72339a2bec71f1392211458c8aab030a2c9c435880312b2085c38b88f711ea02f42f187df17262c8c2fe449d908a2c645c5846310d628ba206cb8717060b7c5bb83df0e3e115c3fc840c88ff2e1422b8b8707be231437b82cd15e110de5c382df08fd087e317819e83af10cc323401d970a2f3c00e41d396321c1c380871a803b16e438f8f9f1a4e156c4c78d3918a22a1c4ea865513be007479b87e51c5e3ae420581d3170a041c5c388c5123e0b3457841d383a61f6c4f48db70aba33443098c8d147210da0e9c4eb1eee349c2ad898f1a72314454389d50caa3ae420585b90042201c4a78b85020e3e7c2d28f8513be1f946d187770c26323451c821f0ab6263c4ea86551d72102c3098c8d14722e1c1798fcb058a0b34165832507ca134437487bb0ba2126421e8b8303ae074a10fc4370b12276c6168eb9147213ac7bb8f9f1f0a3f2c5c28f15079213a410b846308de0f9410f8454886f3f2c5c18f050ba212721ebc4791f3e3ae432a840b1f963c5422a8c8d16ea20fa10fc5d11e0500765c3801d0afa171c3f2871f052e172436a8bbb0dca2adc2e389b51382087a00ec01d00f61cbc1e5423d8cfa1c4a10fc61b11a100762e387e5139e00742be8ecd0ab636dc6df8a8713aa23ec6d1848118da184c4c786551c5e323418785730cd62e9c7cf821f170a041c16f891f0f3e10da10fc21f0ba21b8200ecb83061a1624616817b170a115c1ef81071a860f5c00e417b970616244e7823d01ba04cc380401d970a115c2e38b830fca16245e889cf185a07dc0838b830fca00743338a11182205ea370c2df08f215cc7668f151d722dec3b986771f963b345c286e103ee05c421346e194d613341f582b08ba32dd4544457d8afa2e1c5c281070b8e01ec2378297100a1b545dd894f1902085c16284628afb2e1c370872f00f60f2a24ecc7f08d212721e5c5c70796273c353857d0ba22512370c6e1170d08f65c182dd0b1205c411e46e18e3e1f9439586e11f9636dc71786eb05be1ea4373472b900e178a373c73d0b8e320423c8f150ab636fc54389d511f6368c2408c6d0c26263c32a8c8d061e3ae451c8a891d8229345fc86771c0a2e14083846f0e6e1b9a38ec171041d1bae4e785c70fca2e0c16e871503ee162458c823d0e2e30b466746e79f3e0b143a28463148e0f2410b46e1885e2e12359cb1717251ac62dc80a512091a3e78a868e8d4b368c693857911f60af463646a391f6368c3288b291c191a6e6d188fb18991a3e35986271e3919a678a868b0cee3c7423c8f0318fd189e5368ba914e501f64ed807d1859157e4aa807309b1153e1be8b97042d127e7668d29093d0d561aa89868a9b201c10a41fb997607ec315436b9d863b5451042a7854e0dac1b445359c361e7470c41c18ace02540e0449f8ae6338a24ecf771e2a11e4662446389162e2c2228a130209109e59c86f9041d10361ef847f1a862cd469543d99d72336c2af8a7287a32b64351438d939a245a12dcfcb17061b9c23183110d360f6412d40d793aa1b2c5db40cf81ae033c44c43858f1e1a3a1b3cac31f96311a0bdcb190ece18742c3817b1776085a1adc40d008d0d5e191835a83ff13442a582f303fe125404b84fe86271be4367854516721c04107871707e50b8e4e484a685a7130c24f426b858a328c56d86f084531b3c38f880714e1088e3ef87fd0f161822110cb19108a20644e488fd1006207c4ac41ff859a1bca068c92d0c4d01f62768839023901ee0108b85020e0f3c3cf83eb0f4100862dc8b87100e01f45c281070042276c06887e5182a1b3c0ff8629108a0f2410b837d10a20a6c4c889970442008403e854503fe276c06886cf0e0205c41e4821710a201ec1c288ac80f73cdc1be8bb91e2a18a46d18a090a920a044ea883f053623ec2748f771b6e201c5c281071f3e15cc2d28e051f0a1f9443d88c31326))))) (q (q (q (q (ReplayFast.packedGroup 6 0x148c70286571a72201c36780bb13aa20fc32e866b010600743638b8500f20fd4367880707ee2b041798523049e1c7c1ef8a13023e2804246891113fe27ac22e80730ace1e5c0de805d09e20eb421e8b8304de2c6442281451a62060c4728aa716c21dec4508867049a036c06f80e10c121a42041c6210b2e054c43d87971326308c4258b411f3e0f0c20c8f03075a07fc6db82470d46020c648845481e72e1400e8079170e010419d85731d723b341fb83f515820bcc79b8da31412263c2dc85a5023e0f7c03d84eb1eee3e1450986a50fca15e44ea86550c26197433588070d623e7c0ff814f1b4628244c7857913aa195475c8b870d4a184c32e83f707ea2b0417983df1f96284c78a845d00e610f435f895501e612cc58c890917063c147028479194d053e31084d90b2e053c1bf887b10f21e5c4c98375184a0f8c5ec84bc82a70dfc139814f046206f458c88951705053e1be823117762f6459a816081e71c040798afc8083201c5c3807b19922e1c13581531626201c0bd8041198201ec43b89f506fe0f6c2dc837d1776065c50a404180f22e141ef8b1917060b7c61784b3003a0fd41fb809304d616e408f807b1426053c02086cf001a06f413d8d0517b20b842cf819f067e27dc0fd88ed06562a8c54b4153900e2e1403c8b8707be01ec5098289003a05ec03c8b85170e0fd41fb809307be16e408f807b1426053c02081bd05f6201c38f815303e50a264fa887704e60dfc66482318e0231cc1be41f384d62bf40318a7d08f6167c3da89f703f5054e17d875702a6280a0a2c7010f9e2bf43088c4b028a33d4666417b970e09ac03d81f3162608c403c8b85170e0f7c0f9801d0b721f94640817b0a1a201c38f811f07ee284c2378057170e2dd43ad81a90e1208a42cf8b8b00ce0b0a118c9f5198221dc1bf863307b507ce03c8b85170e0f7c39e801d0b72320438089cf0fca284c57e861101e7036c3b180f303e508564fa821480f301e400e83250c520fec5c141639556113203ccb85003a0c345c3833b1d9a368c504898f05e6286c70285a50cae3f2c79b84eb11f60c947bb811f1d7215cc03c887b02c633dc3ec8c2308b23e7c7c28d3908da02ec4ea883f0cba19ac0ff8495166a13041aa8db719ce31b4706865107ca2ff434d809b0a46091a03ccb85003a0c345c3833b05e6286c403871f023e01ec19282310936125459a84c109921edc144837f071a093c04d85230482244413380790e210e36186801d170e0bcc50d8b850676047c192807b0462125459a87311f0a3ae47668da31412263c70285a50cae3f2c79b84eb1eee3c5435285791c1a275450286510cba28e45bd8f9f0c162ff434d8db7156e1a1420c882b1676266c49a43558d0a10644cd899284630cec40386cf05e61c7c11881bb037a1afc1cc89f308ba198c4a388d11a5a1c04337851f14ba2bf219dc05719950c365c3801d061a0bcc50d430d900e1c7c367826b170e01ec43b85b9064a0c344fa8cc1122a1dbc1bf8c3506fa19bc3db851f15f90c363eb801c82f72e0c0bd830c864b00745d18b84848f209412342cf925e0f1a138c271059d0a6e42888df05350c4e3bc856a85333ae476685730b8500765c382f3170a2e1c00e83eb099a0ac203fcb8b1481007600e807f053200745c384d1170a0f7c1db42998c522dd45c1423d955219c438f88070d9e27d4660887704d601ec1bf876f11ca238c1be87cf047a2c4c270401d8b4a381475c8b87003a38bc5c2829917063c1416f8313064a2e1c03d807f0e5e2aa440386cf0e3e1f8c2e985e30d4e1aec3608bbb10ee27d41be889f10760852192cd3910da263c32b840b064a0fd41fb81c118021f2419d43259a7221b479b847911f61c7c03f87e31f9638bc5c28f1518fa323441f89d5191236fc6db85b915cd0c4e5c3829917060b7c40386cf170a041c38f801d07be115c2068437095a2cd43db81631a86251c3cf856c85332d1403f428f9d82252203fcb85179e01fa111c88d1126191a03fc07f17062dd4111807f17063c1423f8da31412263c717828f0446201c38f86cf170e01ec2e989f510ee33041bf88e511c2238c46f837d196a2eec591826b1726065c50a428f9e6e34e405d89d507ad09ae5a3838c84472e1c03f8b83003a2e1416f822f075609aa03fc47f16322e140838b87003a211403f82f30446134403d828f10f615b450082b114262af4403837517fd0a3e3208b8709a2274c179884516320a3c32080970d7d0a3e2b68a0106fe0ac450983f5157a2d04600837d076a161c49080dc844700745c28b8700fe274c1798f371d7211fc2758f771f0a368c504898f11f63f2c7178e050b4a201c32b840b044621ec43c88750ada3e7c5008d39017627541928c6d19ce36dc2a484190429088e7178eb91b4628244c785a51c0a195c20588070e3e1b3c00e8b85170e01fc4e982f31e6e11fc4228b1909d63ddc7c288fb1f960a3c717801d170a2e1c03f89d305e63cdc23f8f85020e23ec1668f9f13b616943678e050ae63b344228eb9163213ac7bb8b870446284c27f8abd044a17441be8549156e1064450854f11ae149c49a4223900e1c7c367884505622cd43db8289114622845538aa31a4234b43d888d701be149c07089ff13d6215c1118cbb0866165c38e428f8ada28043318d3901763e7c4ea832518da) (ReplayFast.packedGroup 6 0x37c413f81c31c6205f46298c8d076e2e1c5c081a91d9a37e46da8b7f170a3e7c2208bcf1a721f844ef855d090a381475c848d0306072c694837b0ae63b043348da30d1e12a434e84d385d634bc1ebcf8507ad12b65c08ba31709082e105843116fd082e5c28bcf16fe201455b820b06e725842e68552841713ac7c2808d1f3e2dfc4028db51a4e12346d184810ab637c413f81c318a60ca475c865d1d9a15cc3358df91e6e082c7028e0d06e62dec3b98d390a92277c2dc84d709a6253c35784ad086b13bc7bb83c684172e1c79b84eb16fe2adc7c2808d1f3e2014693855b1be209fc0e18c5306523ae432e8ecd0ae619ac2468da31b6a082c0d184e116ea0cdc7bb8f03142611a46088d390a92277c2dc823d129e19445e9843482cf231c0b3450d84be15d2278cd3913be072a277cb85170e243c3cf891e89c32e1c26881a3095e0bcc24c44cd8ca22e3415f44c78c6a1dd21b5c36b1e1112a62548db5098e2dfa246c84515522aea046cdb51a4e34e44ef855d16fe123440585491e0a156c6f8827f03861384717817d18a632341db8469170637e414c8547156e18d42188f1508f22dd433b88631c0a38342668a311f3e060c7848f19062e0c6412d808d0429096e79b825a89c312345c18b87035212c45bf82df0932325459a8b9d0c9e135c342885713361de2269cd2718150dce328837309a513663f586a10a662aa436884d512721bfc36644d38ca20afc4578c8518d5133663589890c85131e39b8985173112b66f88db516fe2ff44c282d6895322bc5cc448d970a2e0c5c08b87035211043f9448587ca121467789890479121662283e487bb2dfc3428ab70a9220441ee43e59c0a38345ad8a29171d070e2ad81c2854f3c0c14c417b93f605ea11fc9eb047d024e1fa83f7012505de47e83e482e705dc0b9817902ea0a9a23fccdb18e9024e0498b8088f711a45448c7f06cd11b638c80e488ab01ec5c0809b00f62e0408183f8846f28044fa85668127024c11b444d93e223f44a943e596660f9221ec4a9093110d616b83c681a316440684429877e2192206c4b315990fee5cc8cda87af220c27583d6878f34a476086691daa2a7464186950d1e0f1a1f2c85b13da26021f1c57314d90dee2b9877286f30de41bd8b9087af1a541eb43e191f60efa08bc8fb022d0ae633b8ce3153a218c34a8ac305710d9e33b8863153a0d9a1ebc3131f2e0f5c15a43c786262b0c1e382b487af156417d43cb93ba0e6a1e3ca7b05f50ede76685730cd50c46188869687333c7c798438d9e3a1a2a1bacf1d1e610d564c786568657194c32b4329931e1952005c00b0ca90c96329865486273f2c325430d9f96121217dcfcb0869029605287828587284c4a542b7810e0f8a151c31317010a3e5bc8b86851325ec2b2427189a609c213dc9e9170109a66518b84811f0ca45c1408d811a023a12acb63170909361518b7e848f178c5c040c7835a031a11ec2210b1508c622c8254845306b4263422382461eb2110c5790eed07fe02e820c8107201c2dc808280f701ec5c24117822e32220fdc81912b107ce2348688833f278c29541839d720a3a082ccdb1e1101ee5c3801d030601ec0cf8a13020a211458c82c508de041c5c58a3d0cce069c4e984db0441067e1ef8b86820b04145c3417b911e213a082c01d00f6069c0c1810507d6008442d8107033e284c58c8845157a216c4fd887b02f623441bf8ab311ca23841be83010b0e164c06e862313b20824111419f82c21f04661821b012e13fa06fc8e5046101ee5c3818307ea0fdc5c182e701be100403d403f84d200fa06fcb83020a203203dc0df00f62e1a06fcb87003a07cc42d81611572060c0838b8b17060eac50983f507ee0b9c0cf803704d616cc06f8647108e0ca20f9c01d1706060c082817b00f62e1a0bdc9fb10b605845598b8710f60dfc470827305960b3450983f70f7613fc3e4827b0b3e188c319817b0c5e08c206fc9fb1506037c34941839946060a0cfc5d31819060e5c3810500f6041c00e885b02c227cc3dd87e082c327ec1e6415993f62362082c01d020a2e1c38f807b0bce067a082c01d170605641628807020a05640b0410580422e1c082818282b32e0c38f801d16662e1c03d89fb01e634ec36787330baa056458d419f9a761b4c57d418387560b9c58d83a10baa0aea0bdcb13162e1fda0b0cb8707d6041c3dc41538a9603ca0a7c5d3100e1e920a2c9cf00d504164f880f38ba60ada06fc2030a36164c31140838a7e18c421440799c0a1694579401d970a01e400e83eb170d01963bc87dc8083015c084401d970a007403c8b8707be01ec1fa83f71426010406f833b05e62b0404186291706260c03280f30acd020e693855b131e2e1400e8b8700f20fdc1ef804101be34e462889c713aa195403d85b9100e253c4ef833b07ea2b041798f371f96284c78a8eb9155218a40828b831e0a13bc7cf84791b6e157466886130cba11545db855f010503ce43d8a010d9e054a06fc079170a2e1c1ef80411426007455486291706037c5c3804100f22e141ef801d00f61cbc1e5862903262e0a06fc23d10ee27d40da827301072e1c16f8229096211ca020cb85003a01e45c3804106763b341fb83f515820bcc79b8da31412263c2dc85a5023e0f7c03d84eb1eee3f2c7c28a131e2a3ae42b980f30d8e)) (q (ReplayFast.packedGroup 6 0xe520eecb8504620b9c25882c51c5e31a428e83a50642077408883ed15ae012c47942b38fe6284c4308b3516fe041402881f5056621845bf805109a212a2159c4d10b72202c1738b85058a0acc258859d0d0a1e0415f81dd06420f041d042bf8f3a23aa082cb8309620b9c082841a82db218c18b8586820b2e1402881050416041c47d88071c0a170c1ef8f7714262e0c17384b11e0a16e44ef8f9f09d63e1475c8d270ab637c4293827f08f234e408185670c26383432e865908d2218461e8b3509920afc4038a13170616e4218885b13f61b0c69d822b1572152c248841d02da19f428382e500da33d215fcf150cee04246db851f0ab20a641b388631e6e0bac43b89f507ae08ac18b84911e3219f4784814503062aa40a8418f95062fb2084c567100e16e434285470c9e2adc4cd849110ae345c61883651536239445b8a23050504165c282c51c0a170c1ef8f77170608c41738f0513be3e7c0288eb90ab637c4293827f08f2218461e84c90206184c32e818f11f6041c2378c23171604245c282c5031e308c47d8eb90ab637c4293827f0206184c32e8e051c1a2e0c43084c905ce30f423c80510b86284c1188f05139636dc28f856b0ab228e423482bf1e6e158c082833b1c5d041675c8a311d8231fc2c585d50209042678a84f1058a041c2378b8b08f208c417381091d72156c6f8852704fe040c309865d1c0a38342758f8500ae31a46468a3908d211fc79b856306ce2ebc256410982121bc41d28b9107f238bc23f44f19b6e147c2b58559147211a41f28e2f18d214742b28ad689531a1429243e58cee13ac7c28eb9186e3b0463f836710c60f9479b447f9d72349c2ad8df10a4e09fc08186130cba323451c84690cee381469c84bb1b460af432184851d8231fc43183e585d60f5c18b8f191e1215d42f742bf900e16e467889f1119e03ca0c7cdf10206381469c8b8308f22e142e183df1eee3c144ef8f9f00a22dfc6da84f10a3e272c78a85e30212063c0888e2f097612a20c7cb8305ce2e1416280511f3e277c78285c307be3ddc23c8e051be2040c7068b7f09e2349c2ad827f0c260afc75c85270cba28e423489cb1e2a178c37883a5021219dc6da8d3910c2132461e823109620fb45c88baf07ca063c5fe8ad71d8231fc025886303ba0bac63783d71b460c5c2b0847e8bc7156c6f8827f0206184c7028e0d09e20afc6da851f16fe34e47c2805718d20e5425484bb1e6d12a675c8d270ab637c4293827f0c2619747028e0d057e28e4234867716fe12142708ec118fe12a2292c3150a490f962ad8df10a4e3ae4717840b1c0a09fc5d78a61191a28e4234867716fe36d425d8da307ca12047608c7f0baa12a643184a88bab37c45c88baf031e19222e8c1c90559170e5c187f289530bac66d84a88b67336c34740e996fe1a144ed8845160e23c453281231a2203a226cc57907c2368c26c8db6819f033c316423f954608fa1b6c685156e21dc1b6823314c9149643986ec897720142e389cf096e1a8426e8ae3097512f678585e2897720142e389cf0a662aa425b87eb0da212ec26e8a9b12722c0410b44bb8dfa1b32254cf0909760f5a1cace0509d6156c6f885271d72102c51c84f114623b045268bf906ce0f641ee84e0850f028c0678bfa8207277c69c8d271bf2045c63140519a4e156c6f885271d7238c42058b81049209fc5c28287022234e44ef85b31b4615e415e8c53191a28e41108ec1149a2fe42ea8b831e0621144ed8c7f0882027402881030a6a170c5418b9919b63c242f18f37072a0e5c5ca849719f632bc2238409097a14b438b825f19e5040e5c08b8502221104143809d00a238c4693855b1be209fc2d98da30af2314c6468eb91a72277c15e82210baa3c0c63f8b830a4e102c51c8ec1149a2fe40818b81170a04442208287013a01447188d270ab637c413f85b31b4615e46298c8d1d7234e44ef82bd044217547818c7f1706276c293840b14723b045268bf90a4a20547cf87fb04d20b146888f7716fe2c2c2548b830b7a0acc18082f31a0e20ac4b6870c89533c5433483371c0a190c2548cdb1e121a3c2f18f1905d63cdc1eb88770bfa0c5a081c08d03063c242f181030ba23cda2fec80309d101463dc80510119178e7608a4d1f3e2e142c585a30cd21a3c48785ad958616b22eacb8508821fca2e8c877072e32bc0a245c39936302c44389a91c0908866d182211be212140a845b38b662e1422087f28b6712345c1405180a22c922d6c3190b433ddc1eb447187ea0fdc56084708b173e7c5c2868916d62b0c18c83d7121e3dda269c68f09a5161e17583d68afb0f642bac1c9173115ae28f836e89db28cc5fb43f984ce2b5a1b6c9db09da250c40041039702040c1b683f9102a1ad22b3c5b9100e267a2b2c3a5104905ee399817a847f386c5338a5b016e08fa2afcad1105111c616284708abb3c642b98c6684fb386470d85a114b61e8c13e42b997063c1423c82b88ab337c42ac436d86da2e022acccbf0999149e13f8328851f2e1c1ef89a1021a0454147444d889a140a291ca1314dd13c669384f08a3f349c5b741cb88f2072c5c1451b9be223e460c81cb17810f966f881c31bf236d45bf8da309020f92270cda31c0a12a2256cb5b18fd072e29a8adf14690236046843116fd0236046820b095a3ddc78a8d270ab6) (ReplayFast.packedGroup 6 0x5ce1288b4e82a3128c1694131882613444aa8bd90f9d012601f8d271d723c145c28b8305ce0b145cf8f7708f21cc47c284eb1f3e277c5d38413078204c40a88ba51e2a05cc2dd8c8102220fb40248ba710220b9c3988ba50d0a0f045cf82c50e3e187c35886ad0a3a1c040e8817f03ba2cd424c8bd9060a184442e822082ff125459a8490809301241738a130fe9012611583f707ea2b0412e86f100921f441d283a911e612645ec817e82e716942ad8e0506aa070c4ea8c1f0cba3cdc6658c691a7232345ea8172837f2e0440281be845712541648d11166a2d2c3e7422184460b0a0eeccb5160e118a0e8ca1303931c5c24a8b35133505fe25187cf172211ac5c54173947211ea0a8cb83170a0f042098b9f007e2dfc098ca6908de0b141738ba7023e1f645c5846314260fd42388ac10b76320412e82350fa2085c3e787010cde2f645208b35107632d43a585c50e4101863a282c505ce2dfc083846f04d229a4224846307ea2dfc237810716660b145d3859d158208d44d1867d02a2124c0988061126e2fec50089f1188505462dc802117f5042622087f2820b2e0454d82a281d3331c288405f88f22daa02cc4790d1100fe01f8b8507d62fba028c17f147500fe01f85731d9a3ae4693855b1be2149c13f8105091a368c2bc8c530cba19ac6fc8051041623ec4ef8f9f170a13ac7c282f300b2243c7bb80e9170a00fc0828051121e3ddc02c88071a4e156c6f8827f091a368c2bc8c531bf2082c47d89df1f3e17944fa8877198209cc69c82bd0ab205cc02f83150b9a033a02fc5731d9a3ae42ad8df10a4e09fc6d1857918a619743358b7b0ee63c5447d8db702a23b040c186690d1e0bac1eb8d2f15b2155c2b08e2f1c0a092402f40e99e6e34e415e823d0ab22dec3b983c702a22e3c71781c90212284c5088a0f092a2cd40744109956e30442dc8df11c0a04241b78bfd1c3614d43b68bc483931f8432083f5140d033e38b80ce80bf017c3aa4173847e0722074c68513360d92067c9f510ee09cc37c83150d0a152455b82331536153c21188690cc20d9202cc10500a2201c2dc86d313f607445998d3b04561514107871719d100fe06782f31e2a3ae4693855b1be2149c13f810500a22e140748b451b4615e4629865d020e0b14237844908b210bc7bb8b8b04d2284c61189db108a277c7cf84eb1f0a08845c28105058a03a4237842f04d2284c14380cf05e630f41e08f151d72349c2ad8df10a4e09fc0288b451b4615e4629865d1bf2041c22484591eee2e2c1fa8c2314d223ec4ef8f9f03ba3c0c69c82bd0ab228e4234805919360acc7028271140e05cc71783e511f230645f2803e8567277c69c810500a22e140748b451a4e3e7c1628c2304d2284c083846f171611242178f77019e3c54179828703ba3c0c02c81511be2368c2bc8df90ab609fc62988fb057a156475c8ec1149a149c32e8a3908d219a463f8db708b20ab47178c6904922bdc13783f91922218c17583d7062e3c6478485ef03921582110cf37199631a469c82bd191a088451c8ec1149a2fe43348a9d07ae2b0c34785ef05663c0c63f83670ace103c28d852f1c0a1c04204841a85670bcc61e84b110c211cc2b184c91c0a1752156cd391a4e37c464d8db71d72156c293827f0af2314c32e8df9057a156451c84691e2a0f9439b81cb19b60ab426940598bca201c2dc8685072a016453e8ab1081229dc59a849880b3254402c41dd80a204145c282c501d211bc21782691426033c78a8eb91a4e156c6f8852704fe2d146d1857918a619740838f77171623ec4ef8f9f0962218423981dd08f22cd47028c8d1a720af451c836f04423b045268bf90afa19dc43182eb07ae04246db858f19b617446974287908a2c4453f8cb8819f0bcc0748051170a0414162842f04d2284c083846f1716276c42285b9100e16740678b7509a21e9c40c8b9b0a060a1c576896905dd033e02888071d72349c0828b8501d22d144ef8da305e60b1421782691426041c2378b8b0782033c15e8ccb18d234e41108ec11be215e46fc855b04fe314c47d8559149a149c32e8a3917f23cdc2d185b9056638140288eb91a4e04145c280e9168a277c6d182f3058a10bc1348a13020e11bc5c583c1019e0af46658c691a7208847608df10af237e42ad827f18a623ec2ac8a4d0a4e197451c8bf91e6e30f42248459184621842b189cb09922ebc2ea82ad19b60f6425e42b39e0631fc2c58f090d860f9c69d40cf908a14b443989f111fa11bc4ed85b9100e16740e88b331536229c68482d90bce1a0c3c4834d16ea1e9c556853b05de140c06740e985663c0c75c8d270ab637c4293827f0386314c32e8b8506420db46658c69191a28e42348f37121e3ddc1798f151bf236d45bf810513be3e7c2758f8500a203a45098d390a3e12147608c7f0cd229341b38a9d18320f5c2468ab7182231745618da30aaa1a342d940e996fe1a144058b85058a276c4228ce51a820cdc68384951a3a2cd44cd871701d2161409b851086db04141b68050872b2ad450c436d96fe0c5440586350df2152410a432196fe041402886350da627ec201859906c90ace2ad8df104fe070c6298df9170a04147cf8f8500a212c44308b9f1eee0acc78a847308f2381470681dd191a0c84028810510c21fcc5098b3516fe16e41b643219e6e))) (q (q (ReplayFast.packedGroup 6 0xaec2318b7d00f101f65c282c5007e015c3f2804917062b4c16e858913b62c64422801d060626ec288833b16fe16e467c86850b8230b40918133042e1c0423181eb157224ec25c4079887632d2032c0e503f5015e5c2803f0092015c4dd810905b9015e5c08b85022200fc02b8b9f07be115c06e85aa80af2e045c28111007e015c5bf806515a60b9c5d28431084a0332032cb8500ca2e1417987311d72156c02b81c313aa0ca462b86130cba38c46468a3916fe3ddc7cf8f371702044401f8a8910223b045268bf90cd22a741eb8ac30d1e060c66584130b7a027c04e895509fe2b74688822b121a1fcc5078597170621c4422893080af2e1401f805702122b4a02bcb8500f22e0c0328b85007e015c0b9812e80f304245c2406b90b61f9435889fb00c205841bf8ab910f605fc231821680c3237c1be8503043901265c2890f00d60124218806b007e2b4c03087e510b601e40b6887910ea2dc443087f3142605bc3378a8300fa2ec457e84cf16262c5c3b28aaf02a105be5c2806b007e2b4c3f98a13009201845bf816d18aa21ec03c8021020e1ac40b7817f81460b942dc89550ffe203c4f0888913ae22140eb416f90b6085c0b7829b08c6256c469416f8e02085c20b846282db00fc5bf8061009201ac03c802110b61f9456987f3166e284c358816d0cde2a0c57e8bb114f22c4c58b8765155e05420b6c85b06fa05620a8c5b9195504767bb816c80fb2ccc130859b031d01e642a8ad280d701ac4878b8480d7156c01f8061003a070c4ea832900920bcc78a85731d9a3ae47bb8b850e623e142758f9f00d62e0c782807d023a197443b866b1e6e11a415c8b7b18ae01e208ec06b0092018401f82f3170a1cc47cf84eb1f0a3ddc00e8b7f156e202c2a48f051706156c0e189d506523c542b98ecd1d72315c309865d0cd611a403c8b7b05723cdc4e7851713ea131401e855280fb1ea441f4079973a01e2035c03f00c200745bf82f3156e10643f2858913b601ac43a8993023a137c2e08c2d11160f24358850302a2074a035c061009200fc3f28589003a2dfc20c807d13b62adc1e4806a82a30a6c0f58a13105501ae3f285b90d622f1c0b7806a80c301845c08ba3170903765c182dd091a0c0c17e835b092d01860308b8302122e12030cb8500ca3e7c0248ecd0ae638c475c855b091a368c2bc89d50652102c3358f77007e381460f8c8d16f61dcc02b85a300c2272c5bf8db711f6120439b8c6d15b22a24760818307b23c2c3448b6b05d60f5c5618f370b76132a032cb8105e6110450d406190aa2b4a02bc5731d9a38c475c8d270ab612346d1857913aa0ca4205866b183e32345bd877317022e140888f9f108a3ddc01f82f30e623e1427589df00ca015c12e8811013a027c15e85d900c213fc5448931078e32bc1cb8f3680cb0bcc3988f851c62349c2468da3007e276c2c489df07a614a402b881100c32adc2a484eb0ae63b3475c8d270ab612346d1857913aa0ca4205866b183e32345bd87731eee0af42ec8a89078e3cdc2dd887713ea109c549876b02e1015e78a85731d9a38c475c855b0af22754194840b0cd6307c6468b7b0ee638147bb8b7f1b6e23ec69c8bab0b1e3b040c1866915b2134a024c04900c213445b940498092211401f8b1900ae01943f289db0b12037456985b9185a054401f80490b12276c03287e50b7230b448b81f7120623fc197835d16e20fcc2fb880f0d8905465628301157a284c3f940dd970a0b140248845007e2c6402b806503ee1f9403089db0b12007426883c105e60cdc5bf8499076616e450984190a5e2d7455e872902a200745bf88451632284c55e81f71872276c2e08589120e071c1d0880b063e16fc358850301ba048c24e899905a1054616e8c1d063e085c0f883a080af1fec0248845007e2c64032805703ee1f9403089db0b12054456982e7170a044416282f10b7208d41f68c2d047a23f45628301157a284c3f94151803a1344179865f16fe2e144d8833b0a3a0c7c57540cd846a2f9c1f6815080cb0184024806517021fec5c284d1003e197c17983370c820fd4560817f063e1bc2032c06109a22e041798495170a332c32083f515810186032803f15a62e145d2806080cb03345c28049007e16ec0978b7f037e1fec11f82dd0e2a05fc48387e500c908fe01f85bb0fb60bcc1e0884513b616241228279047d091608882c51a222e2c1fb83f5008e2b0418d83a2847f2ce44228b190a5a1c5c43887cf0c8e06845278b4a82ff044401f84411a2209b2097c2c5163211bc00e8107085e09a45348b8b08c62e0450983f5025e2b0412e40cd807e2e140668ad3174a0182066c049007e2e140b982c513b6332c1798731019a2e14665803f003a2e0404e809f0a1503365bf8685102231244aa8111013a027c56e883d166a24346a08d111696165c68b852903c2033407e41738b7a332a024c049170a0b145c182e7046a08fc5c082f102222f9c1f68173074a0ef41d1809d013e13fc19b4173972213f40bf415182220bc416282e70ac608f40a88b9109fa0e040b9423f97062e141738049046a0b1412282f10222015c1f684d10a3a10f411f4245974e00fa11fc3a503b908f62b1839b0752077211ac4a3098612620eec265048a2e420a8c2c505ce158c238811105e20b14173815109fa11445c8817f8752) (ReplayFast.packedGroup 6 0x2f3c2378b87112211e47828d270ab637c42938eb9035238bc2058b810346381478a827f1a72277c0a781171b4600646fc8c53176e11145c58f9f11f60af402f8ec114723ddc5268bf907c901f602085c710ee273c29987eb1552135202fcd271a72277c32140579b6e15ac5bf404180be13ac7c280571e6e01242ad8df10a4e09fc01f8eb90ae62e14020848d1b4615e4629865d170e00645db8ec1147229345fc809f0092015c02f8041007e2e1c0d1807d1f3e201455b8d270ab637c413f848d1b4615e46298bb700323ae4293865d14723b045268bf90cd206a47178e05170a1e7c42289db1e6e34e44ef85490c8603347cf8b87020e10bc2378b1d1eee2e2c5098a9d07ae103c6088ac30a5e296c1fd868e819b0a2c27086af0bde13bc34785ac813f3b3410581071f3e10d203ec0490ab637c413f8041091a368c2bc8c53007e2e1c5db80191d72149c32e8a391d8229345fc866900be2e1479b8b7f020e01f40c1868f15860c647cf84ef0b4101f6020848d00be2e145bf8107170e00fc3cf846f171610bc7bb88fb1b6e0124693855b1be209fc6d1857918a62edc00c8eb90a4e197451c8ec1149a2fe433481a91c5e068c70284eb1f0a3c5469c89df1f3e027c2d482ac808301245c184791e0a015c2b98f371e2a349c2ad8df10a4e09fc01f81ab1d7234e44ef85b900823b34105811718a6197433584690cee2e1c0d48bb70532201c4318ac3063201f46db84b70032060c7cf825a80fb01245c184791e2a01047828d270ab637c413f89df1a72015c105811718a600fc5c38bb70532218c2b98ecd1d72149c32e866b08d219dc79b8ac3063237e45ba8e051c1a06a4717856b1462060c7cf825a8083015c2dc8049170611e4782805f170a15cc2758f851e6e3c542ad8df10a4e09fc01f81ab1d720104717840b170e201c7cf807d096e00640818ec10c262edc52684ed14721dcc1b38f7705520a3a03ecf9f170601245ba8e05170e349c2ad8df10a4e3ae402b80411c5e102c16289df1a7211e4782805f09d63e1479b8f1504fe00fc5bf8db7022e15ac6fc8c53176e383451c8a3108d231fc1b385b11eed017e5c28bce80af00fc5c081a9170d012602b805f009201f4254409d9666044c55c846f01aa232c3808842810710fc5c2407d807e068c5c34049970a2dfc02b805f00fa00fc0d58b870346041c3cf808310ee2ccc2b3873302f601240a2408396fe171c04e407d96fe2e1c5c2803f035e06b40838b2480bf00fc0d58b8703461f5402f406b8cfe123a02fcb850ab637c42938eb900d638bc2058b7f1b6e0f8401f8b8704fe314c5db8a391e6e1e7c03e8ecd0ae62dec3b980cd00be2e0c78185a3091a0a6400c8689020e060c7848b6b15860c647cf891f1eee0f5a02fcf9f007e2e1c0d180cd16663ae45bf855b1b6e0f846f8827f18a62edc03e8ecd16f6149c0358e2f081628e42b987730f3e38146fc8e0d1e6e015c0d585670a3e020c399836f06fa28c45dc81831e0a0f8c784805900be2b0c18c8107123e3ddc1eb40cd96fe119c5c383eb007e1e7c672407d970e00fc3cf81a300ae01f45bf85b9013b2ccc01f81ab0ace34ec0418733042e233c6528a13163901f63a28b8680d700fc0d48b8680af00fc5c081a9170d00fe01f8b8680932aac3e0403f807e01241798b94809300fc1ef8b84807f00fc02b8ad30fe600fc02b8ad305ce01243378a13170a0fac5418afd159e2cd40c74057807e015c02482f300d60bcc01f8057003a2dfc024866f14262e141f58a830cf62bf40d8849080d71c7c00e8b7f066e125459a878d0aa101265c28049121d01863fd87ed19f1012603e803f00ae2e1404e8ad305ce0d1402480cd10b61f9421889fb00c22dfc083802102b20f34035887b142627ca066c5b900ad012602b803f013a01245c285b900fa1ac41628ad305ce0d14268833708262b3c50989550262085c38082051546312c0668b7f03ea2cbc4bb897316420dc2066c46f1971027601f8057003a0274179807d09a22b3c19b80cd14262dfc55b81090fca0184358858913b628dc61685b711161f3a084c7a9170503362dc8056813f3ae416b8ec11e6e332c1b38c69105e0f6204ec03f0092015c5c2807d0e8a027417987a8813b00745bf868505e60b142dc841309a22b3c3f28b8305ba162442285c1066e26ec2888c2d14260cec09987cf042e1c0467c8aab03d6088c53a407d807e015c04f807d013a272c5bf80211a75027604e8b8507d60fc203ec07d007e015c00e8b7f019a027c402810b013a0b9c7cf84d70ae63b3475c8e050ab600fc2d2835500ae00740e189d5107e19743358b7f0a8e36d402487cd0d4238bc6d18c8d09022dec3b9801d16fe2adc34284eb1f0a15cc7668f771d7207440ae81cd1e6e23a464b83c681bb27044da85b4819b02745c283eb07e1027e2dc8056813b00fc5c280570fca2e0c56982dd0b12276c58c8845003a0c0c2888b7f100a1a1455b809d0b72015a04ecc2d0216085c380893b10a212e203ec057007e2e1403e85b905ce1d1403c803f00ae2e14024807d0e8a00745bf84190782104c17385b9058a1f94358843b042e02744e089bb062a263432d409d8e0200745bf868506760e8467c81230d5a118c0e88ab914ca29d459a885d060a126203ccb33058a1c7c3f28807174a2dfc083802108de)) (q (ReplayFast.packedGroup 6 0x324146870881c32f1c03980e1114108762a4823719b22a420fac87b10ee0ffa0d3cb83034e2c645bf841910e6174c47e89c9037a07d426d8779093a14e455c8d4b08e907be0c18b7f03de2e0c31a8549156e026c22e83ff08b60f341da88570a262bec60486210b0203dc3f8420b8c6e2832102c5991a1107ee42b807c83ef3c54781855d06e9015602a8aa0804f009c5c341ef956e07ba0fac8731a1610c46848d11044e10641fa834e83cb106418a82a483af06d426884f305be2f645878afc83a727d433941c3970621144e48b1910ee15fa08cc9a110d634445098abc822f3e14275811680cb2dfc4088385170621144e48b190e2a106426d81c3164e019412f811912c629643c241d19392211403241c793ce19120e1cb830e2a17744e48845152906fe4088274804f009c2bd41bd963227244228aa48377272443e88390afd06c60c18b7f0222093c2bd83b903561c2a0c1c455170d05fe5b58bcb073103e678180f9170505ee54d850d041d05ce37c807c82df2b0c0b6c88301ad05865bf8805156e0dca07cc86306ea146c07c400b8556002a0aec9fd0015056608489fc82a3322c0a7cc450f2a28c20a2c5b9025504ce59a8414801327bc004409f9c0a208a035c06b167a027a098c97b1a1d04be766836a823b1c8c5f1411795860c6434a80cf022e0ad2081cf950205008654d8020822f220c06b82fa82270b7c63c410b8ab60f840e1410995aa21b456541039f320c7206ecf970619035e7cb8a52819f3e7c18940cd8ee60e3204fc67507190236234838c81071dcc33b406b8cea1a2202fc631089901663bd801880af0c3c1db404182fa0eda01fcb831632301a010c06b041d0076599818e80332e1400c8ae1003201045bf8059003a00842dc8d3a803b00fc5c38b7f020e1e7c1e74019807e2e1c0d180411d7200fc02b8059170e156c00e81c300be14d406b857313aa0ca4365865d14723b345bd8773049a00640c186691d82189c0d5801d16fe20144098b351e2a0f245c18f051e123c645c2843707922e0c23c8f1501063e7c08e4083970a0fac5f7405f80be00fc0d18b8680f306f40dd892680bf01e47c280570ae63b3475c855b0082016400e81c313aa0ca460f865d0cd600fc5c38bb716f61dcc5bf84eb00be00fc0d48b8680bf017c79b801d16fe1f940d585b919f209ec7cf86af003210d202fc059100a015c02085c70216017a03ccbcf1709017e06e81be80b300fc5c081a9170d015e5c3805f00ae010402c87e50b12276c01f8b850b7230b40d1808307920c044fc830300f1017e01f8b8703463ae401f8b8700ae010402c8b85011a0b1417985b90fb60064760858913b61f9461684b51f0a0f041d08f9f1e6e156c00e81c313aa0ca402f8e2f08162dfc78a8c1f100a33e4646810b024628e4526847713422fe47bb83c909d2085c1b3846309da011c18d8f02811b015c4228041163200fc2c4805900be00745bf8b870fca06ac2e385c913b630b42e082970d0a0f2435583ef13f2307410b81eb170a048c4e082c5143a2aac1108d1080bf00fc0d48b8680b32e0401f81a9170d015e5c2805717022e0c5c385b90e8a0b9c02c8041007e068c03c405980ae38bc75c855b00822e0400e81c313aa0ca42058b7f1f3e1f945c38f05170600fc0d58c570b7220c457386130246006464689a1147231fc7bb846900920164175805f007e015c0d58041170200745bf87e5106232b44dd8041003a2dfc35586ad131a1de442b8be080bf3cdc3a28ac307ad015e5c381a9007d012678a847910c501065c28057007e2e1c0d4804117021be403e8049179e2e1c01f81ad035e1afc2ad8df104fe015c2468da30af2314c5db80191d72149c0d48e2f081628e47608a4d06f619a40208b811e2a06ac47d810700be060c3478f9f123e3ddc17583d71a5e2b640468db70a8e108c067408d80ae12346d1803f170e06a471781a31c0a1cda02fc057007e2e1c0d48b810082041c5e781ad035e1afc43b89cf07fa21142378b8b0efa175c58e85671426233202bcb85008200fc5c381a91702015c02f89bb05da01f65bf88050b9a131a02fc05716fe2f3c55b803f170e068c0d48b81100a06ac54580410b8e2c0c43b89cf07fa3c142ad8df10a4e3ae4717840b04fe070c6298bb7147211a40248f150976006463f838d1d8236d46d184811f3e02344488df90d0a2e0c23c8e0509de3ddc08e8f191e12336c119805f110e2f4c0e68a130152079202fcab71be231ac1f28b99155614d45d081cc80af2e1c5c182df1be200fc5eb805718f23e7c083805f008221dc01f8b8703522e042e389cf0ab6136202fcdf909de01245c184791e2a3c142ad8df10a4e3ae401f8b87035238bc20585731d9a19ac23486771702068c702827f0c2638346468299023a3c64784818300322d6c29a807c80af01245c184791e2a3c14693855b1be2149c75c803f170e06a4717840b04fe34e44ef811718a62edc51c84690cee06bc4488b8100be01040668f771f3e2f3c23781a300ae041c5c5847e80af349c2ad8df104fe34e44ef811718a600fc5c38bb7034638146fc8e0d035238bc02b8a311d723b045268b8100823e7c2378891009226ec176809f1b4623ec083842f17163ddc15640cd87be157a04fc80710ee227439787e9116a085202fc041007e06ac08380491706) (ReplayFast.packedGroup 6 0x12e27e84ab075a094a022c04b00ea02045c840398072011203dc07b0031060e5ad81cb10c505c613f8c5314c231c41df412193c60eac0908b8282d706940ff4121908a19e201dc2cd024200ea09ec37d00b103f6018825901fa2c2208ec45711a90466125800d064e018c2cf8bdc81b312bc06c410d9e2a246462f851b07a103ae5c183ab011d01ee013807b170101de1ef8b9480d3220c03b406198ce03aa01fcb850232009c01f8b8100f601a409e8b7f100a1c7c34283850ba6115c1ef84e3021a1fb403081150f560be45a6811d16fe10645c188450e2a09ac4e488050e3e1c5c107825f03e206843f885e110ba1d3c2a88709166a2c8c531896b132a343a09ec027170201ec0b0411d9a3a0b146a04119807e009c5c0807b16fe1a140348b831632211438a89c9100a1c7c1c2841909b60464107825f17c21fc43b187591826293c2a841199702174c5bf88050e3e1ab429c8d1d048e1c043af875315fa29642a84069804e2e0403d816100d20f7c3fc8ad1022a2bc2034c027170201ec01f806918562d1c5a68b7f0d9e1a14402871f02322cd42a881bf0f16037c5c0875b0ea61d5c67c8afd141e1de208cc027170201ec0b082df02320fd41fb840082330b7c1584069804e2e0403d8b7f00d2117c08c83df0fd904660138b8100f62dfc01f88050ba61b3c1ca871f0d0217243f380df144e1a1408c8b350aa206fc3a687510e85046603482df07820b144b38099134d037e0e3843280d3009c5c0807b02c100fe5c2806907be00fc0d587e080d3009c5c0807b16fe037c01f811900d2047406f803f09a206ac16f844b07ea0fdc200411d89a22c644228b8104d61ca439381ab0ba6202c17983c1066e284c6988abd023a2d344da89bb0fa61d243228734823b2c6442289c9170209ac26d85d310162d4412f89c50fa617844fb819880d32c6442289c904d61c9c39484db0ba62dfc40588fd078a0b145a687c5023a1c9c39484db0ba627241e287c5169a27c40de88fd1632211413581ab16fe202c3148d090c8a1b5c2a18343032e0a245628747161a1cd45558a1300d2113a08ec443094e1d246848b0d0dae150c55184e7068504665ba8b82807f20240138b8100f62dfc06f813d02e210640c1871509b6134458c884504d6272440585d3058a0f0432082f30232284c1fa8d310f921bc41d6803f169a26d44dd85e10d522294322811d048e1abc356877907da12745f0846b030d046617982c51702106438a84db09a22c64422826b1392174c4058495037204645a689b51376178435488a50c8a069c3ae811d127e1c5c30782a102d5069e12386af0d5a344438b81d082331c5458c88451702202c2e98b510f5618f412f8d11023206ea0ccc1f1041e2f8410b885d119214f41a8899d0b3e0a7c31541879852232201fcb19108a34c45c084190e2a136c13589c90ba6202c5a886dd0bee18f412f803f12fe27143ae89f70d21060e16f8027170201ec5bf80df027a106440585d30f96060c1fa83f70801060e16f84d10896185c0db81b9177a0c8c6728d2304360d5a0b8c027170201ec0f28b7e827b2e0c16f80df027a0fd41fb8400827b10445c1411d8ec21d7457e40df9012009c5c0807b16fe202c2e981d30a9227d443b811d163204f450980df06fd04f617986b8823b2e0c5ba410382fe2b0c4418699019e0ad417d8a8501ad01a6184806881270bac04940fd979204f203bc0dd11de040c03b407998fe24044318c6715863c6448c807881d70bac78c80938d2a0c5c04940e181ae220c56180c980920192004cb4d001101e618c8c9f062201e2049c88300f3033c06b807785f60ad2032c90103ed009e5c2802703262e0c0888065170e2c64422811880cb2e140138b8713a6064c3fd87151706211458c809b058a0bcc37889e3075a04440c18b7f049e0ee41f683c10d0a01e438f841904d60e542e9899300ca284c6988093004e2e140c98b83170e1fec422809b058a0bcc37883a7075a274c08883ed049e0f040c184d1036a0bc40ee8241034e197c0fe807717e5024e367849d157211ac68e825f17c207c42ee885d042e30a429e80eb06b101961358caf1436019203cc027170a064c5c18b870ff6211404d82c505e61bc44f189d30222060c5bf824f07721a141468929036201e4049821b12be03244dc89af137a097c24e88dd02e22ae40cc40c9804e2e140c982dc80f32e0c58c8b85022235046578b0d0386199c4dc825f01fa02f40f04027804e2e14088818316fe026c12783b909ae08745c380c917d201e465888128193009c0c18b7f170a044426b8b8705e6026c12783b9156e15243428537030e057c0648b87170a060c0888b7f0136093c1dc8027156e152426b821d0d0a14dc3828703030e057c1d5823703ae07d41e6837f102629744708b2316621acc57e40c997061cd458c88451426283c5878b0d023a32bc3bc8576804f060c5bf8b8705e62adc3428b850222026c12783b90a9214dc0648b83163221140138b850222060c26b821d16fe1a140648b83108a2c645c382f30136093c1dc8385090606d450d864103de09041fa86bf059a07f4193402786fa009c0f7887b01c216d2013cb850136009a10ec1ab0f8e3262064c18316fe152426b8ab7170a044404d824f07720eac11b81f5079a223c64e85b5043a214441385910b72)))) (q (q (q (ReplayFast.packedGroup 6 0x2cd410b867d100e1e12028cb870022005427f801705f22d7c0508b8119ca00040288123179a21145bf8ab90d72201434284e513920ac459a8cfd00b20184540830703d207ac1bb8a1f0bba26ac12f80b91141018655c8b7f100a1a1406a81671a3a2a6a02ccb7f100a035434284e5017e032c0b34051970e004400a84ff002e0be41588b350d7202845c08ce518562d345a38e2f0002247c657844700a22c4466a80ac80a3005c5c3803f0022005427f8b5f09d6211422984591eee3c0c4e482f90562132435c8e051f0a3c5475c82591be22ae45a68b4700022c3406d8051090e21dc02c8ecd00ea237c13e857311c61e646d1832b0a12056c504840b050209fc3358c5310462f7c6468b5b05322404032806080072e0c7828003015e028c054807d19ca2ae458e86f710ee2aac48d89a50e4901f65bf885119f9000e00b8b87007e004400a84ff16be13ac57f81ab052211e417c82b10d7238147c28f151d7237c46728ab900060cac205807d163a1bdc43b8ecd1556115c2b9866b1eee2f7c07186851b6e0aac5308c8d0532218c0498f1918ce24045ad810b1045038e5c38b35002e004417c801518822174563884701de02dc07140ef900e1e1203ec00100f9032e0628b69153502fe34289c9150207a421681eb06ee2c9c05f88b301e2136a056c9c917022d0c43b8b271006237c07d83db016e19f434187fd0e12085c092817b01fe02f416084fa80a321144e482b1166a1ae45bf8685100a33f40288b7f100a1a144228b0d01b627244db890b030a2c9c03a877901fa07a414586030172206c3874051914a13dc42680f10ef203543018051042d02860118b86813713f40a1408f957232f203fcb3513ea1a0c15b8137091217b2039c0311951012e40e87388047008c5c24039894a130c24c403595522724422842100ea26e4452403396660ec4521402599920f2c28940238032026c01180a1014614fc179802508ba01cc43d83fc804b00cc012811f03322dfa012c0230a7e028c0508019004a1412019c019013620dc11c8bfe804b16e468f402380722dfc01a802317060064013809b049600e45bf811f04720e442dc81a915ee09bc43d8a9f13b62114179803306161e64473814b04521afc0318a0303b6078c2cf84ab094a00945e18af90c6e0e9c1dd836907a900d61798019013608ec0d48c3d18460064125809b03522bdc137826700962e42019c2c500463c0c00c80271be234e4436827f007236dc0848c5316fe0674702882310f62e0c54f88fb1b46339c26682991d723b345bd8c6b049606a408f81a11eee0e442dc809b0472267c4b883290cba196442289db0ae60b2c16680d301961afc501859f178617d40c28cb711421e4c6018a5b1f0a2ff433e890102d601ac633819102fe306408b80931e6e3c645478f15116232f2011c0190136092c01c8b7f023e08e40ce839103522bdc137826700fe00cc00c8027033a0e442dc809b0496047c11c899f046e0b2c43d8c8f035233841d584b105ce1ebc35f8a030232167c011802f11822f0c3108219000a17ec10b80ef0cfa22a445882c30b5d00ce165887b0032009c1258c8f00de06a467083ab15d212c4173809b011e00cc19989db108a2a7c02382310f5e1afc08c802f026a04b42c68213006a239c087407f8032009c0d4809b00722dfc08f839105ce259c5008b1b15d2036c0568a1307d6009c25f85b9032604cc0c7812b10ee210403f410f84860de2056c1a90fe500e601c801901360b9c01387af02c6259c5008b1b00de0eac5748d1f0b7204440cc824b117a082c2cf8abf05d200b409a84ff088d00e600c8d1f015a00e443d82c50a922adc2b3854e80732e0c1798019035200e467d80ad030e211468f85b90222026c6138155042e043c0b2848b1572057a0b2c18705e602b401c80190136347c2dc8b83108a06a467d8c2702aa085c087811115ae350424a848b166a05944b1833713361c5a0b1c2e703321afc5018549046e303a0afca5f1055043e5c18019004e06a467d824b022206840874155970616140aa81250a21043e6578706807302b4179818700322e0c4228027049606a408881a11a3e16e404d8ad70332284c1f583f507ee00e405682f3003206a404d84b309321a141f58a131a3e16e40cc810f15021c0428185911785043e59a849080731a1401c86bf1406152455b821f039900e6613815f041a018c501859f02aa085c0028707066a043c55580db005e050c0f180390de9055631788a502aa10aa0afcb831a3e257c016854b021e085c5ff88a502ab28044d78b88821f1c1c19a8aab050902b6179818700322e0c4228027049606a408881a101362b5c68f8199015a0fac5f740ad950619ec0af8a1307ea0fdc05684b309322cd424840ad8cf62a0c00c8027049606a408881a101362b5c0cc8819147e2aac06d8181050a050c08780ad02aa083450181b30b3e1e1c10e84d682bf2e0c67d8845022219ec54185490a8e2adc0af8b0f0391057e40c8a3f02c605940af41a1823a02b445d41878032026c0c38199902a202c1c74187830e12345c141878032009c0d4824b01360b9c57483ab19c2036c4888549080a061c00c8193156e152404d82e70756244442883cc830f164438086ff042e19ec57a408187d62fba03fc1ed15022ae403f407595522c34332866d03cd) (ReplayFast.packedGroup 6 0x1f6039879a80db2f746608a8f178601cc2c688a91162080c55382090c0d00ee02f8019170e006c04a823b035e30f450182b1092e341c264834709562be41d189d100f9006e5c3801b07ee06b40838c17005e341c4e4807d029a122a00dcb8700be006c01d84ff0562130400c83a7075a132457c89d100fa33ec00d803b100e01b203ec065005e211443b8107003213bc37b8caf00ea2c345a180db161100ee00c8383176a01940178845179e2e1c02f825904360044016822f0de6152c4fa86f90f2e174c1bf82730076238c46f88e10ba61be45c38023162a2c44349880719822a6c50a854d01a203b466380b70d0601f40cb85e8807700ec37c8019108a008c0838a1307be01fc5558121161a04ec4dd825f027215a203fc259006a187409f815717162d9201dc2b10f662cd4403854d0ed60dda00dc807005e1be404580a3170e006402f85d300ca00bc422801b0a9614fc3798acd09fe12cc35c807f0561006e5c380231c5e01ec6f88019003a017c69c886d04fe2f3c3978da30176314c646817d0e76284401789f5121e3ddc61e85d300ca3c0c42284eb1f0a3c5412c810711f6332403e82831b6e339c0a8801b014200b4117849f011a020c03d80d3170e308c04e80231c5e09640168099007625bc1d18c1b0786218c0498f19025e02d42ea80b31c0a075420d40a3814600bc00c854b0a8a1bcc10680031159028e10a8b87043613fc01788451a1a1bda050cb87159a13fc2598b04813b1164596408b970e00642e9802f108a008c12c8107035601b410d802d013208bc379854b13ea1be450a821519921cbc508827700fa020c0e286370165020e36c8aab10ee09cc63b407d81b6198409c8569135a270409e406d970e068c0d585d3005e2f3c011805f020e1ef410684ff01062cd4000887717d615a45a4809d011602144564065805e2f3c5c3802300be006403d810716ea1ebc25880650ba6201c036807d01321f244d38acd09fe00040018b35035621dc5f5856916920274485898b1282131203ec01900f6017c5c3802f0f5e019403683ab100e174c2588231108a25bc1d18a01078601f41068acd09fe000c5f589a710ee000c258806f020e130419c8af906660a544e48799098a036c4998b04813b27d44038519091632bc0238ca9109202f438b8bf480fb0eac379807d0b0501b61d58b87012a280c37783470745019603783970f3e1afc099822513ea1be42e9880705c215141078a9b0add00be5c1807b003201bc5c383ab002a1b6c1b0805f096201b43d780eb0ba6201c01780d3042602744d38339067e01941cb80670d7d019600c809d108e2e1c03d84b10f5e008c4b380950f922b3400181ab10ee2fac2fb808f1556273c302402f80f62e0c5c384b100321ebc1d5825903b61afc050801900f62e0c3d782590962076c35f806f03b231641d5801506be0d8c36d8231020e132419c89670132020c5f5814700ca00bc10883888143269c379807d0a9627d450a409d813200ea047c259020e140462d407d813200b412c806f039d017e1798b86803b2e1c00c807d135a26d44e0809d011e017c050801d0bea2a6200ec107030a300c0bb87930cfa007465e8a131a8502861c38b8700322e0c03784b1134e0d04196405f970e01f44da809d011e020c4e089c3135a26ec0838019079e2a6456488070bea028c31780190bea2e1c08383cf1666211402f8185014219f42248a1315722992051cb8301d61fcc423889b14262e2c55c8b6681432e1c08383cf16661fcc67d8caf091615fc55c885b0cfa217a047c10707260bfc66f8255182e122c343808e813b006416681530de5026e031840d14a1020e3cf800318f501f65c38023003201f44d789bd12262a6407988070bf20b1c2fb80c1153501f62e98b87003227c417a84cb10b62e0c30682f309621af2032caf90135012602481f680c315cc7668eb91e2a2dec04180cd08f20a9a025c04b0e7200c408e4059896612c439681290bb9014634288110b221dfa027c1a9170d005e1ff839d187500565c184b105be0cb2001c019170e004400a84ff19ca2ae400b800300a22e0c4e48059002200545c384ff01422e046728b1d000601445a68b47002e013c0d1857080b321dc422860116be004400a8b8709fe005c17f82b1166a21dc4f688fd19ca2ae442d885f0cfa2cd442783010b2a25e2027cb83108a110c2328b7f11fa272455c8011002a13fc0008cd3166620143428779013a217c0628a9b10a614ac023804f19aa0b8c452813080a3004400a8b8709fe02845c08ce5002e00044d38aff09622cd40d58bdb00c22c74028805916fd01860088015170e13fc0508b8119ca2ae45a68b4713da21dc0308b870226272a030cb7f08ce32f442d867d11b60f3405b837d045a1654384881502d20a44364405999a61de2028cab916fe201446584651a02101c669868518c216544214003970e004400a84ff01422e046728ab9169a2d1c717801716be0be40018b870022005427f801705f20ac435c80a1170230ac5a68b4700a22bfc0d580591392004400a8b8709fe339455c80af014602a403086f710ee25f2030c011002a2e1c27f801705f22d7c5bf885119f901660b98011002a13fc4e48b3519ca2ae400086f710ee2aac0c28803164e016403088a901490186620868302f602e40524059816e)) (q (ReplayFast.packedGroup 6 0x1f2400188751076015402982cd134e12345c1405587fe0ed43f740538672123400a4051812a280a00ac01917060eac0378014809f1a54027404b82da011a024c21b00f6010c3f48df11b46282413f810710f215cc2e7854501120214043801900063cdc0118e2f09d6014455b86ad0096205c7bb857918a6323401d8bcf13a638147c289cb1d9a01044118eb900c22dec54e869500a62d6c4808ca100922b0c44180d7006d0146275807b00861fa408388fb1b4615cc2e785450032000c79b80231c5e37c46db8281179e274c7c284ef1eee0142029c535115e153a00dcf0317063ae47668df102a203e44808ac318ce01a478c801a80a3282413f8c53191a3ae47668b7b008234e469d8ce700c2054454e89010d2a32840708046809f05bc023404d80260b9c25881ad159900de01b80dc808f00dc0674025804a2e0a010c6a1004100460088018808b0fa436f40438722006201dc01905e600ea01fc541012100de17d82b4806b36dc5bf807b1be20aaa013c027003100be1fb80e6805701dc5c3401d9552007200fcb7f0a92007c402854d19661ab4287401f840e2dfa00ec531081d006e48c85a30219004604a80668013003c00882cd006d001e01f8018800700640018b8102222b940274003970e006c0b08003095e0f7c02981ab0935000e0018019000e011402d80f5008e006c5bf859318420022001c003003200fc3d7800f00260bcc1e0802e800f000c1fb805b0356126a001c05b0032000c04a80990f92011407a801b16fe00043bc84ff035600740558d4100a1000e022859d0006016c00c82f30782007416d8b830de22744022859f140608ec07a802300362dfc40585d3008e00bc10d8115005a257c01587170a96007c00e801b16fe0bcc022859f07820abc1f68019075a2e0c02d81ab1016174c4d989e713ee00d458a8499166a16444798685000e331c06f8a48806b007417980450b3e0f041f68019170621141d689d100b606ac01f8259008e17ac1d7807100ea346c0ef80430c3a015402688f2803f13e4312801f0e2e06ac5bf880b0ba62c5424c8b3515361a141ca84dd006a20cc47687c5160e0d0c30c8b8b1865007e02e85a68007016c00c82f30782007416d8b83108a1bc41d689d1008a167c50180f504b2006c5bf880b0ba6011c25980590be60ebc00189650436004408a802d12be152c38b805d1366007c68d80750c1e2e2c30e8a1708fa11ac0c6833080bb17c4312402b822a00aa004c80b0ba612cc25885dd0e5a2e0c49e85ff001221cc3bc81f902761c5c2508aa70c8a28fa02dc05b00362dfc00c8045008e014c2cb877907ea0fdc50982f30802225c5c1405b80362dfc40580230ba613d44da85df00a60fd400c83f70f9201142cf801d05e6280c3b884ff12be152c2fc862480a7006c5bf8745008e011400e8d4100a2008c09186ab0d5a32bc1e082f300a61ab4179880b0ba626d45a38b4d05622cd42c885970d0a191468a40538b2e174c2e482050b3e0a8c38b84db17c220ec42e8351166a164426885510ed206541ca8d1708da29da028c59716fe202c17982b1166a16443428d1d1489000e5c38003008a167c00c8a0300a20064022859f140613fc00e801b16fe33940fd82d480a31674017c01d09fe006c5bf80450b3e2e0c0b082af1a82008c4e4880b0ba6165c2c886851a3a0ac40178b35108a345c0728aab0df5000e02380450b3e007400c8b87007e280c3d7820d00062d62023c04700362dfc405804501ee26ec4de82f700322e1c011803f0bb6046c31e825f00022e0c3d7840102c1011e00d8b7f1016011c0a4838a808f006402280f7170e00fc0d5801d008e006400d8b7f008a167c5c3880b05ee007410d86ad0a860a2c6a083f507ee13fc3e48a02808f083c12f800117060eac3d7886100de00543e4833905b5011600d8d3f16fd00ee04b8bac806b041448389c4805f270443e8104803f26bc4d98120803b006c5bf8d3f058a006c2cb89f510f62dfc31a8c9d0ee9006e00c810704b2017c5c3802f108a019400d887b059a0b2c1cb879f15e2272437c801d0b3e165c02d86bf09fe089c683820f00ea343434f401d8036007c66088070ba600bc37c8b870f3e0e5c1c382cd10f60064422805f04b22a3c2a28a9b0e1200745ee8063013622ac35f401d939201cc2c68aa7016d006e00c801b170e201c2e9805f012a280c2cf801d13ea257200ec877005e272401d8a130032006c5c388070ba6017c04a8a030b3e018c4228bcf04b201b401d8a13170e006403d801b00be0254501859f012e08ec0d78c3d01b2018c112802f108a09641d6801d09662c54588849903b6077c26480db15f200d4397819f15520b3c31f40359392041c01a8aab1716187455c84610b1a286466b4035966a284c039861d0a2a0a7422984390e020afc0228051180a1e0200ec019075a0e0c01789c90076284c03d801d0036025c5c3805f012a08ec0d78c3d00ba03640328845020e00d402380650076284c017807b00322e1c00d80d9006a272404b88070ba6017c04a8a030b3e08ec0d78c3d00c6211412c8107166a11f426481db03be2be406d8b65066a28fc55582bf15061c04611861d0f022294022858d02d226bc0764047808e05d43648461000a2e2c33c8819135e0512023ca1304b2041c03e810715562e2c0478053008d) (ReplayFast.packedGroup 5 0xac7bb84eb002a00641d5804d003a00444d387c9068e0e7a00acb8301023e1400b879f01023e140118e2f058a00ac2758f77059a15cc01d8e05003638145c184eb0ae613fc1128015005a3c5200dc2b104c6005200bc02109fe1afc1588227005e2fc470282010e2e148478a8014801b003400c800305e6005c0588018802f029c1cd4015817637c44118a0904fe314c6468f0305323ae4192840b1472023454e86950036011c67380d71b6e220c2188ac3030600a2006c013001a0bcc083801904b2000c00a814104ae04040bc86f707ea00642b683c318f61f2461e8016802b004c03d810700320474001800d05e615b447d8da30092010c1e78f85078213ac7bb80190ada3ae40118e2f1be2282413f8325081634e405d8c53191a28e42b98f371d9a2dec00a85491b6e339c645814f12023284014834906960ac401084fe802b114c22c8f371be200ec04f8eb91d9a2dec2758f770ae6008c71783c307762ebc5ad8901194200a419e8d3b002a172c016c6d3006500a67668eb900c2032454e804e801f1a54025400d9d72008c717807b1be2004c6d18a0904fe0c942058d390176314c6468a39020e15cc00c80031e6e0034007822f013209dc379802d1d9a22547bb8b7b17063c0c275884519c60bcc5e7845b073a0ffc7c283c3075a00a470288230062114c5d78b5b120201ac6338a9d02fe1a54561888301ae00da018c259020e00b40a08157089100a608382590346106c35c80390966284c57c861d15561e6a010c0510031007600c82e70962002456640138032000c179801d0062006400182f3003a15b4166807b05962bc443d8049008600ec3978021041e20ec1a98aa90e2e26fc42b84eb1c0a1e7c4e98ecd179e3e1475c85731e6e008c7178df10026013406383f7159a2e0c7818a35056212cc35b8b350e0e3c543278a5b1b6e00d4530810b191a01040144031838212345c14029904601845ad80788043006400182f3003a15b416682cb15e22aa43cf8043044a1afc27f87bf159a013415884b31706211458680db0402030a00ec2f30092010c02982b107ee015400e86bf044a292a00ec05505e601ec02982b107be2aa42758f7707ea00641fb87c9142634e45008bcf1f0a000c4e980491e6e008c717804307fe30041da8b831e062cac422801d081e13a401880290a922adc40583cd10a2085c27c85cb004100a66db80591e2a216c1a5830114060a6c27f87bf042e00a42c9854b0c460f3431c863b024e2acc55780e880b315cc7668eb91be221b413f8325081619ac5ef8a9d0d2a04246298c8d0532218c561888301ae00da02ac2f300a60ac41fa801907ee))) (q (q (ReplayFast.packedGroup 4 0x28242778009077e3ddc646804117be2a74013401d9c0a00446f8801b179e00346da82ab001600047818c191e2a00140118e2f14b62984646805717be00747bb8015153a009e0078ac30532218a010c00d07b900760068b7f0d0a008c5c08805156e0bcc002801907be2db4487804505621e7c0d78b350526059c3508c64803700345bf8bcf139500267028db516fe307c5308c87077d00065c2800305ce006400489a7166a00345ba8b7f156e008c5c086350d0a266c3ba800110ae30fc5168522802f2adc01f401383e62cf4066400f9f0a3ddc275800e80232e140088007170d00465c38011002621ec00c82f30ada280416e887900f62dfc2a48875004e2e04405803d0ef22532009cb8700f62dfc55b801300f62dfc2188ab705e63cdc6da8d3915aa05740ac80111e062e0c0138e2f170215cc00c8ecd140215b475c840b0cd6005c09186a11b46339c00d82cd0075006e7028c1f0d9e16946468189053201846278b5b019224045618c670c9a2f3c2778f851eee040a00bc07b09ad00460088b86802b000c79b4011970a001c1738019001200440098a01009a0702009c027170201ec68e863516fe15241e688570a99004603d8ab716fd0036009810711f6368c2b9804900063cdc0118e2f00f6010c69c800d05960b343cf82c505e6) (ReplayFast.packedGroup 3 0xbcc004800d156e000c008800900022e0c7668573004638bc75c8019000e37c45e7800d1b6a002c205866b1e06001470280030042368c5048171191a2dec14c80131e6e3e1416582cd15e213ac4e58f771e2a2a74014800f1586218c47c81cb031610a2008c56d14022bbc35686ab0a9215341e6819b05d9002600c800313a5001e008800713a5001600c80050006274a002c2f3000a008c5c0801900022e0c0068b7f156e002420d803b09660b3404c880b108a152422e8025079a215c00f4009802237c400d8bcf001a36d41558b7f156e00047818c191e2a00140118e2f1702201400e88e9002e03546d18123002a)) (q (ReplayFast.packedGroup 1 0x2e0c4228b7f156e00ec04c82cd083612cc35c83f50c822e0422d8b411402278c40585490a260f344288857003d0006000800d16fd00060118b810032) (ReplayFast.packedGroup 0 0x2e1c5c2801905e60004001891c8003000c00080190046003426882f3083e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x404a00000a00000800000a000000004000000088010000020200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x404a00000a00000800000a000000004000000088010000020200040000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404a00000a00000800000a000000004000000088010000020200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 53, 76, 87, 91, 122, 157, 159, 183, 205, 207, 229, 231, 234, 242] 0x404a00000a00000800000a000000004000000088010000020200040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j11.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
