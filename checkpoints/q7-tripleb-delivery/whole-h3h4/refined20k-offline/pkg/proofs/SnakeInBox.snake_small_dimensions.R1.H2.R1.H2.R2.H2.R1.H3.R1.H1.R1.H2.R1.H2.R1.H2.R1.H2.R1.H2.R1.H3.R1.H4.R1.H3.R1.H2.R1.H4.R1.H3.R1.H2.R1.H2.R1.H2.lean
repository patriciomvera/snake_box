import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x10e1d9)) (.fork (leaf 0x15224444809) (leaf 0x106e06262))) (.fork (.fork (leaf 0xde14427847) (leaf 0xea1cc1a833)) (.fork (leaf 0x1e62dc59893) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1de39c6786f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x122814)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x1ea3cc728e3)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1fa3ec798db)) (.fork (leaf 0x17a2b4558a5) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1021c434851) (leaf 0xea5cd252)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ba3546689d)) (.fork (leaf 0x14224446889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1822e45b8a9) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16a2b4548a5) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xdd5b324a)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc0d7a2f2)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x79072)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x12e8ac)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(inc h 16 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 12 7 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 4 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19a2b44888d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc214426811) (leaf 0xda1ac32863)) (.fork (leaf 0x17e2dc598a7) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1422744c821) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x124818)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x126645274))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xb7d68236)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023fc7b8df)) (.fork (leaf 0x17e2c4578a7) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0xf25dd256)) (leaf 0x1ea3746a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1aa2744a893) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x17e2ec5b8b3)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1622a453889) (leaf 0x14c691520))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xe3dc024e)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1e23a4728c9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13f84e))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xc7d8830e)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x7a0d40e815)) (.fork (leaf 0x1e22c456831) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1021f42e83d) (leaf 0x130830)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 18 7 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 14 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 6 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1be36c6985b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbe15c27847)) (.fork (leaf 0x1722d459835) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ee3d479873)) (.fork (leaf 0x1822844f899) (leaf 0x13de74282))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x123816)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ea394628a5)) (.fork (leaf 0x1722644b889) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x11a804)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x110a1f)) (.fork (leaf 0x1da2f45688d) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0xee5d53a8)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c237c6789f)) (.fork (leaf 0x16625449883) (leaf 0x114621440))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1de39c578a7)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xe05b9370)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1d239c728a9)) (.fork (leaf 0x1422744a88d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xc4581300)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x12620c09803)) (.fork (leaf 0x1e22c4578ad) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x12f82e)) (leaf 0x1ee35c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 17 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 13 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 5 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19e27c4788b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xae15429813) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e638c698b3)) (.fork (leaf 0x1662ac51883) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x12589a)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1762744d88b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xbcd722e2)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x5)) (.fork (leaf 0x17e2bc5582f) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x12d82a)) (leaf 0x1ba35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16e2644b893) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1a233c668cb)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xe6dc6250)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1da3945686d)) (.fork (leaf 0x14227c4b88f) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xcbd9031e)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1422741081d)) (.fork (leaf 0x1762d459833) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x20220430841) (leaf 0x1035ff3fc)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 15 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 7 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 64 [48, 32, 128] (by decide)),(prev h 23 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1922a444809) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1722dc1c837)) (.fork (leaf 0x10f1b3) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227c4e891) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe619431823) (leaf 0xd1d9c244)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x110197) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xb1d5c2b6)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1622b45288d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x12a8a4)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1a228448889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x17e2ec4f89b)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ca2b452825) (leaf 0x1448d8))) (.fork (.fork (leaf 0xde1b435863) (leaf 0xdf5b736c)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xc2d7e23c)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x640a813024043084)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0xfbdf025c)) (leaf 0x1be35c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 9 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(prev h 0 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(prev h 13 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 5 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 21 5 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15e27c4888f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023c440871)) (.fork (leaf 0x16e29c4b837) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f63cc718b3)) (.fork (leaf 0x14e29451883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xd8daa248)) (leaf 0x1de344678cb)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x128649276))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xb9d6c236)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x2023e470881)) (.fork (leaf 0x1de2c45788f) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xea1cc32835) (leaf 0xf45e1258)) (leaf 0x1ea35469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2023846f8dd)) (.fork (leaf 0x1aa2d44c895) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1da394668c5)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1722c454889) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x1288a0)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13766727e))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xc9d8c240)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x19a1742884d) (leaf 0xee15c1b817)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x2022043f87d) (leaf 0x1025fd3f8)) (leaf 0x1f23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 11 5 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 2 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 19 4 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 7 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 64 [63, 62, 128] (by decide)),(prev h 23 4 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f636c6989b)) (.fork (leaf 0x19a2744688b) (leaf 0x133836))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xea1cc2a853)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1c22844f891) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xd55a3246)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1b22644a889) (leaf 0x124e42274))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xb5d64234)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf05d9256)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x13a2644a893) (leaf 0x115623444))) (.fork (.fork (leaf 0xb215422815) (leaf 0x17e2ec578ab)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xe25bd24e)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1422744681d) (leaf 0x13466127c))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xc658523e)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc48831) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1021e43a859) (leaf 0xff5f725e)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 10 5 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 1 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 18 3 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 14 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 6 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 22 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fa3746d89d)) (.fork (leaf 0x12223c46889) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xdc5b124a)) (leaf 0x1be33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ee39c638a7)) (.fork (leaf 0x17627c4d893) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x11d88a)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x5602c)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xf21dc39857) (leaf 0xf85e925a)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ce39471863)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x138840))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x1ea3cc6a8d3)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1762b4558a3) (leaf 0x1478de))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x129822)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e23bc678af)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xcdd94242)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1762dc59893) (leaf 0x1518f2))) (.fork (.fork (leaf 0x14624c41803) (leaf 0x105603262)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 12 5 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(inc h 20 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 8 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1be3746d8cb)) (.fork (leaf 0x15226444809) (leaf 0x1328b4))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1e62ec59893) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xd619431823) (leaf 0xd0d9a244)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xb0d5a2b2)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1da2b45588d) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1e61d439863) (leaf 0xeb5cf252)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1a224446889) (leaf 0x13583a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x146685508))) (.fork (.fork (leaf 0x2d03a03c0690cc19024028) (leaf 0x12681c)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1b627c4d81b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x11e80c)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x610a212422843084)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xee1cc33857) (leaf 0xfb5ef25c)) (leaf 0x1b235c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 9 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(inc h 16 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 52 [51, 50, 60, 36, 20, 116] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 21 4 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x15a2744680d) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe214426811) (leaf 0xde1ac33863)) (.fork (leaf 0x1ee2dc59897) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1c22844e891) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xd7da8248)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13e2744d88b) (leaf 0x13b846))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xb8d6a236)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1de2fc588af) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x12c8a8)) (leaf 0x1aa34c62895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x16a2744c895) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1f63cc5d8b3)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1622a452889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0xe45c124e)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1d239454869)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x120810)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xda1742884d) (leaf 0x13a2540e815)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1021fc3b85f) (leaf 0x101dfc260)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 11 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 14 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 63 [64, 59, 47] (by decide)),(inc h 23 3 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f637c6d85b)) (.fork (leaf 0x15a2444688b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xb215c2a853)) (.fork (leaf 0x16a2cc52835) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1f63d4798b3)) (.fork (leaf 0x14227c4c821) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xd45a1246)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1422644a889) (leaf 0x13a844))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb4d62234)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023f47d8dd)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12b826)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16626c49883) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1622bc568ab)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xe0dba372)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1422744a81d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11f80e)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0x18620c21803)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x106a0b) (leaf 0xfedf625e)) (leaf 0x1ae31c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 10 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 1 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 13 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(conC h 2 (by decide)),(inc h 22 4 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x110619268))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1da3345688d)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e638c59873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x144681286))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xdbdb024a)) (leaf 0x1be33c658c7)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1de39c718a7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xbdd742e6)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x7)) (.fork (leaf 0x1de2bc5582f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0xf75e725a)) (leaf 0x1aa3144a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ce394718c3)) (.fork (leaf 0x16e27c4c897) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1b235c6a8d3)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15e2b45588b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xe7dc8250)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1be2844f88f) (leaf 0x140850))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x121892)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e62d459893) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x14622c41803) (leaf 0x131832)) (leaf 0x1c23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 12 4 (by decide))⟩,(up h 103 [101, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 3 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 20 3 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 15 7 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f63746d89b)) (.fork (leaf 0x13623445883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xba15426845)) (.fork (leaf 0x1722d4598a5) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1c22844f89d) (leaf 0x1418d2))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xd259d338)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1d239452865)) (.fork (leaf 0x13225c4a889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb2d5e2ba)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x10813d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1da2c45688d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0xed5d3254)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c237c6d89f)) (.fork (leaf 0x340580a012223846010) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1da394568a5)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x148689510))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0xdfdb836e)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x17a2744d895) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xc357f2fc)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822c4578ad) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0xfc5f13e0)) (leaf 0x1ae34c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 9 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 0 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 3 (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 17 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(prev h 13 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 5 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(prev h 21 6 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023f44087d)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f63cc69873)) (.fork (leaf 0x15629c51883) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xd9dac248)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d239c638a7)) (.fork (leaf 0x1762744d893) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xbbd702de)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023c460881)) (.fork (leaf 0x15e2ac5382f) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0xf55e3258)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2023846c8d1)) (.fork (leaf 0x1aa2744a815) (leaf 0x1378be))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1de39c678c7)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d22e454889) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xe65c5250)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xcad8e240)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x19a17426845) (leaf 0xba16c0e81b)) (.fork (leaf 0x1762d459893) (leaf 0x150870))) (.fork (.fork (leaf 0x2022043f861) (leaf 0x102dfe3fa)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 11 7 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(inc h 19 6 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 15 4 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 7 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 64 [63, 48, 128] (by decide)),(prev h 23 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f636c6589b)) (.fork (leaf 0x15a2744888d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe214426849) (leaf 0xee1cc2b853)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1822844e899) (leaf 0x142854))) (.fork (.fork (leaf 0xea19431845) (leaf 0xd5da4346)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b22844c889) (leaf 0x125643484))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xb6d66234)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xf21d439855) (leaf 0xf15db256)) (leaf 0x1ea3646a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1aa2644a893) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x17a2ec5a8b3)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe2dbe37a)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1d239c64869)) (.fork (leaf 0x13a2544681d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xc758723e)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0x19222424809)) (.fork (leaf 0x1e22c4568a9) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1021e42c839) (leaf 0xffdf83ee)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 10 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 18 5 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 14 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 6 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 60 [64, 44, 28] (by decide)),(prev h 22 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c23746689d)) (.fork (leaf 0x16224447889) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe615429813) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722dc5a899) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x145683504))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xdcdb224a)) (leaf 0x1de33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17627c4d88b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xbfd782ee)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x18a19422843) (leaf 0x5d03a)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xf21dc33837) (leaf 0xf95eb25a)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11de34270))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1f63cc6d8d3)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1762bc558a3) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x108a0f) (leaf 0xe95cb252)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fe3bc738af)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xce19431843) (leaf 0xced96242)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1622bc1882f)) (.fork (leaf 0x1762dc59833) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x18628c41803) (leaf 0x105e04406)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 12 6 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 4 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 50, 98] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 20 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 16 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 8 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(prev h 24 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1be3746d8d3)) (.fork (leaf 0x19224444809) (leaf 0x107607262))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1e62ec598a3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1de39c5786f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xd619431843) (leaf 0x122894)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ca38c628a5)) (.fork (leaf 0x16e27c4b817) (leaf 0x11f637270))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x1ee3cc738e3)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x15a2ac5288d) (leaf 0x148860))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xeadce252)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16224446889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822e45b899) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x146685286))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xdd5b3364)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x17627c4d81b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xc157b2f4)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x2102202402803004)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0xfadee25c)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 16 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 12 7 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 4 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 21 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f636c4d85b)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xea1cc32863)) (.fork (leaf 0x16e2cc53897) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1822844e891) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x124898)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1de3a4738c7)) (.fork (leaf 0x13e2744d893) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xb8569236)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1622bc5382f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x12c828)) (leaf 0x1ba35469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ee3cc5b8b3)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1722a453889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xe3dc037e)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d239464869)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13666527e))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xc8589310)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xda14426845) (leaf 0xba1540e815)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1308b0)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 14 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 6 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1be36c6585b)) (.fork (leaf 0x13a2444688b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1a233c2884f)) (.fork (leaf 0x17a2d459835) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1c22844f899) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x123896)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b22644b889) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xb4561234)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023f47d8f5)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xeedd63aa)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x16625c49883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1ee39c5b8a7)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xe0dba24c)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1d239c72869)) (.fork (leaf 0x17a2844e895) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xc4d82302)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x14620c11803)) (.fork (leaf 0x1622bc56831) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0xfe5f525e)) (leaf 0x1ae34c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 17 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 13 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 5 7 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(inc h 22 3 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x19e2bc4788b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e638c69873)) (.fork (leaf 0x1c62cc51883) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xdb5af24a)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1de39c718c7)) (.fork (leaf 0x1b62744d88b) (leaf 0x13c848))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xbd5732e4)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0x85)) (.fork (leaf 0x1de2bc5588f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x12d8aa)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ae2644b893) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1be36c678cb)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1762bc568ab) (leaf 0x15069928c))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xe75c738c)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x17e2844f897) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x121812)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x19a1742680d) (leaf 0xea1941a825)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x12622c41803) (leaf 0x103e003fe)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 12 3 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 15 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(prev h 23 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba36c6585b)) (.fork (leaf 0x11e23445883) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x20230440841)) (.fork (leaf 0x1161b3) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1822844f89d) (leaf 0x141852))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xd1d9c336)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x115197) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xb255d2b8)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0xecdd2254)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1a22c448889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1f636c5d89b)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x148689288))) (.fork (.fork (leaf 0xde1b43582b) (leaf 0xdfdb824c)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1422744d895) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xc357f23c)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc568a9) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0xfbdf03de)) (leaf 0x1ae34c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(bitC h 24 1 4 (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 9 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 17 3 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(inc h 13 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 5 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(prev h 21 5 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1c23746d89d)) (.fork (leaf 0x19e27c4888f) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x2023e440879)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f63cc71873)) (.fork (leaf 0x16629451883) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xd95ab248)) (leaf 0x1a233c6584f)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee3a473867)) (.fork (leaf 0x13e2744d81b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xba56d236)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0x2023e460881)) (.fork (leaf 0x17e2bc558a7) (leaf 0x14b866))) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0xf4de2258)) (leaf 0x1aa34c4a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x2023846f8d9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13783e))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1ea3946a8c5)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1d22c454889) (leaf 0x14685c))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xe5dc4250)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xca58d240)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0xda17426845) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762d4598a3) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x2022043f879) (leaf 0x102dfe260)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 11 6 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 2 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(inc h 19 5 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 15 3 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 7 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 64 [63, 60, 128] (by decide)),(inc h 23 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f636c6985b)) (.fork (leaf 0x19a2b44688b) (leaf 0x1338b6))) (.fork (.fork (leaf 0xc214426849) (leaf 0xbe16c2b853)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1ea3cc59873)) (.fork (leaf 0x14227c48821) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xd219431825) (leaf 0xd5da4246)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1722844c889) (leaf 0x125643274))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xb6565234)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14a864))) (.fork (.fork (leaf 0xf21d439865) (leaf 0xf0dda256)) (leaf 0x1b2354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1be36c6789f)) (.fork (leaf 0x16a2644a893) (leaf 0x13683c))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1722dc5a8b3)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1458da))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xe2dbe24e)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x17a2844e81d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xc6d8623e)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0x15222414809)) (.fork (leaf 0x1822c4568a9) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1021e43a839) (leaf 0xff5f73ec)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 10 6 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 1 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 18 4 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 14 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 6 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 28] (by decide)),(prev h 22 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1c23746a89d)) (.fork (leaf 0x14224447889) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1de33c5788f)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16a2b4528a3) (leaf 0x145683286))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdc5b1360)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee39c53867)) (.fork (leaf 0x1b627c4d893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xbf57723a)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x5b036)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14c868))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0xf8dea25a)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e6394718c3)) (.fork (leaf 0x16e27c4b893) (leaf 0x1388c0))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x1ee3cc6b8d3)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1762b45588b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x1298a2)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xce595242)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x18624c41803) (leaf 0x105e04262)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 12 5 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 4 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 20 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 8 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 24 4 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be3746d85b)) (.fork (leaf 0x19226444809) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1722d41c835)) (.fork (leaf 0x3642e85b0b416628849032) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1de33c5786f)) (.fork (leaf 0x14227c4e899) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe619431843) (leaf 0xd159b244)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da3a472865)) (.fork (leaf 0x10d197) (leaf 0x139842))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xb155b2b4)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fe3ec798db)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x12a824)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fa3746689d)) (.fork (leaf 0x16228448889) (leaf 0x1358ba))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x14227c4e89b)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x144858))) (.fork (.fork (leaf 0x107169) (leaf 0xdedb624c)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x11e88c)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x2402803004003004)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xee1cc33837) (leaf 0xfb5ef3dc)) (leaf 0x1ee3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 89 [90, 91, 93, 81, 73, 25] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 9 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(bitC h 51 0 3 (by decide)),(inc h 13 3 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(prev h 21 4 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x13e2444788b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xee1cc33863)) (.fork (leaf 0x16e2cc4b837) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f63cc718d3)) (.fork (leaf 0x14227448821) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xd85a9248)) (leaf 0x1be344678cb)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x17627c4e89b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xb956b236)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x2023fc60881)) (.fork (leaf 0x17e2c45782f) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0xf3de0258)) (leaf 0x1ea35469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x116a2b)) (.fork (leaf 0x1aa2744c895) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ba354668c5)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1d22a452889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x128820)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x120890)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xba1442680d) (leaf 0xea1541a815)) (.fork (leaf 0x16e2d459893) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1025fd260)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 11 4 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 2 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 19 3 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 23 4 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b634c6585b)) (.fork (leaf 0x15a2744688b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xba16c2a853)) (.fork (leaf 0x16a2cc4a835) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1f63d479873)) (.fork (leaf 0x1822844f891) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xd4da2246)) (leaf 0x1a23346584d)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1722644a889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xb5563234)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023f4768dd)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12b8a6)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11562326a))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x17a2ec568ab)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12781e)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1ba2844e88d) (leaf 0x133e604be))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x11f88e)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0x12222408809)) (.fork (leaf 0x1622bc54831) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1021e43b859) (leaf 0xfedf63ea)) (leaf 0x1ee35c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 10 4 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 1 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(prev h 22 4 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19e27c4780f) (leaf 0x110619430))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e634c59873)) (.fork (leaf 0x15a2a4528a3) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xdbdb035e)) (leaf 0x19e32c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1b62744d81b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x11d80a)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x87)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xea1942a835) (leaf 0xf7de825a)) (leaf 0x1ea3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1ba36c6a8d3)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ee39c6b877)) (.fork (leaf 0x15e2b45582b) (leaf 0x14785e))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xe7dc838e)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1e23bc738af)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xcd593242)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xee19c1b827)) (.fork (leaf 0x1762dc598a3) (leaf 0x151872))) (.fork (.fork (leaf 0x18622c41803) (leaf 0x1318b2)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(prev h 12 4 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 20 4 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 15 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 8 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f63746d85b)) (.fork (leaf 0x19623c45883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xda19426845)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x14227c4e821) (leaf 0x13d673282))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xd2d9e33a)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1422644b889) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xb355f2bc)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x10ea1b)) (.fork (leaf 0x17a2b45288d) (leaf 0x149862))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0xeddd4254)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c237c6b89f)) (.fork (leaf 0x12e25449883) (leaf 0x11462126a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ea3945a8a5)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0xe05b924c)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1d239c728c9)) (.fork (leaf 0x17a2744d81d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xc3d802fe)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x11620c05803)) (.fork (leaf 0x1622bc56891) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0xfcdf225c)) (leaf 0x1ee35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 9 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 0 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 17 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 13 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 5 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 21 7 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x15e27c4788b) (leaf 0x134838))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x2023fc4087f)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f63cc59873)) (.fork (leaf 0x16629c51883) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x12581a)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d239c53867)) (.fork (leaf 0x1b62744d893) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xbc5712e0)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0x20238460881)) (.fork (leaf 0x1de2fc578ab) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xf21d432835) (leaf 0xf5de4258)) (leaf 0x1b235462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x202384688a1)) (.fork (leaf 0x13e2644b893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1ee39c6b8c7)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xe65c5388)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c4d897) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xcb58f240)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x19a1b426845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1508f0))) (.fork (.fork (leaf 0x2022043f841) (leaf 0x1035ff260)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 19 7 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(prev h 15 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 7 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 64 [63, 32, 128] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f636c6585b)) (.fork (leaf 0x19a2744888d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x20238440861)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1f63dc79873)) (.fork (leaf 0x1c22844e899) (leaf 0x1428d4))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xd65a5348)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b22e44c889) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x11b806)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023fc7d8df)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xf21d439835) (leaf 0xf1ddc256)) (leaf 0x1ba354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1be35c6789f)) (.fork (leaf 0x16a2744a893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ea3cc5a8b3)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15229c52889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xe35bf24e)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1d239c54869)) (.fork (leaf 0x17a2744a81d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xc758730c)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0xba1340e80d)) (.fork (leaf 0x1822c456831) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1005f93f0)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 10 7 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(inc h 18 6 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 14 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 6 5 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 22 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1a224447889) (leaf 0x11161b434))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1ba3544e895)) (.fork (leaf 0x1722dc5a839) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xdcdb2362)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xc05792f0)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x6a054)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x12e82c)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11e635270))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x1d239c728e3)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762bc5588b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1021c437851) (leaf 0xe9dcc252)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1de39c678af)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xce19431823) (leaf 0xcf597242)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x13224444809) (leaf 0x106605262)) (leaf 0x3b03e0700d91ac3204c058))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 12 6 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 4 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 16 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 8 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 24 5 (by decide))⟩,(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x126614e82990635125e004898711f625ac4d244958e9a29b43a8449390fe220417f44918eba1d5c18e448f86160f1c1c7448d909221544e643cb879625ec4dd44838fba120a245c2d1056e1226126824f05f9121613c87bf09071f8418e446d8b8e29442e0431986020c644b1844e88ab26ec1e4805d0261114e503861888a30f241c7444f8db2233c44b444b8ef61dfc17f44498492091c17e4447937604e44fb813484f326fc3dd82790f7d111611c823505f908ee11e823b05f9084610882170635110e71a8e4487630ec464944418762324221fc3b1191d10f61d88c8c88770ec4645433f867e2eba21cc33f1759106619f8baa88270cfc5d4440f867e2e9a1a4c349174110361a48b9e88170d245ce440986922e6a203c34917310d3e1a78b84880b0d3c5c14403869e2e02200c34f16fd0ffe1a78b7c87fb002c5ba43fb87662caa1fcc3b316510fde1d98b2687eb0ecc59243f382162c221c0c38115f10fc61c08af6875f0ebc57543b7875e2ba21a5cadb076e0d2c56643ef876e2b221f6c9b7090902864d880a0806326c401843eb92aa11ac30c43e992da1bbc45e43e585920ada1f0c5c7147617121efc24305f90f762a885c487b7145c28c89cc87b31b5c467889887af1b5c4678706879b0c84231878508ad0efe65286f1194d0ec66438001191100960fa802503f90dfe4dc859b146216621accb01160601662368059137d017e241805f13750d3e5bc832516f50d265ca855d172d0d0e5d88bb3068315dc4dc433f97460ca45d2411996d22d9c4f88b448017002c5ab8b6480170efc08c83b3165a0d5c58f83b1161e0e0457f834306820d241a78359067e002c7218e41151d002e0058a9c867f0cfc555435986b22ad21a7c34f15850d261a48ad286830d04571434386fe2bc208cc3b306ae042c1c083af16822d0c5988b2b16362c745898b0b15f22bac1e6834b06862b2c5668ac71576046455c43cd95b613dc56b43bf87660d5c0858b5316aa2d141de8b3d16562c745848b0113ca2c0a1decb45165e27bc59843b7876e2adc18f8ab8876f0d0c55d43b396420c9c591435782160ec4586410b87660edc1ab834b06862b7456f8ad715962b345638abb02162ae21dbc3af15d90ece1c08afa87630ec41d7837f15dd0ec61c08afc875f2b940018ae687032bcc1908af486ff0d041ab8ae086830d241a08ad086930d3c1a48ac0869f0d641a78ab286b30d641bf8e411c7e2a321bfc00b15350d6619f8aa886af0d041a58ace86830d241a08abe86930d3c1a48ab0869f0d3c1ab8e3f1c7a2a2a1abc00b15310d3e19f8aa686970d041a18abc86830d241a08aae86930d241a58e3d1c762a221a5c00b152d0d2619f8aa486870d045568343069238e471b8a848693002c5494343867e2a821a0c341068638ec71c8a868687002c54a434195460cfe4da8a9e801726c45484009801228bc005433b801228b40054331801228ac005432f801228a4005432d8012287c00540078012282c0054005800a27740034329800a276c0034327800a27640034003800a275c00340018002275400143258002274c001432180022744001431f8002273c001431d936e26cc4e4431b936a26c44e342ff936626dc4e242fd936226d44e142f58016269c00442f39346002a178c99f00150bbe4ce800a85cb266c00542d5932e002a156c99500150aa64c9800a854f21bc00542a390da002a150c705000d0a36381800684fb1c04003427b8dfe001a13cc6fd000d09be37d800684db1be4003426b8dee001a12ec6f5000d0966379800684af1b1400142558d86000a129c6c1000508ce35f8002844b1af400142218d76000a10ec6b90005086e35a800a841b15b4003420b8ad6001a103c569000d08062b3800683ff159400341f38ac6001a0f0c561000d077e2af800683bb14cc00141db8a62000a0ecc52f0005073e2968002838714a400141c1893e001a0d7c49d000d06b624d80068357126400341a9892a001a0d3c493000d069624880068343123c003419f891a001a0c4c45300050606228800282bf113c001415b8896001a0acc449000d0556223800682a71114003414f8886001a0a6c441000d052e21f8006829310f4003413b8876001a097c439000d04b6207800282331034001410b8816000a078c00708120012071c007080e0012070c007080a001206fc0070806001206ec0070802001206cc00707fe001206bc00307fa0002066c00307f6000205bc00307f2000205ac00307ee0002059c00307ea0002058c00307e60002057c00907e2002a04fc00907de002a04ec00907da002a04dc00907d6002a04bc00907d2002a04ac3e50011024e1ed800881230f64004408f87ae0022046c37f0011022e179800881130bc4004408785de0022042c1db0009020e0ec8004810306a4000406d834e0002035c1a5000101a60d0800880cf067c0044065816a0012031c0b300090186057800480a301b4002404780d60012022c0690009010e03380048083018c002403f80c2001201ec047000100de0228000805b010c0004025807e0012011c025000100860028023000d007e0028021000d0076002801f000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xc723f9c7f30ff22732479c8f315b10ebe1d78b5e91b7236c704490791b6381a1acc3591609235646a8b14847301ec0798238920b049c4f9812a91a733d410c8cf684730c8411c88d28c7f30bc31f8c308fc7351c3f18d48920731b40cc8c6a8feb30f461f8c2f1862308c5048c1a8ebf33d43af8cf68fbf1fd44e6462d8c5a26ea3edc2b513da0afa357c6a30cdd1aa6260866e8c631a0433845b783fa277c0fc454989120e62277c37306a1132e3ef87db139910161e888d687fb26ec09e813685870b0c1fcc2e3057d066635489bd03321abc4dd41078212041c17e43f3890213e21dec55b0b790ece18f841086af15244dc434f9376154c31d8630869316dc4dd433f8f0a1e0417f410b85360a5c4e5400b880a240c19f834907022e4c1a783f907e6002c085835707662dd45bb83bd07fa2cc45b484cb16050ff65848b1d07fa2cc45b484ef16250ff65958b1916522cfc5a78b5716c10fce1f98b3907fa04645a543f987fa04641fc8b4f16c6002c5bb490386862ef2202cbbf179d0fde1a18bba870310141fb83af16c60e041fc8b5087ef2dcc1d78b5716bd0ebe1c08b4d16960ef41a58b3487030d2c1f98b3a86970fdc481890507020ebc479834a920b0d64583490391aa2c5a479cad5086e2b5a474cc79000e31ea470ccb3000a32d246fcd7710ca35e246ec9b91bb223c46ed48db9c0a0eb470148d99c4a0cec71343fb9c5a002471743f987e62cfc1fd88d506ae2c6a1f9c3f911b20d641f948d991aa2c6246bc1311375055e617815718612356588805f16251cce6778d031a0a33d467b8ce914263382396c7330e5a231a27bc9bb0ab61a7427b48d3809e012245dc9bf045a06dc13348ab882e138a44fc31d064e0c6a448c1d10361223e20e859c911b15442e1486f800222323b0c76110dd22360dc81b09117119430c4887875a225436883ab137d1d5616982c90eaa139a437c767063921b6146826f112d21ae2528417082121a63c5846108ad219e27984e68c53157402f862902612156404884f8946129417f484d937611d427d81ad0c65212e2e0884702b60c72424c89914d6226a3dcc7b9137d211e2de81e10b8120fe114821f063520f635585550b7920ce4dd83d1103220a64dd852500b60c6a40cc9bb014e1f123fdcd471a921b7c3fd89be87bf08fc1ef4139827226ea408c37106b5021614580850521165e2cb89b8901b26144e6480989fa0684403c50906391fc61af836313951fb605581308fd703ac02447e980e201d417e47e5862e0c5417e47d3929e1eea3e4c9bf0f7e29ac3e041a189fa068427c47bb8f7626fa3e2c13f026d1496098813500c6148e0a0831a8a3f148c29289cc8a3b234446688cb119e0c7428e851f13991f0e6dd88d31b791ec63fb87fd06391e464df831d08ba120c3e0478d824a27840944787909621644e645bb879216ea276c79909d91dde4de85790c0619c22d6c9bb0b5a156c4b7849311791dd634688c68ee7382c1e98e0c8ec726f434387628ee326f434f85fb0ce91db634386708ec726f42b984a70d46168a324c64913991d5623389be8e832f9c5fd4739985e051461847378ae2126a39ac50b0a1a1a32397c85b10491c062ac87008e3f28e4281471d937a15cc33c471b86160dc41a847198f8626fa290c3010a411c5e37788ff0a551c3e185837306a116b64dd86ab08f618042d647058dda0bfa381c4590a3105b60b689bc8e0325bc24981cf918229b446241c3839e070a37fc5790dfb14f429a46fb86a228841aa41a9833e06a427f46f99bda0cbc6f741758d0e1a4c0ba89bd0def280c0b646f58a7a0bfa379c1a70a59158e4de81950ac51ba618083968dbf351c14f8d488d8b36ec6de88dd11be0c722afc6870abd1b0e11783928d83346469746bf9b060cb46c246b39c1e1aca35ec85b0d77090415a46b986160e3a35aca19072918de31b89ba8ca31bac11288c28c731b9418e44cd899a134c32886388b7316e470c46b38b72385a352c8cd1196273234bc4a909c912de2b88557096d1a364b58965139919b635586a30d66158c4dd4669872e28041c7465d8ca213fa0b7c9bd02de27fc0b546558d0e129c2724651946e140231cc4cd09a613fa315c98912d61a9c4d246279372165c0ff85948c2f22fc54188c28c2b219421a85768b5b16b44dd46138946115a305c543063918261d5860781da0e4a2f2c5eb0a6917861d583928b4f25d42d345cd8b9a17444e6433d9b760cf46de45df920e0d422eac75314761d422ddc0ed073116e670983311c2916de35585ac8b6b10d42b645b18c0a180c17f45ad92de169e2ad862c8ac31e542b045a38ce6299433c457789f2291c27d456d8d46129c27c456b83820c722b4c6010bfe0bfa2b3c687094e138a2b2ca1b056d158e4de810102d5070e0e185948ac31e4c17f455f937a1a4c07a816c8a8316f452a85be8a671d643ad89cc8a63138c52384e082eb26f434981748a5f26e42ca8a550b25148607685208a5b0a8418e452b8e9629c43a444d78d0e135a294c6db129e2252293c16f1379121624289be8a430ea41ca416b82d626f228cc7990c0212bc22b45178d4619ca27bc9bb0bf625bc31644ed8f2e0bfa26bc837096a138a1bac37306ea16f225bc3250be614ec29a449f8ab20bfa24ec9bd02fa03d40b8449b8aae16f20bac0e702e9) (ReplayFast.packedGroup 6 0x30401349d58972245243dc87b10fa0bfa4e9c5330c821242119c23304aa22f20decd531aaa1b7c69d8d1d1a4d06ee0dd81bd132726fc41687ba932326f42b986810ced263e1b082f9102122366df888c930f36746d8497f9b3a36b221ecd931ade10f24becd4b1ab925ee6918d3c92a7348c69b494d99f634424a4c3bf19c9240e6688ce491d3334467548e191d22382479cc351895237661a8c5091b7103c60f48d99812307a46acc091849101e2038bfa913f2f145ed434386862f52400cbc517a91e5621d89931a9910ee21d89911a7110ee21d89871a4910ee204897f1a2510261f8897d19f90fc61df890319cd0efe1df83f1081210ec64e43bf877e334a1f8c70307e225ec63147038e02254c62647018c62253461b4631881e2524610440f881e23cc605440f880e23745fe440787fe103c5f443ff8686101c5eb434387fe0d0c5e340c3817e26f40618631137101261908071009a03fc02445e584521d943b7821f113d14fe2be8877064a155c29f85e48c271e5422f83210bea11f430946ff816e02cc3804439864211c438143d5864a21f430186fe86fb263c400434786fa0d1a051c3d501450d2e1a58438876f0d2c5ad83b711b22dba1ffc34b07fe23545ae46f98df2236a4cbc99711b5266e4cb899a93a336e46e349cf9b6e371a4e4cd991b51271e6cc8da6938b359c22049c39a8a35624e0cd431ab126de6a28d56936b350c6ab49b39a3234c24d8cd1b1a5d26be6788d06935b33cc68349ab99e634224d4c41919b90ec662b83b0934f31641d849a5985a31024d1cc2b188126866168c42933f300c60a400b80162fca21ccb5b07fd0d2e21c834b166d10e65998b4887f738741fd440d9c360fea1fbce1d1c410fbe70d8e2087030e045ee400b8702002c5ef43af87de2f221c0c99f07ee10e420683af07022e424cfc3ef179926761f78bca87f7387c1fd45b99c2216e246dce0111b5266e6ff88da920f37f448349999bf6241a37ccdd70df1265e6ea86f89123374c44849959ba22242446cdcf1119237e6e6888c888335d4220443f9ae610fa35fcd710d7e237c6be46bf8d7e36224c9cd35132334844c3cd0f12ff33e44becce312070efc667441999461062209cca10825102e64f840a91c3326c20443bf8876240c4708c99077e32a2470c8e1196d240e6608cc2876331a41d8440198ce10021facc6507e923a663083f0887725ec21d88e918be240c63748e991d231f24bdcc4912a730cc4a6cc1d1293301c479cbf911bb2f94207cbd3080f0d0c5e143ff96da0eda1a1c8d90686103c2038b8b16d60ffa1a1c343176923665ac88d596662d1a1accac706b1110e562835887f7110c1fd88d91c550fee1fd8e328887110c46a88d91c5123561fd8e308df31be46f588dd1bc11be637c8df4912322446f488dd1bbd224637c8df2911b22346f388dd1bb9223637c8df08883110446f8d8088831afc6c6443f887e237c6bf443f8d7e362a21ec43d11be35ea21ec6bf1b0d106620c843d077e32c221ec8e1197d10666608cca8827104c20c83bf195d10664708cbc88273304664440b8816104c1df8cac8827238465d440b9982331a204c40908160efc655440b91c232e2204ccc119890ec61d88409120631da204c8e9190910062208401120631d2200c8e919050fd621f83f5120631ca1fac8e919010fc621e83f1120631c21f8c8e918fd0fbe1f78419075e2e3c20543ef86862ee21dbc3b7082610242008b8c876f0d0c5db435987ea23541ac83f1076e0fbc47947df9bc624046f2421b8d3613f410d85be8a4b14944dd4099864a02ec05480988d8f351c6a487fb0fbd117600087130dd61b1a22bc32108ba115a30fc5cb1119187630f861d1179223e190804b009122064de86a30d5121ae000889090d326e42e7888e8ff30c8443446e9874e1ba23f5c31f10d51ef60db89bf0dba253c3de46fd864a1bf23e2c32100ba012235ec3210fd5147e4dd80a50f89147646588cd0a3e1472329c321009a08c4024462b90ca1af228cc3210c250cce190851880130024315413193760ccc19b81308497092c22843d7800a0f5a250c4c70bda0f321f1c4e5147e13aa0b8c9bd02da27e40b8433b859e0cec1b183e2864f11a419386530ff212820e1c1c3137112de44084b68b47168c4de406f864e01ba31ac635137518ce31989ba8c5f18bc4dd46b7800e1ada2cec59d1371097e12f89be928700043634941866225fa383c0050e0d24fe19d83e28ceb19d44de46718ce226f249ec32709411f063e089be90b31ef44df449790b2125a0d8c00103610fb602f83ec8f7f1efc4df444d80061132438c32d10e124ee192809884c309844df426384c626fa133c267137d0bde19682f684cb09944df456f865215ba1c1c3210091009e18f8026865f0cbc1c14535864a14d2099c133137504d609a89ba8347001c0d14137826e26ea2ccc5991371164e2c989b88b37166c4dc45958b2a26e249cc33b133124a600489a48cef19dc4de492182e226f20b9c1731379245619084568cf319e44de46738ce626f2489c66f13790f9e00483e6880723bc1d68894875f100c1d78b7116ce143c5b443af96ae0eba487c9bd0ce2296433a45d397c2174c5f1475190b61c2c3a8490d860a0bf2485c00907cd104618f870d086610421eec5cb07b9242623688470b9e))) (q (ReplayFast.packedGroup 6 0xebe22183ae8703110c1c043f188862bac1ac83f092930d642218aeb1291236e221835911b518c622183590c6110ee1ac8aeb088610ea204c35908862bac2048d1086870d6422183428e07110c1ac870296cb0d6422187011895101e2218359080d0ffe221835907fd046622183590231103e2218359081e30924cfc00b133d266e3ef899a8df31f7c37c48918fbe22424cac7df1329272659a89c8938f2cd44e3443f966610fa220cb331ad211025b1cb351b2912c659a8d9683ab12b425882fe815702ac49d40bd85fa0f7c0ea828a817302e405e82fc8d5f1abc4de4b61818a031c17e4b5f8e7230f25acc0df08522022434c9b910d210742e78b5885ef0c7450786e5118508ce2fb85f90d3a156c11982ff150e04b41de421384260bdc4e54b5d92020d4257ac6eb15e9299e42c8a670f7d2d6e3c4878b05fd16764dc859d16b329342cb45e599ea179467b4b5586f603041a84b1f90622c7a5a9c43511fe1d225a8c1990d5604d25a7c9bd02fa05c2303c3c90c0d2cc65b4850f16cd2cbe59784ab16610ede4df8d1f0dbe0eda5a6ca0f10e6073a337c9bd0bf626f43b8869f14ae19ba5a5c873141e226a5a4c87b166e0bfa5a3c9bd017e06540b94b438db20c725a0c9b9082e1a3c2ca48e39b76238c6de4a2586b2110c1ff85d30e8108561a98a2506a9084e10982151395109e38a88531049105621384150765296e4de86730cee12f42d8462f8c5e296c3164b3f8d3e17e41a54b3d839e1bbc35288fb11792cee03c817d02e12ce616885658aca0ae259bc94f165b1b4444a400b88862efc596800a966b363c43c8d9088872e1c1ab8b8886b326e41ac842508852cce6b682dd1ad52cb61d783808dab1b544df4b2b897611ec48a44bf897e10bc5354b298ba62f02472c07915c9238e47288e30639213617082c0893f26ec23a884d0c5a10c424f4b0f961e2312593c2cd05812c9625d84bf05fd2c8e27f813b09f1107e284841f158e28f651e84e49643142c28689cc8dbb26fc36e8b1f88d61eea51fca3f0e312c7613e826f10b12c6e18e842b101100d6283847509fd00a60148035004d211623d851883a7074c0d842dd85ba21144df4b1988562c5258bc15902a6138258ac4810aed2c4e37582fe9623172c2a885be961f09b445e439b87720e6c1cc45138a2614444e64b0d85ce1f6a571cd151a5a34fc5714b0b937625bc54d4b09878e0e62574c9bd032a2ba2583c5cb06390cf66e18dc5067a36ac6d74b05985e191c61843b79a4e34ec6a7434b88f618b208cc34b02320eda581ccd519d12c0634783ea8557351c1558d488b8b1544462820b0b892bfe6cf8dae95fb0fbc2064af3877a156c5794afb980a303257cc3a90731192e617864b18611ec66a387b11a9118ce31981f30c592bde38c81ab0f752bd6366894281fb03f407f82fc8a6f14dc29a4af382921712571c9c3037a27146b189c7087e2b8a54dc9bb0c762a6a578c53505fd2bbe18e84830dc61f62576cd3f1aa52bae64a81c7192d2ba605f816a95cf0dc41ad4ae5859a0ada0a7c595029e166a571c9cf1b2e2b74570cda315bf36cc6e14add933626542dc899907de1acc2064adb8a8e164a56cc63d06392b5e0cd89ca95ab15c42ba82fe95a730346114ad186e62ae238bc4350e2d2b3e42f8481086a13e2566c45f12292b2e44a820111392b264dd854f0c7618d2563c41f0a1213a236ac483063a1b543e04ac58a0e11dc27f4ac381ea2b061d58390957f26fc36d89630f752af64208423157711ac34784e2957302fc1a84ab7817e0dec1a8417b937a05ec0c78920956b26ec2ad848112ea18b254bc687152d2ace2ae88bc88cb141c23284e68daf283c36b4ab19372151c478889a955f285c4dd475585a2141c3aa4aad8d021c72555c38f079226ea554c07300ee0bf2553c68114e219ea552c90106a9071e36e81c7137d2a8e41588390d492a86480837b0e911b4e369845c953f226c507814d02aa164a54ec13313ea04d254dc5530c692a663408a978ae619ea54ac90106a92a4e06280c707bd2a4636c889293a70f243344645892219144e94a8f87921822433c46110ce1462546c94f075a03b41c94a8b9226295c33a4a89937604fc0528a00950f15fc2be82fe950b1474507841d07c523e602f84f88ba323e42e885c095071a6435386a494fb068427e8159141d29ee0ca81768b2316442c7884890971d243a6825d109529c62bd857905fd16262c4858d11291ade0d781c10d6d29ae20d83b28d7b090c03986bc828326ec0a0805b0265298e01288f11371297e2bc86fc947726fc36d8992946b119c28384e6945f130441884670a0e1a1c2734a2d863a124437287528daf227444d86d71457151418e4a29913609ec44a4a2190ea21dc17f46cf8d9e250a50fc0bf13721a041a0867894330d844fd4a1788ea18f450ac63714a618ca4ffc87513fd283e46788d10639282e05f89b906821db2503c13d0fe1280e4f38264940326ec09b89e90271275e03b89d693ff1b4422e49fb86a627ec1ad490d860624324fcc193033a272a4fbc6990cfa168a4f9c1b7036127c60ea81b093df0eac30483930bfa26ea4f6c3ab01f60e4a4f2c9bf0756013c12f49e18d3e26ea4efc3c9071e2776082810305f9276e054893a86230c4c18882fc93b30e9c1cc46bd80ba012c35e49d78056) (q (ReplayFast.packedGroup 6 0x2b3a556c3a5127d29fe38a84330e9122f645e8a7f117d26462f189bd0d3a26445258aac991b1f0c6e046d5929e2e0a344c0df01c61b5233ec67d0d122732645c42d0b9e1702242c485137d32264c685ef1531321e23e84f898bb26342d88b82899306640b944858992121262bc42f189115564df87dd18ad02de05980b70ae214f42aa8af098b726345c74c09828604f44e545f38be617d417f42d985be0b625f7ca01027e20a2518cc09146228d24e4cc5d0d26316a1c0c9c9070227f45ec438187022fba4fecbe117c627f45e84c859a1a09146854af190f62bc2572c23715c9320e2a386db1903224c63fca7f11292a464b1863d0c76283c548831c98fb23444df8a0f08ce121228dc5150a360c7263dc90106a101a60918069024903a6074830f015531e62408b22839b07340d84c7784762b02573c30b15cd29a644b8a69113512e625c84bd05fd31d6230891480df219442982be8087207c15b403f8636148c02a8043008a00fc0374c73817e05da638c2c9038a0092637c22b05ce312a37bc199086a1702293c9bd0dee149a636c2d30f7d31ae4b9892898d310d46244a7b81ce29ea633c69f094e13fa632c4a70cf5318e6a78d510fc634cc4a94c61937a05f43f4816c98bf26e42e585430b35316602b812298af1b6459a46218c4222f2628c2cf139531364de817d00f205b2625c2c9057d312635583bc988701e459c4c0988ce141c2744b43929e283c5a58b970a862d0a5f8c30d061e2f1a504c85f1629279e09489e70255099e4df826513ce099a4d2c3a9143926864d289a1185e30c46138c1b14123062541c7e5071d285e4a88894938f20b43c188248e6f23fc39b48b796ae2cbc08c48b182b2052c28046359376285c24a84910c8a154c31a88b7116214aa258ca8314f9110622084b0881711044e343f587ea102a4e4c38117e112c625889c88d7f12c46d244198d7e352c6b0441388262bac20c8cde97fb104c66d4b638826336235fc6bf16c510fe6b2843e978f01ec60446938d2626e25d4c0dd17f91b863708bc68ca305f403c80bf14f5089611286eb0ca2294c463405b93760f4402d844700a20a3a5c9c78317252b8e4de86a315c512fe2ba84be96b303745ac4af58e122bd25d1c4a70d32142c27e46d390ea1b4a558c36115612aae55689bc8be317bc2f885e315552cfe2f6846313a927de4fb89bc963b10bc5d1441b8eca20fc3b78b6a8823106c2084a67975226f2121ca67137d03fe07f807b04861f12545cb3f137528fe13789bf04fa28fc58e4579951626f229dc5eb0a7615e429a49ff8f0227fa620c3ad122e0e4a44fc99d113d0cce23f83328c5f18bc4dd4c3f811a272a61bc7e5072130d603e82b6972726345c94c338a7a26e2616c941164130ae3f281b0984b0d841a94c21861a074a60fcd63087d307621a85bc982b00ec0134c0b82fe05e44e54c0980fa0bf2603c423084a07d25feca0f0a8a225a5fdc8cf0dce23025fccb0f06391466230851897e7173c2e14be982022c22184c30706120bf24e2c9c5138d2f9e6668cd4807f00fc020812697cb1c4c38a8bd497bf353c54ecb631abe1afa023ca9d137501160228051024d010e0218047024d2f762738a3109d12c1e2e78b0697b71a7c33d4bd7837207f25eac5f90bee0bfa5e9c20b06392f3e10481fc979b257449c4bcb8ce629843384bc98d3e19ca113ccf5044e33da5e3ca210d96250a111ccf7044633d2509ccf5142633da4bec97d087928761c88a1d07292f1642d84350e992f0e4de86950cfe19d25dec85b09f12eee42d8bb9906220925dbc9bb183218fc5dacc2318712b862588ae0963f2c7c4df4523827e148a5d9c23717630eac1cc4a598aa223fc2df8a590b852ebe2a188948b4f169c4dd4bad92a22d2a5d5c02b03e91fd661f87f51832308a5d4c17313d605aa5d3c873141e23125d2c4330aea2c1620b83b28c972c14325831c882315d42084ba38aea1faa28bc517137928360fc8a0d03ed0b6616c89ca9743117417f48eb8962368a342c68511d624e2559cab312752e7e50682628993119c18e44c78992131c17f4b9d86ae224a5cdc46117331b4417f4a118522284414749e3937e099c4f182608edb26f4538876c865b0cb44e64a51918e29444604b97929e21cc5c84b958d0611ac2714b938bde25544a24b91912e293444e4b8f8bf625bc4a24b8d8ffa283c5c5c003054a0c6a5c4c9bf0da2253c38c4b878dda250a5c2c5730a2d26464c889bc89af108c26b4b8390e625b44a249918d3a26425c0c26304ce013c0db82fc96ff338467f8d010ebe33344814b7d82021142501c22b00f20b9c593422d845a06dc50188ba900f141c4034b7b89fa29042804b79837e07f25bbc43509f916564dc854711e2165254cc6a31531194e02e865296eb23c41aa4b7396ea0c5c5b987e496eb0eac1ca839701f208ea5b9c23b13d92dc65ab811896df0ea45844a6b897a15ec2188a6a96db0eac12f45178982145a5b5c32906392cd64df8a3f10b12cce4de84b5131a243a571c4a70cf11f7e3ef8b33166a341468b8cff15c52b763ef8adc932f1f7c4cb49c59666271221ecb35166610f2446c7df1119237e3ef88de8d7f2ccc35f499d88862672470caeb11c10efe2218aeb06b20efc675440b95d6102a380c44306b21c04628441395d6104a4d4caeb1351) (ReplayFast.packedGroup 6 0x303c60c8bb71846346a6c5cc4f07e936263a08c0f184507460e881b09a530ee45fcc39f07252b7e15781f48e071c0c47045c58b8a2fe256ec9cf11d62b7c56e49b19a5234ec63189b11a9d2cfe25c82ff08620eca3cac79505f9258612082d100f20b020c3c18705be2ab24adc96112b6273252ec47d167d1abe35186af14ba19ca6c3c90312991c6613582590e31286e16881f480cf05ac033816c857335b450d82b89b0b0d6421d8d330fc625f2414ca891051360e21a87369b0315742a045a58b4a2c1a6bfc61f063935f620e850907c514966a585249af72c841f14d79981605da6bbc3dd063a10a44844d758dca1d943a547b984de1ee2228c24108a135ce0c8817902e535c640383e29ad317e46b44d6f92ce27326acca531ab114966ac8d56829b05342734085810a14926b6c2dd10620ada6b5c83109c535a623f8c749acf21946ab4d658906119c3e4418183020bfa15cc2dd10620ae255fc46b157d358e2ae8357127535864de80e7168d266637c89071331357e155831b1abb351c1528d488dab1df436a486190c224a26acc0df01c634c26abc0351635353606f8b1a904b1e1c4124b8b9a8e35241558b8b0f61352e06e80e11a61211623088449a8b1b6c3dd4d4381ba03842a28b4a99e71b646794d3d8da21bac4a145d98aaa12122ebc5d70bb20c72697c6a31a5d28e607180e1100e140c51c80349487201c5ac84291486140a698ca0f118e073c3728553063904e602f8138991b09043344c85900e139a2e0c13b02aa170260bc553039d2b0611b8ac0980708ac1f24a33946634c42734205840a0afa597c3791a712c7e34983e2929325244a6432d865a272a57ec6d1163d2bae3b2831c811731444e581fd01160b024e4cc51109926c636f8d1c933316e43598afc8f2b112443547739b5636bc64645fd93321aca221c241161910f6642877313610d666428b2f0bfa272421e8aeb06b2110c3ca8d5c8fbf32143b987de944b17f45978a2495bb1dcc56e494d990a25321dfc5fd165e27241df4701965e17f438049b3990a26ca360cc850d810fc659785fd07e1252659785fd1291236e59785fd11b518c659785fd0c6110ee64285fd165e272421d4409965e32142fe840886872cbc1a14703965e17f43814b65965e17f45b24407965e17f420343ff965e0ffa08ccb2f02311d062fe8740881f17f4597840e933f17f44cf400b8bfa002c6018c168b731dcc2dc46b38ee61aca68acc851a2930062fe8c0097ff17f45ff4d17990a345a69ccc5113960b8415f4abf90822afa38fc71f09fd2c5e58b8483063a09bc3e04d378dde231a502c397140a0e42106c551041a29ba69ac55111a229ba56cc63b15b134c616e81f49a5f129c42f8ac5163534962fe8c85165e0fc44a68bf50811348e39c8c189a43331c5554d1b9876301446c415182a2272a54cccc71531237646e83f49a3315742de4d1390b62dda176c2ed07cd329623d8cfa97ef068465247118db61c425faca1319c11dce3b98e0b12f238323b9c77313752d7e61487f49467139c51984ea934b03d44d245fd97ea03bc5fb40f79376306c6138b5e81df03dc4de85fd01de26ea688c07905a20ada511c2410792288a687c9bd0d4619ca511ca23071d34362ae8a00840b08140fe4d0b87922be22d2c5a10b4a2c3a66ec43519b934261158a8e9a0f205c405871899fb23ac6d94cfb8e261c5417f4cf981c6037c5074bab85b62eaa679c8cf113933c647988e099d710944dc404980ba08c40244ce785fa1fa422487c499cb07140fe4ba589661c545d249e9921a0a565b083528527233c5c8428d852627a414a425d84ba0a345284147985e051c6184ce3980a1ce46068bb499bf09ac1508a5099bb219417388ff0dca2944146874a99b70d941aa4cd986022862669cb2f16ae2cc41ff4cd18a4604e25b8cb2f16e1323e6078c23191d09ee12c827b14a11b0e1e486c2999f2d8c6764ccb937e210423587b88c130f24117860899930bf402e828a95f30c041208af89447288c1c94cc78bd617b417f4cc58602269253bc9bf0f7229dc42c4711937e20b438c44bf8e2212fa661c4810fb133065e382e7193932fe1b0830106b532f605f8a7a973726fc59a8b9b0f9132ee23082fe8cc30664330816e997315a42d88ca7137529be4618a6f118932de05d80c109112ad64dd86ab156931461628c5096d70a943fb8b6a921f26f4341890e996b33d441f8cf699670fd461c8c4e996333d420d8cf68c8319042b74caf8aba185a656c9bf08d632b21fac9c907e923864e488e08803272420049a79392269a1d8c9c907610fc64e483f0929327244a4440993921022656c9bf12aa1eea655c94716412eee2548bba96d72dac18d41cb839606c2654c7c31b85329e4de819502d52b3e2558ace994b216c4254ca38de207445a94ca1937a15f44404c9f806e00f446b4c9d859208ac1604ae19082108c27146fb86f61bea4d8ccd519de1ccc4d58d17136234ac4da8d3f138a354c4e78c1f15c22b7264dc4a70d0619ea57dcc3d0fea18fc57d4c99879215644dd4bf387520f1412080f5073110b62168bf2992f0f2c1e388be992b0d941b0884893d726f45a389eb15d1324e606846b1809211e21a86a3108d324667a876f19ed323e39c8c3897a715cc4dc489386ca0d84449459b829e2f4c2cd4acf8d56)))) (q (q (ReplayFast.packedGroup 6 0x129c2d1835b06ca35f40678e4f8d3e32244dd40d181760bf2067c2e716860afc16e8a3080730b4401c808107160c5c55482e7058100e66db898d00760dec55b835106b602ec0f184c10cde26ec07683c905ce1af417e806b0366083c01c80cf01a22fba01dc03b13ad393617382c09bbf0c041ad4c398bde1a0461c4af590fe2bd261cc671149219da3d1cc3908010af63d184c30579294e4f882fc8f57231c52988c28f471eac3d182c91bbd392e06e85450a71285650a89ba99971a7c6ab44d988620ecc26c8b7a94eb29d46654e499a0626ca723ccf10c7e2f82722c75f199910264a6875f08111c9636d87249c871a742608435107a2d9c5fb4e4181b21ec271fc325178d363621a8bbc932733546c646cd8d9a264a71ec49318b50b1e163884c98a703bc2f7838e978b1a8c38584c110b62f1421a8c528a9f26ec34e85e30a9d38ee42f8dfe9c7311ec27c4e379bf228141d48df69c6b03b45d9471790be1c5a719c6ef10be2d4a6f4c8dd1bd20fd2718c4350341290e06e8a428e5f13043974a2d892228b421584949c5f353c21f4e2d845e2b0a715c9bd178e158a714c3b7087d31ae33f84e697ef1a8c42d8bf6915b22b42df463b97fa33b2288c511063918de6a8843e8a9f26ec2a7863b0c6d1e563f287948aff1a742bf842f077921764c5885d18d50f2e4b683cb1c21389e5078a21118938964a78d689c470eac11785ba9c430eb44a78a1c9c3f03d42f04af3950e0bfc219869d077917163688b868a73178c56c86188a6b14e429a44f78d4626ec27b855b15e625bc23a85c49c3b19a44e983d31376156c45e4e1b875a253c1c84b0f8ab62c3a69bc96f1ab21a7c6a58d56881b25b469b43ef87de10326f2cb2109cd34f62ad8d3c9ab335646f24b33937a17bc3418b32917f154445f4ca5937a178c34e867896d32f1c3154b67994a2ef22f0c22f0bc12b264238d2e948b170418e46378c6e2914564451b96d2146c5b34a279582289c7084e19944e0e4270bc68315c5385608c88009c27340c5ff4dcf8482373a708c2370bc1241e4838d269ba300346fc843d089227b468e41278756015c0934dcf878a0e3a6d6c4350d562822695c53f1a5535a64398c5a9a7b25d437788bc9a5b301460688d51b9d34ae4ff84c697c735046a943f79b820fda5f0cc050c6233c46918b64895b038406c848482af12b46b44151985e30c40ab81508baf2f842eb8be29a2f0b9c35d4c558a8a15ba4d3c9bd01ea313205bc0d70bfe02da370c0b5019a1b82209c9a708250ec61d884129353269c4d445b9876226a21f7c5b907dd26ce68b89b29803345c6964bff9a2e34aa1c0c3811801100662a840097db2fb45ff43d392f20f4c4dd4c4f989e26ea58bcb17137d339e07e8ce698bb1e3c62e4bef97de26ea65cc0ef1971346e6e889bc9a17346c4df46a98d5226f2357c6af1379323e43a8d3c991303b4685468981e21a225f9c2fb17e52ea62608c88957f03845d446f7832a1bda116c22d137d1946073865083171a4c0c545e78f0a179a535cabf137d26464c889bc8e1b1c3453549b18bee21dc2ac8a5e81430d5c05046b38d662eda1dbc9b1076d23ce6478bb691c323cc4704c53834212422d3c9bb0bf211fc34e85a6989f306c07b8c8f18a6313c2008dac9c1f0ea41c841c9839206c25e6c843179925de53788c712ee18a2701cdf91c052d965b288e09c1b1a2c33f86a49c1726ec0768111026d382634e8e078bc619ea575caeb0e0d381661c88dc857b08dc15e46b38d66323a701cd411aa6307c2208a231bed1c1e2418a0f0e0e0c72700c3c91519290e06f8a428e0308dc1f246c98d921f021fac70107e937fe2408975006a13fc5918a0f14de231c2a986e7100d37f61e488289bf711dc49e4df79b56366c3e18adc9beb1d0446a48f391b61ce44794df3846e312a6f8cdaf1b8637044ccc99511be26626f7c8eb1b3e36cc6d78dc31b8226541fb4ded88fa1972383c6e70db21c1a68ac9bb12ea1204355855b0c5d34066808d149ba3129c357490799aa3742359cde91871074e1e882e703a50af616482bc87f712445e243f78df2237c2dc890707ee1acc1fd4409999a2cc42044deb98ea0bfa54dcaaf15360c721a7ca41069d37a631f8c1a9bb7376c4704de7919e1b944634a2b945621226f2c0f101be038c17b46a98d3e1aa26f1c6bf1b65378617389609bbf07d467584e29bbb25a45904ddb9b2a23ca6ecc1010d85375e67a8cf719222baa6eac6eb16a5374e2158b7a96ff201c32e414d829a138a509cd1514262dfa6e8cce919fd373e5db8739187132361e28c8c87fb307c5b58d52832726ec0c983fc9b9b314c2004dc9856601ec03e83110cd1371e03e83df1b8d2fae5f58bfe9b8f27c45e34cc987be33226e2c39f0731074e0eb83df03a633222f3c4630bcd33fe67f8d1488e311c422b4dbf87b6283a6decc09008d36ee40087409b7303e407d82fc808301040288a109b6f09045864db193a626ea6d6cb6307ea10f22f3c5e7165536a62fc88449b4f237c6e18995133136962a988d10a8a18ec2b74da391ba10f26cec741181d366602f80469b2f1a8c60e4d958e8223625b5cd471a920aac5b54a3988ea28e26c9c9070d6536464818cb112992dae3fe8b6a9b1f08ac15f4d199a3204ca6c6cce91a76351667f8d151a4d346e4a78d44976f) (q (ReplayFast.packedGroup 6 0x30a43fa8dcd0826019418e885f0e8501966998c6f059e34746e58bbf144a34b46c58bfd087a33342118ae103d207c402c835501820d046dc8597188234a43c6806902460f0469c818b01ca0634197834700ca0d120ecc24116e226741c0800b161a2d145988257062e0c545ab8e6b1826268418586871a2e130c6be830105ce0afc16e8a31141e2f1c62287c31b3636ac43c8df91ab600e41bd87a106ca23bc5ba82bd199a372c1a080d11a3a16e45df803d144a303c61487f51b9a2d8c3cd86870fa21f345f288c1136215740ec87a708a91e6e699879b1a9210f46278d8b1cca34b23cdc79b0f3a2e423d3c1990cf11e863438d7d188a2cc45a287c31b3636ac6fc87a11cfe34cc1d689630f4e1e743d48c0515c2352468e8bbf0c0e30346668a2518521fd42dc8bb71b9a362c5b18dcb08791e865f2853d0d0e129c6be8e5710921e845188a0e97cb1a1c2538d7d0896105c1f18507141e2f945c887a50f3e159a5f2c7a70f42159a313c9631905095e6ad8257177e0b9c1208b0d1a2e31bc15f8b71168a130c16e8e590d0e35f45188bbf075e0e040058c1313422cc434382c5059e0b7468e84c304820dec7278df913a62f946db866918ce26ec60c8dab1b360f041d68da9184e1f0c7298afb1cfe28846e58ab706b60d4420b8c4506be07c473786271b9a05446668c0516ae1ec42ec841316c6289469988d911e6368a741c7551d03219415f4d71894e1a1c3138d7091c712044dd425784ae09441bd8db684af09445868d1709861a1c6be82e7057e0b7451888e316622d141bd8e531b362dc44ce83810016393c6fc8d5b13a62f9463389bb183236ac1d683ab0d3e34745df8e59182626846138afb1cfe095c6e58ab706b6311433c81f11b9a2f54666843116ae104c5b18417144a189c5db87b11b1610f45048d329cff283c44d8cf30c152d065a082fe9caf33cc72b854311a2226a72bc4a71ae20c7420b8a3108961e7c72b4d718d0e35c2641c8ef190504962918124949313f40d08dbe89f7140452484fa8ce31a1c3384c658d0e319273ec8ef0a7a21f42944e7b99f62eea3c6c78d024a01645704e79817e0d72338c1d50ce139de0cc81951ced04e600188b10a4604e273bc687094e168a63fcc7f112539d655482d1058139ce2608e6e9ce30d0437d4e6f8bc61a7c50f40d181820342736c7e506b939ae5df8e589cd3372c4ca4e658d0e258c2a3831908d614e272ec41d07c605542ce488f950a14742338bdc807703ec447403986f600e401d8db700da0c041248dee9b6f0ea418084a70d0e319e502839113761a7c26c4979882e288201dc241007525762a188d111311c1638287d88e87120424186e712ea1f6201dc03b0e86129c3438039038e0dec7288c6710f22e441d6895712ba181c4dd869f136225e46d48db716ea239c05f83410ce6262c59083e3082e117417f4db780721d0c01d8be51ca2071c1bd8c6710f22e441d68607137626c44bc8da9062e020451784a70d0e35f44248543063a39744d8869f094e1a1c07a89e103c6207c40d857b0dc236da72ece5d102639a272ec37b094e1a1c6be82e7145e39440e38b91075a0e4c1e988490a860c7430389bb1cd639740f58355017e399272ec2c1178e3972735ce51038e2e441d686071376129c34f84f90e8e1492734c6e114e20bfc20b87eb09ea0f8a4bcc831067e1e9c4bc4e5d894e1a1c4d8869f1cba36a44ff8e6799f629c417f8417167d397640d87810f0a29c43394db79b520bfa633c4a70d0e071c4e989bb0d3e136470d8b9110ea2adc1a883410cf219cc5ea881f08621faa5f2c30b19191d0e01d84a70d0e35f40e38be510f21d0c4dd82e707920afc54682dd172228d45074979882e159a3a1cdb717ca0c2c18b808110f200ec25386871afa00e40e3837b0d3e0b9c68b82bf178e0b7451a8a0f17220eb44ab895d072625e43a18b7511ce0d0433c86731cce319c1788b210e8a140a633cc6716420bbc698474390f2071c18584a70d0e35f416e8a35141e020418b8bc70d3e22642a1831d1cca39743a18d309ccf188c0e74e658d3e129c34381eb0dca231c46086230cf20d0454a4e5d89f21d1c698472d941e1cb43834db797ca0dec07d87e501820d5417381eb057d2f961bd8be505ce0afa5f2c1eb06b513660f1834106a1078e07780f50cf100ee6db81e3062e020455482d10076122417382c0841f105417f41e390b6090417382d1058201cc6f0803913a626ec4d8869f09820dec5f2881f06a20d6c6f7834103c60004035820f1cba11ec26c82fe97cb13040e3837b13c2386c34f84c10af217e44d889ff17ca2f545388415086219cc59f835b0342163c50788929cc70f044e54e618a7a26c420186071375397e5078b909b7f232c4668dbe85db0f041764e5d886e13e272dc3c91519278607780ed13c215e26fecdfd13752ed65da8d8a830f0d8c0c34e59913e174c5f54e578a7a225272ac69f07e5394e478835a8a6f153429b4e4f86820d426f7c37b16aa03441a840cf9a660edc0de8a9d087e37ba01cc039019e393c0e383011ca22e5a727c039019e12d4343837b156e0d441ad83410b460d9425a8687145e35f47278b429ca312d43438a2f1afa283a067c0390d0e071c06783010716129c5cb8d7d141e28c416e82e7057d033e55b80390d0e0dec1a88341196e) (ReplayFast.packedGroup 6 0x1acc69647f58e8e362a067c9cf019d135e02c805709ad1fae6a88a9c8fa3016412f44938a8e285a22ec49305fe13b422e405180a20c6a3e6c9510f1e2e0a350c6a1092d1eb64de8a8711011ea638589c686230f14188839684d30c54435404580aa011413440b981723052130c9bf173e09823d3cc0d01ee30a457d47a18aba156c46b479d91fe34f2273c46b1062139a3cdc4ab05691e3635584a9086a2ef23a3cb71133a2f645f58c0f081e1acc1fa459f884623bc2cf41df81ba23440ef8b4c8e83283c6df842b09f91cb61b6835483bf077c44b46fb8c6237a2367cc1b16c91b1e42f84770fb1190e321864488e711cc48a46558dd61b3a2e2c00d0476163602783828acf174c4dc40f3937a03cc5a744e1852221943a444d9937a2f1c07e8ca687e330144dd8c1b0e720fc2263c713098d0fd65b8899d17b22fac40087411a5a301431883f51a46237222ac0ef01ea15e21a3c4c1068d10f6420842309c1109605f8354880b26ec056840480731a8c54b400580721bec05d80c1089200e400283a901de0c041c885fb191226ea1e1c0ed1375001601c80051ce2319434f8c8913750ed617583c312150d1e34f8e068677053c73f42bd8da2162211fc6d90525085e1da833a83d30b8c160418b900e2f72042c23f03a100e626c830b0f8636ac18b831510f2001415e843d08aa062c3438d7d1a660d145b8899d0702002c6cd803906f60b9c1208347141e021426c8317062a1a1c22a80051362159c2e2858d0af60cfc6d48e7a810b26ec60d87390792396c4d18e7f17220d9447788e716ea33346e580c1017e0d0450580d1177e332462281e90ce6017472c86f11b1616e40cc86990d4e021460980f711ae1b1c10b8a631b9a15740fc82dd16c623044618425124a1cf42718dd10f4a1cbc6ad45c58f0638922cbc6c11369163600282bd08aa062c1208d290d0e35f426c8879062a0c5c34f82e7068e0dec33980bf178e2dd41608e7f058a0eb41c983c106aa1fc40c8817902ed159e34f80051a2e2f1c2b9867289b3001415e845506f6394c72786871afa0b9c12083471686274c55c8bc91375115626184b51a2d10f600282bd0d0e0d141bd84a71afa062c1738241068e136443c830b062a283c2b388e716ea293405f834114160344339819914c21a9c4dd8455079201742ae8a8d008e113c0a2831d0ade1bbc2c688c1087a0f8a2b3c0e5168639fc1d6839307a61cb226cc2bd05ce09041a38687094e35f41bd8e5309b20014253837b1c9e1a1c34f8ab70ce513665a18db0887b259c5904347894e1a1c5178755057d0d164768bcc865f11845ee43298fca274a15ec2bd062a0c5c12b42bd80720b9c12082d1058207440398dee84af0b9c1208e74842314f443b8894840726ec07683bb028604d20c6c013002e06320f4ce59183626ec3578ce282471a7c09141d992e221820c6c3171bdd062e07a89e0824717e42bc411395520ada072c54311a22122034c19115ad019658385c8808321d42e2403d8b9e1662002c241007a0c0418a8879000a263440d880f103e292c4c5898500720dec020803d062e0c541738e7480831a1c447806506ca29345ba88ef11ce0d0406883210d0e292c72e881f101e262c4c2898d146201044d880e513fe0bfa020c9bb079201740828c410726011c227831d0652010451886871cba223c03482af02260e0a020c041042207f40fc82af084a048c1c14065860221e4032412380b2159a072c4310fd501a63438c0703fa19542ce82190a162c8438384cb12ae259c103894080cb212429e85430d0e35f45188e7f063a0eb43708607137636a453882ff08621faa01ec005101e207c525898d06f6393c01e8b5506a232dc032868719b239740348def0642277c4dd837b1c9e1a1c518869f09b2388473f8a2108621faa034c37b06a232dc01c81d080cb0dec1a88cb7017600e417381d11ce900f61b2835a800b0dec0028a651256247c48b82e704822c3468b82bf09860b743438d7d146200f41858301062a0c5c1c68389178e39fc5ba834101a219e401b81990d3e235c2ae8b4c807b1a1c6be8917125629941bd8e4f156e0d6c33c83650d3e26ec6448e7e800b356c01c837b1bf2095c43c830b06020c5418b8dab1b361f0c1738241161a345c15f8b71168a130c5e38b5705ba26743438b311afa311451883811cd6283c0058c13134200141b288ef11da239c5ba8ccd1b9603040688c6f0b722efc01e8d1d144a303c61487f51b9a2d8c0328257000a23bc6378d1d062a0c5c68b8bc7188a09045b8899d0702002c5868b4516622d5c7358c13134233342dc88d306f62efc5128c0f18521fd46e68b63135a1b045ba80d1006e00f46e584c30616356c3f18069061621e434f8e3b0e8e2822034c9bb18360f244798393008e362c66a87390e662ffc4db8e031a4e33fc4748cf111b2045460240659a66019466686871afa0c0418587c31b3636ac43c80391cca34b46c5843d0ff62dac3d882170aa607e40e7842505ca35ea032c9bb189e0f246648d491882080c5c881f90f5a1094298400583b209045b8899d0702002c5868b451662095c18b831516ae39ac60989a106161a1c68b84c31afa0c0417382bf05ba28c45078bc7188a1f0c6cd8dab10f237e46ad837b1cfe21241d6896306ae150c60287b1063a181c60680051376))) (q (q (ReplayFast.packedGroup 6 0x25d429089ba87870f0c6fe487d800a26e2187c30f06a1126e21a88ff093521be47d88328f53216c3d448638f16219a41ec30b191920ce43180088fef33ac27547f585d20f9a237c3b91cc5062e41884610315116e22d846f12291f4e4dd801f0032039c419478d96e2225a3c3ca25137107d663681c703e91d1e25488570cb91c460d781a709f51bee1c08bbf075d0cee19d89b887eb1bec1fa46b59ae226e2338ce5d137119561ef8a528c8703b45b745c586162e7a203c4070e8d02e600880b88b43101c3fa454b8ce226f2299c0f11c95145e3438bc885eb0bd4321450b81f61712269c8750ca9134661c89bc8247048c4de4039894e00e2266ce17137912b607184ac86271c444df40ab8626040c05544738d6a0e3a134c24704d111665e589bc868b1a441a244578f122bd20abc77f02ad0c8e3bf8a5c856339644dc405580aa0982150c1990d3e235a14cc9bf037e0a64133428d8f322b3212ac50b18d503f64de80fd15d1085e29987870929082600e89b88303283c18e86e714a1041e22c8472803b060403d807d0fca041c405801d0566205c10482b30542060403d807d042e041c00b8079003a13144e386f110162f742848507141e1f9412a83ad07320e441e9887314a109564e386f110162f742848507141e1f9412a828d10e62ecc1e98a5084ab202c5ee85090a0e205c13c8807138e1bc4507855104a90a860c080f4851b1f9463b425591fe203c30b83d31505085e0c0807b00fa1f9408380171016007415988171b8e08260e381b7137e1eec07a8e1a840305fc10b41db838e06dc3e989be820f076c1d68181178e01ec5b08079101600742628bdd0a0e142403e82b3102e0804083818100fa01ec0ed8b6100f2202c00e84c517ba141c28487e512820d4c1918b43075626fa083c7e5020e0d444a08a8312020f4c1e28a0f041209545be89bb15821eec13c8883160e0dfc56a8b2b03121e3210fc68714c1082644d8d631189080619189e8806323b44a5803083bb23f459041db83022f1c03d8b6110160074262807917ba01f415987e5020e0d4c1c8839907a60f141b08351120225042838509174e21cc507855d118e24ec1ab889904b2154440341b386c227a20cfcb55137d06064de8573137a1a1c40f851682cb1a1c0a6415f87a621cc4a241498a0e2f7209cc0d10e1d03264738b208147252c65540a18a860dfa00ec81f003a26f42b986870a2d020e230876c80d72d841a8403385fe155c2e140318d2224e200ec813003a1c54389807b00fa1f944df82b31586131421a802500b20abc01980c915aa29544a085df02be13343c6865d177a26ec28484d10b56164c1ab854310e626fc1d582f704be03a40184033937e00cc1598873158500ce2628435004a00cc19280c505fe25042ef815f099a1e3432e8bbd10d2317c4dd84d10b3a14bc2d0835701d20bda019c9bf00b20abc5e381b715ad00c60db8bc6804b141c0cf8500803b01ec03e87e508c211ac67d80f5004a118467d8325178e11ac3898ad508ce016415981c7037202040db8149030200741b2837f160e00cc01840258e262b542338059056605240c0806b0e160abc1b08025179e0d6a012c435064a2f1c385881305660abc1b088ff184a21bc0dc8025107a05740b286f103fa26ec482874b043e148a035c01d1c360d941bf8b070db200c4514887d158100ce70d80f48063224c1508d06803b0c945e3870b086a204c1598817056213141ad8353120205840ae8165107a386c4dd801d038e01ac0d981b71a0e00cc2aa8030806720f44dd8b070b8615742a5831d100e107409c844c80631fdc146401d92022f1c03c807d05660abc56f81fd0362009460380310412020c37880330a461d2c051812b08360074050418188c214f467d4149937208040a4846103b905264fd87150e26207c4098817098a134c0a48079137a16c40ed815f08ae21cc4de8005129e0d9464a89451cfe2284453842b11621d2a0a4c94f13f60d9415984c508c2119c5a4887b029232544a2896f1cfe39440c044d393f60d9438a8713103e204c15984c508c2119c67d81490eda03d470d8877047e39fc07288070856274c60a420186c227ea0edc079137a16c44a78365169221ec1ea8c95115225120c0c9bb179235f20a4c46706ca03bc0c081db1c363254514837f0402166c18e86930d0e134c0a48d61182b2dec4dd41cb8366072a0eecc3319f506060ee818097cb36e45604bcd8d261a1c4904bc98d2635825dbc0e316c92ebe0e3825e94b706540cc8a5a973f0f1c71a4b838a862d2a3b2ca2f0b351b8e371852b0e961d940fe4b65900e0c7423b850096ab06dc12f4b4f87ca2f1c5f889f295af26fc1d5823704bd29964dd80ed03250a7614e826294c726e4343857310d129864dc857318bd28be2a389511451285e66889ba93c302ec18b835093bf0d8418089fa938f30ac17e485d8d3e23ec42e497f931a31ba4b8c54712a2226a4b3c36119c909f6135827d0e9514b65d7852d113925061b28352921f0eb44a88a04921726f4253890e91e70d041a943fb8e160fea44bcbd113722efc2e98dba8fdf05f41d580f518b10806105820106fd1f9e3f387ef139922364808cbe910312fc41bc4b705fd107e41b841e90d71bc4377828e90c30164131480f91fe22f20e6c1b303991fee4bf888c8d67) (ReplayFast.packedGroup 6 0x1aac1f94007800e0c5c18a8bc6800f00c4003816709860964228824113760e3c351855b006a0f4c5ac8a8b141e073c4598a2108661b944dc80658ae6019212cc1671b9e00c60188bf1117224040188bdb17e205a4635840511720dcc54384c30d4610d40d084fd00fa001c378830302ce0dd42ae8a45109609ac12c826d128208244bf893b07be29b454386a309862a045a589b9166a1a1c49889270cf529b644e894f169e26fa45cc16906a10dd6543816917e210d4351837506a110160b4803117e216d402f84350d46059c0b1847b137610141e886290bbe15044dc40318062130c00384350d4629b45ac81a1174e1544372880880630c0c26186a316b2001c0b3816312de22e44dd85b5086a1b9402f84fd1746068418e803113712f6e375800685ab26c44dc40a38fca388a018c543141e14344378873169a0f4c09a81450ade177434680a3130600c416a889a979f26fc11783ab04c12ec63f28ab6918732c467f45d1980a1ce438142cb81b22ec2003c4c302c6059c2e8800685870b9c46189bf04560b0c15f82cb1811230e4a7823f137117463518b5910f20c2c21a81a1141e23fc2e888c2976303746a64b9d8f0a36a2449c55313751eae34689cd128e2512195c87912020cac4634797900e18a432e4659941e1eaa305c29910510a8627e850100be0a822e8c55b1376068427c8a0f0c520f4c5284009878a2ec2003c167000e23fc1208892800f001c3cb88ff001205a41a8800711fe059c0b18bd30b6a31a45ce40098c2e05a44a08bd3137223fc1818873098619643518009086a1d2c0d085d10c1613f25cec05f026125fe1ab8b9d1502226230bc8d10aa2185a449cb7d071e26ec2ad88928f2f059c0b4800706a224041b88bcf17b63194637897f02d226e4261801d163a316435180390b621e5c37088071a2531960b48351060621cc4dc890117a60d4c1b28167098626fc7108cf30d4635dc21a81a097b726ec0b38450979f156c45e83d312de0e3c1204007956e001a5a5c07b00fa2f1c0db865490671a7c5b3400780f205a4261800710662b443a9890106a128d64678bda9067001c0b38241071e05a41a889010ab6224a003c16713761144632837312020c0c0b48941000e26e443980dd01c223442a188c716962442003c16706063194480837306f20db40b4894106a60d8c4dc86871376130c32c8a35137620cc63f8bcf108620ec4dd83c904820e641cf8d39000e29943528cae946b28d44df8e22946b28d45a14c7f937e388a632c16906a12f6e4688d568ea721cc69b46638cc61d4c4b68bdb18ca05a45ae8c771a5d29562158a548ea72f6c56887528cc72b3c4dd8bdb02ce114232cc42b183a1d2c331865902a6056c2ce4c1d81be10ac5c1874a8ea72b3c3a989bb17b6059c2284ac98ba626e212ec6e719be09741eb475382d22f6c1a8890117a61d4c5ed8acf02d22f4c1a889011376059c0b1885f0d4616d460e83d10c511d4e4b688731bce2b220a5c14b0ea531de4398de698d70dc41a84c6790ca215c6f94c6597b605a44a0821e836b06d40e44c5986a60d9410f45358a9a14d262bc169156e0d44480857f1441087e10f89b897b70c5418b8bc696470d941bf4acb88ce2f6a288ccf3113a2b2c35286991646144427f419f937e015c1d5819e8f971f2c5284a4f913a293c44c4c4f86f62dd260ac6a31485237618c89be860b236c39c88dc860730541818305178d30e62a8880e97ef10d45fb4c3396621e1a614c3a7045e30a2615c36106f60d72614c3c9073107e60fe82dd03f128ce3fb8a3283f307e467585b709c930560b48c2497b7141c3f08dfa97af0b9c15f4bcf931a1e0c41882090e5d29164238a449797017c5e4c6a309823632103ccfb10a61d220ffc1ff040e18625cfc34106a10a7671189ba80a726fc029829c9707068427e815906392dbe1bd835494af295c2c940bd87a202f25aaccfb0ac90aee432885b05752cee42f8e54965706e40e846b9878a1ae255fcdb9062a19a2523c4c110b60682040c08105ba0b44347846b0a62105c25b8b5a8f3f315c4dd4081848a1e0c04089bd0f161e2453885ef0d020adc26186a30cf102061228783056e21cc2a38951188601fc3478d7d010223c41b088fd148e2d2a040cabf017e1e0c6218245056e0d4c347807d00f601fc486844f0f3e105c6038b5b010238fa55fc783188611ac3478245087a0adc03e807b00fe0afc17388650f121e2c56a84b711fe10d417f861f082e16542758807047e35d45eb81b28f3f11ac29884eb0f3e2afc4034a478f3e28c221ecabd0d1e11ac523843c96130d846ef48fd91e231fa004c8fd001111e621485cf08d90ed60cb8377076902e623c87e10fb101d603a802b01712bd607a8b3a927f17ec5ed4183830624fa56fc31713f52b361858bb294bb0db41bc89ca94ab1d7424a4a53846e243a514c3ad129e2c2411b89be944b06643558136938f017c2408132934b00144dc46b5816a27ec4dc836514e2105c35a460b8146182a48acb830639182e5078b91169609bc30548e38332065447184f8816310c448a871501620ecc20b89b8816302c405a8ad5137120fe28f883e922b02cc05a8b24920b1b7c6a748c5882226e2454c22b164d06be3638477035e1402453ce190725225e18089a491270f4c1e288bc91071a7438e452187a6)) (q (ReplayFast.packedGroup 6 0x101620289bc82d312ec0b4453192be1a1217dc2fb0c8513961e4810504920e4a269c78b0c0112fe0cc805f0a05126e23d85f913a9102643b853487e31c2426940418ef601021dbc1a114890ec64df84bf067e1b3417f42c393420b0a1b4cdcd07610b0e16183b0856326e4158838116e22672158c00b0562126c204836913520edc1b485b9188e126c32883f0876f306429883b6881310244d4825909ca304a158cc11134226a43d38b5702322efc158454b82322672272c4e5137514c65ab8119177e0ac21f8c5730eb10da624d83f106d213963288303133a2d5c08c449b988a16e420489bd180a178c4c8869d1556130c59c42599376306c39c8258881f18f45654409983626ec005873913450fc60058c1313410ede6098c2715f50da660c89bb0016268c4d0863f180a30421acc5991371075e2be81d683bf32246cd41d78d46126a0d9c8ad0ace23820d8c3691a71033e06789b90ae224dc49989b9019e1bf42ab80cf96b606cc0eb84310f1226e46668dcb0f16033c3c4878303ae310c4278b5b1372105c18f8923126629e43c58245017e3364387823f03621f9403d85651ada157c1ac87550a621e940ef43599ada201c42784e4836302fc66c80f51886105c35a89fb157225041b1835f06f2039440383e30d2605cc0c88308819f2b540678b09191224043cf40cf977e0ebc1c0800b0f061df46218b4516e20ac460989a116ae26e46198c0f16be26a449689370072311c6e68b6313562f4459885d3081e1acc6c58cd50e6626cc0d88ce119d21e2c3c48ad501ea356c6998d9b010230145f089031426300469f89c3138a34cc0de8c1f11d6174c5e887590f8623fc4dd8c1b13a2187c39c83c908120edc0678a9d1b56367c5668db51a3a370c4a989950df20fbc6c988df1b82261c4be835919221ec2184cd3903db0ee46e241d7937224dc496878b0f1226f4538854a83672d6c3c4884f0365074631886ce836710444dc41b18f062c343c182e7048a1e6c1228783137224dc496878b0f121db468b807b00fa06c41848b2b036506c66cd87830efa24b43c589b90f1224dc3b68c6f1a3a2efc1d78381048a22dc1588c13168a2cc45ab8787181e2d7c00589a11a2e058c6238dcd08260b9c15f807b00fa02046968d8b17fa26ac36088d31ab634cc6e58bb10fca07445e88ccd15aa174c5f08cd511d222b43998c011a7e270c4e281ed03ae0dc4573806b03d606c20f6c43517a2366c6d587c311fe312406783f1129907463f281ed03e207445b0835297d309045f4442d91fe10b2285c0130a15322e18a838b1659320e47f8c8b07ba0c72367ce470d9d31fe1c582b6961b090458643e786f20f9a631c97b18c52bce47f8af298d315044dc47fb8ff6364a632c199032a15e262bc9bf04560a62615c9bf129e1b4457b424b8f06092a266c9bd150e13323d4c4c1131a1ea25edc4c107e52e564b184328cef19dc5258678920b347c4df897b1209052e0a58748969726f4253866e95eb26ec2f1869f155d284e5098cfe95b709041c94a578026003422283e4947b156c4074375802e003c00987e506e9286e1d588fb86160e62456ccff1a022fd4481419f937e067c6dc48a38afa326a422c4bb08f63632300c601108921464ba8cc28b33295c2cc47ed90ca216c15f47cf817e30aa3e5c30b00111e6625a8b94801303d40044745914622b2274ca3d09d11a9e47780e48c8f1f3c3e5447387a625b4239457f86ca26e43478ada828b191c0a289ba801308bc004450f84a21df41c845059b9603b46fc848f1bee0c0471b44f79196132a0ecc8fb0d4e262c0ec44f593760f1c3f6419f85b6067a24ccaf51379116e214844c877b10d4282430397a2174c5a542c38f4e373215ec8511c1904de4dd80e7028a04da157c1c71435096e478881084271f8436341698f32116a0b1c16904b60d441b5837717b631ec1a9836509321a8c181800710ca059c0b189b90ae611e41ee8363057a21cc27b857f09ea141c2878807077a2d0c161813d028626fc157810b042515fe24c816717b6096c351816918f626e42b982bd10e613dc0b184c30afe1d14003457f8b7a140c31483c8857b26e42b9868704b605a463d84990d4601e4181800702ce130c50e84511c5a09041d689bb137e0e3c2ad857f136231241f083d309ea2a2c1f18c57057a0bfa24cc25b156d015624c8055063531661d6895114391e363c688d8987b0f4c1c9425b80f630f2095c9bb003604fc50b80610252096c09547758d4a1dd261ec07d0fc92f6e5f8816906e20d4253fc9b9082e16724f2c6ef11fe29fa11ec9bf047a27924d6c2cd022526ae4d589ad17ea33b25dcc43511fe15f44008a868f5b328421a88ff0f5a200642d86eb19f61d223acc8ff18d11926432885b04821f6a322cb711001141642f85048a671a0c23589630a650bd63ad875905ea19243224b8581ea03b465289ba969f1de45dc4b4b97b22faa25cc4b91c720bfa596c2d102250cbe41884af065d2a0611b8392877b15041de8d0c94db21e41858a5092ff2e144de493b92022e7a498c31d09221dbc4b34927809a0e0a45cc0471a31082e0f0820b039d1a5e40386969167063c0cb89ca909721e44398b7c886721d4596440581ce05f449043f3937a1a8c38e437593ba1142136c5cf089909666138c3c806b1a6c35889cc8063) (ReplayFast.packedGroup 6 0x21941738dd482632ba44de8bc7062e388a055c0ab131a04c406687ac8263000402d80d7016a13b436989ff137e0b240558237032a040442d8007058231cc174820102f2099c085836d06be1092055c9bd017e38ac18b8e22814f08f40684091817e26f202dc05b137a129c0d988ff10fe10d405386a301222f4c2d185bd08da22bc055891b1372161c2c58af9113502ae47f89bd0d4610d45e985bd115e11b425385a310fe244c48b89b90b0e162c57c889a81270b44089409180b626f407689bb11fe10d45e98c4880b723fc21a80a700b603bc0808349137629042ad8c6880b706cc185805b019e2ecc4df405b91fe10d409880cd11fe10d42cc81b30616016c0cb818f0126219442f80ab04822fa4148828b01220cd415a87ed02c20b143f8835c8127016c0c781970332033447f84350b3206cc43f8dd5043a26e42a0855d0ab622bc2bb805f02660c2c1208be9075a024c5c88b09074206c2098c9bb0ab61aac2a089b8814f0f140d9405b886a06cc185800100b6017c0558be900ba01ac5b083370aee16d4512810f02e5016e47f84350f42016c35585411371016e3d080cd11fe10d42cc81b3061621fc00088d709ea04c40538339178e09045f483ad00b606cc18580cd11fe10d42cc887f0dd6035c719885f043a2d545cf874b0e020d6c16e85c31372056c4df88f106c2253c615852d1711016e145805b051e21946ea821d0e020d6c65f8b35137e0d9415140ab8616000410d824100ba28a45b08b690fda02ac1648357137e250421942a3971a227210dc00116d2031461241b387da26fc36888ff016a1bac2d6887f087e1bac47f8617019a10d42cc88cf0366310c4de84a70d4621bc5e98bc1057a168a0d9c241168a233c1f689bf019e033447f84350b3206cc1528ccd0436219415f82dd06d1086e46786eb11fe185c21a848707da26fc4a780cf0da22cd437588ff086a1d2c1518b451196233c0d982a5199a185c05a85ad000204041b48d6d108612ac10d88cf100e12ac03d800714fa19745b081990b561bcc0b986930ce1086e5fb821b0d19121e60089bc887f267c0768af9172e26e21b4cb570a960da436686eb17fa03dc60d8b3117a20d0c4fe8c23177e26e42e988db0802338405a88ff0b5a0c1431d8d1d19aa33a43cf800b134226a43bd86c1137e372c36886170f86033421a85991ab630ac6eb8a75188e32b41828cd519d236ac60285d10e72284c6938d411386361c4bd89051b0a355421f8a9d08821afc6d089cf17fd0fb647f81b30dd602d471185ac86fb16ac43442a58dd623fc05a85ad08ae388c4df41b38366033447f84350b320e341c4838b062e0c0460786eb17fa26ec30b887f000202d406b8c03056a18ac2eb82b7137e1d2c16e894f019e1b445cd8af70f7628fc1518059063a286c001815b14d616fc30a855d00be0fb409984871372148c1be8b91054a23343ff4c0f80022f1c2ebc7631371146e0678c8e8367033447f84350b321bac30b87c3062e21fc000879312da38cc38b885f1bce08746e581b3178e30044de41b397a2002c5ab854b06d21b344d0830117fa03dc66689a90a36356c60d89bb1b360e2c6d58ce10e020adc4df8d1d05a60b444a787e304262d143dd8dd70bae32b46978343192626bc6028c471b2a1bec360873910ee2efc6788cd50c7634944748833036626dc69389c51a8224144e78d53087e2a744758d9f17fd30063518bc097ff36cc3b98da697fb25bc51e4bf78dd6203a482cc6312092fb6248872497d7215c2608bdb8d3e31e25eccaa916710ede21a83b716ed2f062538808976b2104685471d8e3a26f25b8ce49161a1e225b1c03913712d6e31f830317810da65e883689653384c3cf8b0d97ea33a257dc07505f91636480835a84630174118858c8763063c0bc8172837712dc4df89550762220402c8001143502160dd8084959b129c51847c199be09ec3e04a7986f639e253ac6a30ae635da535c1990d4605aa148c3c904820a4250dc0ff16c127f66ce8b290c85275606782450d7126ce2a3895f11da320231fc63f17d62fb44fe864493570eb44a8839293472d4445c499f87a60f1c46346fb9bea32cc37d889f8e72227a4cecb5716620d0a4a6ce23062e00041608bc70ec626e2499c94f019e2e3a491c37313c11c76343871c9157075434388aa920721cc41e48d98d9a03da46ac3c701da286a45bc1450add228e2578c74913f30646ca46418aa204dc2b745db91a2176c3204771937a13043b848779376306c39c8c230f4520ce6668e130f3e17946748567028e33546ce8bb49003216c65147ab89822fda08cc11917d62fb44fe8e1486d3152c5ec8bed06062f0470a4311937e1b6c4b18a7514d50b0e4cf82c283b71ad436689a101ee0da2036c011038e076c03687bb075a0c423d2c8730f551e7e6828bfe8f17341460047899a0a26ca3c3cd0318011dee5fe89aa8edb2ff4677473396c626aa200cc3b08011bee61d8d8a8d9f1bec609400b8df6002a1c0c38118211b361c08c128d6b0e0400546b38f0e2352342c78711b1190e3c38c0e8c7f2dc444f463196e2267208cc119113d18061b2890106b5101e5498e4c80ab01544df4305880e0c122fcc317191516e62f588a28b33035c40044c781ba307225dc4c71065062e25d818a8afb34844de43f5880e0fd229acbdb1379))))) (q (q (q (ReplayFast.packedGroup 6 0xff2179c4630942114c6cc4291852227ea15ec3bb07310a9628984fe85470b345548e4c854322b4693429b825e0c72129c72304a502ee60d80bb13750a5e0b18d16848b2b64122429186560d52147c9630da22e42145c4ed12a235a2027c9bf05fa2dcc285804f04ee2f3a133cd9d10ed097e1798d6e84a726fc39082c9038a1f44271424591160c72112ca4f075a2eba06bc63b01ad087666a821c815b26ec6668ccf165202b466a40bb9b3a02ea110cd9d1be904ee4dc8a71168104be09d812e843b1db4594421b921e2ac44fd4203861613ba0dfc941152106ce1e2830b072d06c62a28a68825f04bc27541979b26372c46f415f937e07141d3825e82b7311c0b18c4482a71a8c5bb4139816602d4455413590e624ca092c0cf1289040e4dd8c1b0e72376a06bc8d31c2502ee61180ad8e7232ca055cd870ffa32c2053c7e31a6634ea052c05716d902660cc869d0269016e1598d5a80a326343b8403789860ada016c00f13ba0262011c0a700a20c5c01689bf019e0c040568023006e26fc16e8c2b141e2e5c4dc4037981e31fa016c0510716029c016870905920afc21a8036805b00b4056887f0dd6250c496893716c5014605589bb00a2146c71189be80a300b443784a7015a008c05589bb014e016c43f825313f60d941b089b900a2253c5a18e2318560b7412082bf10ca2cd4421883b034e1442028c709014e26fc11b82c9014a0afa016c0ab1376029c02d8001016a033406b89bd005a02fc080831701320d5c0288709128227ec1b08b49137e08dc05282c9057d0146000805b015626ec01680ad10fe1bac28d8943137e246402840ad814e1b444df823705920afc10e88651ba9029621a803680ff335c4744051815626ec02d83170176040c04c8c2906ae2504640403790ca02ac4dd805b10fe1bac05a80cd01ae00dc18b80bb0206026402883570e9208744a08cd9169222544df83ad046e16ea01bc0ab1376016c000802d014a000402d80ab137600b44328023014e1bac11b82c907ca00dc47f874b0e9208744dc8cd9094e219443f800100fe02b45cb8a0f159a210c41d84b0815b02b44dd8517094e219401281a10a0e1fdc0cc84fb01da0f2417082e90c16017c11480470406281c0fb40ad941e231c4888b90814b26fc06786d1129e2cd4432871100b633643688023141e2e5c4dc407f937604e42b980ad078e39dc64f402391fe008a028c90113c100de0008aa915c900b64de80bf1c55008e2848023083a26e2011c023137e02ac4dd805b006e129c4dc805b014e02ac4dd8197004626fc01686eb00a201fc215874a806f26f4080803680ff219412087da805b253c66c821d04a621fc393876b0ece056c0168365113a26e446680ed006e01fc33e898912d624a432b894480ff15cc2ce40518a2e0f8a016c87f0dd6000456f89fb071a0e2c1858093005a00de01b8ae8805b129c43783e30cfe0142011c197043a02ac4dd80a700b621fc3758001046e0b241f282bf085621943a5876b0ece054c0ac8023005a0d9456f89fb01262f1c18589bd09562e8c437805107c500b64a78cd910fe000405a80cd01ae2d2444e835701da08dc16482bf10ca0f9401b84a709621a2c1f189ad0bf20262011c6eb014e065c11b870905920afc432842b0e96056c3b7815902a60f9402d8253000602ac4dd800100460d942e280ed00fe03b44dc82c9005a01ec11e89bd037e0d641ab85470756049203fc0d100fe26ec07689b90dd610ac3a5815b02a61d9c3b5800310fe129c43784c703321a6434387750b3a260c4a5865f02be182a03fce2b168e0c5c34989db06ae164a028c68b0ee900de4de89eb168e01fc58f4023846e0b2415f886507ca26ec56f89fb16f228345e38385071a0e2401189bd0fca12ac01680370542098402380a500a1065e05386eb0296219428d89bf046e312a098c1990d3e05aa055c197019e26fc122893704422464496896f014e016c43f86eb18060b2415f886501562b7c09889b8815700045e389bd094e282c05541978dd6016c0cb89bd017e1c3c5fe419792de029c02d887f0dd6000425381970bf6129c053805b046e0b2438082bf0d3e219400380ab068219e434389b8832f26fc3688933129e26244c189df032e2f6459a89b9129e1a1c5cb88cb0a3a2a141f187f30b121a5435b419795be26e4098c31713be23f41ab80bb124603e447f8ab2815726e4253869f146a25bc43f86eb0cde245c4ef870f1722230436585531aad029e02d8001016a035c27689ff0da626fc16480a700021bac43f805b01ae02d427689ff0da602ac4dd813112de26fc11b82c90e261b84066845d04ce2b5c02c8197094e26343508e3d1112251c4a581b1016a033406b845d015626ec27680010dd621fc02d87130dc227fc4df896f0da608dc164826715ae01640cb8e3d1112129c0d9890113c21c3c5e388c10582154c4328cca83671f2c11241b1978606c447a870f044906c6412882b0f49065e4de84a90402216c3e5829b053e0a5c0d88197137906c60a58d4b0a4a34c4403861d148224f2098c96f137e08dc16485fb137a02fc10082670952216c14d82970f9604c40cbc901154a27841af8bc700d205ba098c6210a4902ae4ff89bf00b60004055823700b6000405a80d701de04c42d887130b62065c30484ed131a0b743974197929a) (q (ReplayFast.packedGroup 6 0x26342a386811726139c270834512ca0322027c4f507c9013602689bb079204540808195017e04ec18a8317178e2b6c08e8176809b045409d8317062a01345e382411372151c34f84a707ca2374268404d827626e44d88301022a10d418a831710f2130434f81630fd2013c08a813b062a0c5c3f483010a8e1a0405f843510f200146278afb137e01241248109124e013457a805f0a062a7c1d6820b1355013e42d8b67177a291c27e849500be29f40ac804f0a8e1a044b1823f069214e418f80f500b20bf42248382809f26fc1178165075a03d40d886c3062a0c5c3f4869f0602151c2f18879045e0b6c02783ad12c6014c20d80f5124e0e4c3f283d300562a6c0fb826f043505962a38a69009d058e34f84c1027626e44d883010bc610d443c8165137e058c42d885d0c122d9c5d18a35059613f419a84950a1a06fc195421b86ca2262027c5470d022ac45c8886d038e14e45d587b5009d082e13b8260837f23d42718547113621b44768ddd1535058e4dc813b022a0c0443c816502c6121c4df4165896a151c3408963047e20c423581650a7106c624881b11b4a26ac1e9820a8363283c0d8849082cf1d2c539874e8277045409d80791672059c4dc81bf0ca226ea0dfc98d0d020d1c2bd828a8277045405f89b91282059c43989510bde151c3408443037e086c4df89bb08d606540738453140215741ea85ef160211ac3408b3703aa04ec3fc81a516862a7c1e2421b9372059c2f78547037e26fc5808081022a02fc43989510d02110c31e8941145e25c42cd866b171d06fe08a80bf02ce26e43408443059208ac25387ed000e0f940df898d127e2b4449d84b8837f26ec21a8ba310e625442a3868110de250410d8a2f1a862a8c34b8465083a2eb20b3c9b90a8e045405f824116fa17c44dd816700f2378459c896110ca130434f885d086a26c45ae84bb16f613e43a4874d08f61b9437582a702b22a6c5c18aa712d236942ee84ed1019059e12084a7022a2df44dd85f11372151c3408443017e14640b3800718b21fb416489bf08d635f40df86188a330904253811516fa26ec2f889b90a8e1a0422180bf1282146408a80bf128209045be89bb0be226e42a386810886146c71681148a3726fc4b188310f3211ac30c841d1521146660189bf1afa258c2358a910c3113d616484e58fda001a268c2b51806359c29989be898f058c68b44b9896a216c3a9444386c227ea1ebc78317750f1620e84ea866b15ec58242f386c239e2114c22b164d06760ce87f4822b04542f7822913721a04179898d1672130c1f942f3822a26e42b984d0842f1b943ab83d6805b0c5c016418d90b6295208ac241022a0c2c1e28668822b063408a8609137d04560c68229098e0cd40c689ff022a03bc663831f0972091c12484490fca00b408f8a1c822b090410b8435063e26e419a885b13fe13040c689d310f2258c1e485470d0203b4303811505e6011c17f88f90886297a263cb39048201dc03987e513a512e607783c90be20e4c3f2805d022a011a221c1991a19085e0c68217066a06341e483150fca2774272805d022a011a10bc9d3048e11244ee802d023e28720c6c9b90d0208a44dd85e30d3e26c419a89bf045e110c11489bb066a26fc16d822f137213d44d8869f0bc62bd42a38681098239cc33b8579086a15ec4c58985042e26ec4dc85e30d3e13042bc86810cee15ec21a8335137e26c40c68228842f085c42d8bbd0e822d9c25c847b092a166443a890113c2131c0158cdb1132221c0e380530a31131e1a880010fca01cc027444388862ce4261807700e61f6c50f86790fca219421a857b16ba12e443a86eb098e0caa28cc41b03f50cd64dc84f513621a7c2f185470d0208a44b1851916720904261807700e61f6c50f86790fca0cd443289410af610cc25c451993621a7c2f186810cee15ec1a444f58602286210bc8ef0a8e26ec2f1869f15ea216c42e870b067210d424a86350eba1d6c24886d709da256410b418d888608bc0c688150546000425c4339930a0ce2279c22f0dd108a6114876313710d662a88064845320f42798241188a13d44dd8cd90a32372c3e18b450c620d6446c8dcd1376076c25382411bf2356c341887d19c226e455e8d7d199a1ccc5df8cd304522a3c68e4519951e26fa289ce83034114464b18cf3141e28aa27ac4a70d06178c44189b889e712d434189b90ae626445d289bb0792151c29f84f3166626e44c88609137513ce4df896313fe0bfc6638b8505e513be17f8a71160913b62a985da89c725644af89cc89c3394442441bd9a6606f2243c2e7193906f60de84871a7d128669989c1136a34fc36f8d1d0439121e3c38b0d0f151176670863b06b910fe43584e0884b1a7c25c43fd89e614621f6ccd719d2284a1cbce45129105166188145185d0e2e010801f19690e1606c80dd1bad0da607180f11bad006e00c801b196908a669986c10452159c05d4229999e087466a8d3f19d2270c114435d9c26391410e4359977e18fa1a4c5e713fe0bfa0cfc9bf01f208ec0cf428b93620a2a19cc8350a610cde60f8df915b90cd64dc85470d0210dc4eb8cd905a2258c2f189b1085610c434f8565098601cc50f87e512822e5454882ff08c61862195cd5915b21a7c2f18af5142a196423d8b128453366c6d587df138a33d467b8df70452) (ReplayFast.packedGroup 6 0xfb45648102866f09844df822b009e1d8c4dc428b90e623fc355896f0a49098668f8b450c6230141c080f30f4e311c6e68c0d17a22efc32289b90ba61bec22e8ce116622d5c0e883ed1a4e26fc36f8be305860a3436089b7066e34cc69d8e2f088208ac09289bb18361ce419e8953051609846cd8c8884c3372c6cf88d504ca36ac13087c31be10cde4de8337137226fc1648dad13760dcc1cb822d04ea38cc00e8c9c86e736b44dd89bf066e216c254843513720dcc4de89bb01ce29ac00e8e3286e715dc0d08b590fae1f541b94397818a2d845e380ea86e7388c5078a6c866f26fc4de833706e601ec03e80a286e7300c4df433d99c20e5c6924337937204944dd42618f86098216dcda104ca0cf44cc877317e5009621a84a910b600920a4cb1110110096012814885b32f7c3f582ab1b22254a152c13316a23602092c55b11fe10d4355854081e718c45ad40b98ef202e2038c071137101d642d84a91aad01c601589bd024a01d455b87e500e203ca092c02b137a02fc1b98a670332080c621833713760b644b785e916162abc16d895513be21cc09282a5062a0c5c63042a5930200ac4de80bf14ce066424b885b12822d744b883b3103a0a920c1c3a103050ece439896f10b600ac4de8c771a6210ac0be849502e213145c142db805626f405f837305b2277c16d8315062e1fa40be817085b721cc4df82db045e250424981c701490b6601589bd017e0dcc16c8315062e318216cc241005626f405f837314ce066c1c1819106a60d8c1c783b908de0b6403c884c87070d7c3964373805603d44de434999fa370c4ca89b717be27146cf82771b5e0fda1a3c85718f10cee42b87790e8502e64ba80b8854b233446582a50e810ce65df863e854b11d41524337937a04044f5420f964a083a101c0bf04050cd669d8dd71a890cae1b68e7881731bbc42980b885fb39245b8875f17cd0be669d83851a890bce5df8118855f26d457689c5066d0a9e2258aee84bf367c12f428d99c226bc72287328517353c20c42778d7e2742132c6bf1b69098647589d084bf23ac6da42319a823552112cd3f1381086e69f8d5484171ad44d0400b80162682103cdf9133507de6fc85fc80db005403641d9942210fa0d8c36111f906761e7819c835f220c4de41ad895e0a32052c0a5137d05a65da89be82bf1a8c2dc40cd819a1662028c0511379056611a89f2829f19dc4de41398f0a228a09bc54309d903ae0758230822b032435941058bea05a203ac00d00e9035e1a08a9481a3035c22e40c98c7e190a061c2f906e60bca049c1d509dd012e36089b6806f230c693402b806e057c180802b000a26e2015c15f062a0c5c5548b391372151c340804d02be1bbc21a885f006e0c8c4b188790ef227fc2608a710192013401b832302be27fc53887790c4e0b442a38681086a0c5418b8aa910be258c43c81b106ca00ac53884c10dde17ac663820719f6105409b83b301262e42015c1ad0056093c082804b0f8900ae377831510f21f94068831f00562a9417f81f70e9614dc06140c99092053c19d8137035a17ac10340c38ede2baa049c02f055d00de0af8315062e26fc11b82a302be0c044dc815f009a024c21a8036812710d404940378dde23bc2a389bf059a21e418a8317046e00dc4d683390ea2032426b8158812726e42a38681009a1bbc4df82cd02be21e418a8317061608dc0498aa9006e0b040ec80c304361c54021881710161c4c08a816702720eb44ac895f035e23d442f88a5026e14ec1ed820b05fd06be44c81c704ea278a09cc8f510be26fc02b8c81113624e40e388cd1492229409b82650d3204e41ed81ae8437030c02689bf046e057c16680371372217c43c81150929082e23e8500835f1f9c43841378dde217c45081af141d04564df81151366071c05241158a8e26fc064805702b1032642f88d1022a12c2061c9bf059a08dc01b815f062a0c5c5548093061626e402686ef10be21e40d8836511ce23b4105871500861c4c66380c318ca2a943a5821b005628343b480c9026e04042bc421b8e260c2c18a885f10f21f944ee8321026e33ec53884090229082e02686ef10be26fc5508cdb018203444ee8652806f130401b415f82be17bc0d880ef08a1057e026815f12c6217c4dc86810a8e10d40d6820b036233644dc85470d020c8c4b1843314e2086c19d41ad88d211dc30c81ad09f5086e076887308a1057e4df82d1046e06c452989b90416151c0af8c81038e02920afc9bf046e0b4402b815e84170d944fd41bf8c2613320d8c04d1376217c21a813b1676130c59c4165886e04ea0b1c4c10d3e15e20acc225113504ee2608e548273097c59e413789822cec4dd86ef10a623b447384b1019225dc5de4115854e1d8423b84fa81931a64258825f118d013609d804d0615014e3b28ab0809b04540298c43022a013406489bf12aa17bc09d88790d0611ac0ac89b9047e151c1c483eb08a6129c6be8539137606540738137008e1574054805f07aa1fe409c82dd0572001c03e83df0fd904e64df808108d604e45cc8cac82b304ec18041098e9609f43dc4053809a03244df8955027621e408a80bf0f06316c18b8315071a26ec0ca80530fd205f40bb40538276013406489bf060221e45c9896b00a626e2064c115019208ac02740c9809a2ea44dc4053896a))) (q (q (ReplayFast.packedGroup 6 0x1e9c1058c0d10ee104c14686091a3a1b040998d9b1836308c39c87c311fe36ac2538d3304c210d46cb88470f1a1574702845d055e35743d88b8b0006170409f807517dd05166708dcd199e0d747098cb3028a1792099c3c901da0ea41208392821b1e8c44f8400804b0094086826109a6008c0eb8af2821b09840128241137632244a786a3094e10d401188731372298c3438281076608fc289831c80eb12fc099403387da349a012c9b9024a00cc68e8ce104c226e46028b4501e630345e88bbf0c8a311c2e986fb16622d5c0e883ed1a4e10d431883810f4e373422e82c3051a1b044dd8c1b0e720cf44bd8231004a356c03a83850a12173c20e844d0eba33346c2843b0fd6307c4dc841d086a173c284844d0eba333422e89bd039a1f8c4db84411b42099408641cd983e368413289bd094211040864075806634745a28631180a0e0407987a7188e37346068bd1177e19144dc85d30df61174670826116622d5c0e883ed1a4e306c4dd8739067a25ec11880251ab626f4073807505860a3436081cd03be0d0410a835f06c60c2c5cf836f04822fa41cf83b11a71077e13080331372253c0ef877d0aaa09fa086cdcb021a1f0c13b410d9952043213fc77d086a23fc377896d0c3e084c18e41df804a356c0198d1d19c209844dc8c05168a03cc6068bd1177e191462385d30df62cc45ab81d107da349c60d89bb0e720cf44bd8d3312a61fac31883810f4e373422e8231183e0b0c14686c1044a11044de843511fe1f0c30f82770f6225f46d082651b86372c08641cd839a03842a88b4d123d07363e18dab183e253c68e87b1136e2f7c2208de304ee370c0e6877d0aaa120c377896d0d8e0c720e6cdab1a66254c4be8da10ee6224437c83ef03be1fea012c9bd1376039c21a8261137201d44a780330f0620c44118815103e2e94012830f061a037400185091afa0b2c0c585010d26066443d805f02e60d241a080c505662f1c000820f04fe111c5f881cd0a450c360198261129e1e0c4188075103e205418789b9004a0c742a1832f10e60c345078341192a0852197c783086a23fc4ff8551061a0a045d38ad5123a0ff41974349937205ac5e683410ce10c3e38c8a3f0ba90c3621a88ff0c3e18e45a942db886a360c0a4827d84fa2e6a140c8ff162109fe13f88ff0c3e0fda13fc557085908ae53f82fe821b0b6c4cc8d9b021901d603a81251371072e3c18e7a82eb0314187410d9b3e261c3e18dc0817b26f4063807d02dd01d61308033137202f442f894f0efa155421a88ff004601d40cc87371622215203ac9bd1376039c130807510e60f4440c87c30066347467089b90e72311c6028b4501e6303460d8c2319662f445df86450ba6040c1f68d270c620e0416187a71b9a0a34360845d02ea2cc45ab833d12f6356c05e87e317be08c460f877d0dde25b41098bf31b36367c1328dc30e2e33344db844104ee1f4c658843b0396261c6e08dcb133102f60ba8d5b006634746708261137226ec39c8c47180a2d140798c0d1836308c6598bd1177e19142e9810307da349c318838105861e9c6e6828d0d82117403a8b3116ae0cf44bd8d3312a61fac1188c1f044a110421a89bd129e23fc43987c304ee02f44de8bf2817b366c11f8d9f04ca370c08684ab00f601f45f8822b0332058458885411012250440388af10ca12fc44d80bd06ae03a2115cd9b0f8621cc4dd83d11372174c5df80e70e72306c6028bd10fa6206465a81cb130e37046e58998821b253c43989b9047e23fc21a810d03321cdc5888541115e2e5c36888550c55072e6c2897d199a2e2c47785430a5104364de82b9137226ec073894f02d62f340868341152621a418689f10c3e071c18e8af7019d04364de89bb01ce24840b58b6101fe0174086844682eb09844dc89bd006626ec07383d710b610d44a788ff02ea1b6413e8d0680eb01d46cd87c310e636ac0198d1d168a18c4602838101e61e9c6238dcd13761ce46068c1b184632cc22e89bd01ce09844a782c3051a1b046708bd113722efc2e9823f0c8a040c1f68d27166205d46ad8b57067a25ec1188c1f19fa370c0e58dab0fc6372c1a441cb9a6608944a989c50fd6273c6cf8daf1b82372c4cc4175886a23fc418885b07ae12a400e8a31029206645358bcd068235f46bf407593763222019c9b9079e21cc130894f11fe0f7c4188ba513fe009421a84a9006601d41ef83db137901d61ef84a910b610d41308831004a26f41e780751376039c439894f11fe102413083cf00ea26f41ef8831004a27fc0e28361137603ac21a80e711fe08ac1648c9d180e05d41a080c716c2187c48683fb02b2072c638828104fe148c4d14409847e05240cc8a6b179a0d044348d7e806708fc583840901ba062c56a80328813253c439823f141e0c745a18b910aa223b447387b5169a1cd45ee43f78aae0bda1efc3cf00ea26ec4de8c0300f601f4051407590e623fc4b78d4b1ab21aac03a8c0304560b2425587ed05150f6e1b0807b00fa007448689e9100205620bac4a9174a05d45358d6b1b0632ea1e7c9bd0f950f160cc8bcc84c309844df8609137604944dc43bd879629b456043a19b5a26ea19bc4a70d460e82130c261066e23fc21a86a3019a26e41d9c98d096a2e942d88a96809f08ac02743a188ee141c1de4397966234921b9cce1180a) (ReplayFast.packedGroup 6 0x1ce464483bf1b56366c6a289c51a76273c1188c1f19fa12e425783ef032e370457f87eb12a60734666816908ae104473e8cba80db26fc518854709ae1b745078269192a0a5201bc9bd137204944dd8037180611a403e80a2806f00944de89b9024a26ec120810117a206f42e98b5705e6306c6c48c47017618c4366820b04c2373423a8ce10f86356c69989bf1a3a10f40568ccd044a2c0c01b8d33168a18c44de8b5716620bcc366820b17a206f44dc85d304c2311c6e684751a3a33840928c1b1b1200944df843d015a0894666846b13760f2412081011356212c05d85470d1e23fc3e18d5b010212dc011884f1afa2efc47080331a7608c41118c1f088209dc6448d9b047e097c25c84af07de065c6e08aff1b560c2c47d811d023e048407f80e9068203140638b6109c619543de806d063a201c16981a70fda197201bca230d72366c6d584c515da086c6a38d49055634ec3fe803681d326f410a80e902da06c40e38dc689d7142427543c3894e332a1c5c865102637ca16cc3d312de1782113c41d0619088e68e82d8803726ec11182270716006c4fc83c28a0703645db43dd937e1f74364429b87ba0a6c48444fb84822f5a27ac1ff14b112ce42989e4894312cc226449799c2125c2508e4516050c1e1648c06855f141c157407f80fe0a82123c307048e2caa055cce11a3a26fc71786371a8e0aac055895289df0b9c4df8241019e2f5c3cd82dd09d90b6627780e105b100ce670803289df34744df8bdf1c820b6667082d882131b9408444ed84f23212271c61f146e0f72029c9b906b62e7c729805288b7066422d41eb86160b9c0f58d1689c3113417f44d78d1e35f2268ccfd1446366a19ec341017e0cf2097c12f0a0102864dc8b0701420c72262cc1f0882273c10384c507dd13361e387f0899728c417382d3057d131667e84b903ed12fe6668906877f0fd40e88cd7077d086620e82188677037c078833a867b26f44c6833c8977370c37c44b99b8639a2258ccd70ed9081e6e58206895f372c4cb42258d820892250ce491369125e3c489b484c336745af42438a120982036c1b700d907d612181f487a30dc41e843db8d0e0f6a247c96d0a41058e0b189bc835b17d40d6402d802e00b223ac413051911ce6e682c30519024643e809088e326fc4188779096a05342ec427d84fa26fa225c9bf12c61e0457e43e1889607560ea8dea812733ec049405598ae015204cc09907c111a603d8a5688b72f34434442f885e00c20fac1f510b108662148218846b06dc11a444d882e2aea0f5c2bf03d6371a0e9c37102ea0b9c6358811018e2a4c0e981eb057d11261c2831c888f107434b444592ea0f7a0a3c1471965110e3ea8b7e887f36b460d427b84f60c72136cb4516ae2cc43424235846a3082083c10705fd0866284821904d910ee2358d6a8193032461144338d1e151c229442d8ab60e7647f85c885db26fc265839c8337066c176441b80fa01ec5d8441980f61f9220acb1d05fd0d3e4dd85e912de0d3c5854409895604c21ffc9bf08d605a21fec8ff0dde34d42a8887908e6203a1cec95b0f7d0af61ce82bc87ef12ac2538ae887db1bb445e43df91a2305a0b4c9bf019e05a217bc8ff05ed0f6e2e585430ae6167a1ebc85715890f464808d34828321e473f401f87a629b200cc019003d041e2b48561020d007e4dd801f028227d4414419d86f206721e7c4a70d0e35f20e5c831039626f4253860510c619d21e3cd7313790ece4dd819501ce2a221d8c9bd032a02f21cbc44505920b021cac069181631ca1b9c4a706e50e162848dd286e71a7c51c4083894e1a1c3868ae10b62020a1aec301140904563188c0507022efc31f87a70f462cc408a43498592363a1a1cc05177e18fc60683ff180a159c37d433d8bf61aa2197cd3b00363512187c3010f9d0c3628485cf08b50bf61c0820a85b71bb452842b381ea289a157c4770cb90936127824d00d509fe1e2847884c30cec40341cd968a2d5c1cb41bd968a267203ac01d090d009603a802504c206f46d689bb039a12a415789bd01ea0f1c1858395091e10d46e4824f049a2d842ef89b90a4e29ac0878d8d04fe1502157c85f13ca12a43bc883111fe36b44dd885f137a03d42288609079209041ba8879062a2a345e38d351372176416d819906910736012883d004a01d45a28631180a0e0407987a7188e37340de8261181a36b460d8c2313761ce46598b571662338431d82c3051a0bf46ad8bd106861c5c47f8dad13761f8c4de80f5188e114430488791a3a34d46e581cc84ff15744e3427d9aca0c72132c24d16c106f60de8125137106f66998ce1168a18c4602838101e61e9c03a8c471b9a303460d8c2313761ce4659863b05860a3417e8025137a0f2470f8d1d08ba08941328d9b17a2090459889b9177e174c322810307da335c0de840b0a0a38a45ab833c84cb225c4de41df9c8621145dc407580ea36b40ef80251079077e03a8025137603b447f845110f234d4697885f1bce1f5c2da41cd980a303460d8c23137603b439c8ce119660dcc4198d27136e380a03ac0750ae626e203ac025107a1d6403a413f867e11c203ac02513760f2430488ff094e09841208a8d0d4601d46ad88310f56344c21a884703ae216c40b871504fa201a03ac025137603b41e486a31b9618c4602838101e6)) (q (ReplayFast.packedGroup 6 0x13e0408a19009e020c013824113a626ec25389b90d0e02b456080ef035d02b66cd804f188a0204041804d004e09044e98c190cd20f041dc87c30c6230141c0883d1b5626e43438d5b1a6626fc68e83cf13f60d7c4788363177e34e431f80af0f4e2b4c0a88dcd08e632cc22e8225138a273c10383ef03ee12e467e8c1f15da29843d8404f8102020c02680270482274c60c866907820ee43e18b450c62301417e8381107a36ac6708d5b1a66013c44b80f502d22d5c68e8d9b07220bcc1d287a715a634e44fd80af02f206445df815118e609b408a80071c0a104c146813c8107009c0408241137a02fc07a8d2901060c5418b8bc7056e0ad40b882c505d20e0c6054083804e074c0404027810226e401b891f122e24ac05689891306129c3b18cd90d0e013c10189bf079e08fc0418315062e009c5b483df1995020e120804f137e0f3c07a80bf19b21a1c0f68941010639fc0bc81910eaa139463940ad804600dc497892b122e247c04089b9048226f405f80f5015a0c5418b830b06022da47158bc713760f9409883df137e134c11f849f163602dc42740ad810226f405f80f5078e09040f6808382d227ec55c8363165d02064dc8037004a020c4dc8037122e24ac05684a7019215cc012868f11fe09040408665009e26fc21a854708d6113c289829a815b00944dc84b7004600dc497891f0d1e23fc12089bd086a213c0568315062e0c2c5e38b6918ee0f9415b8149137e0b4c43184e0815b26e40128037125e24b40118241137a02045a286310606311c09281db0ba62f440de80bb021209846e6877b183636244dd83c90f86151c25b884f166210d46cd8b5701ea24ac48b868f11fe33846ad8d33176616ec4df8d1d07fe047408f8121177e11ac6be83eb089e02b466680ff11c2089458182a1138a34ec1188223183e09dc12f84b9095e0fbc0cb8dc115fe36ac07480c7018a0d045b086550c3e15ac3de40838246020c0644123848226f407a81251376274c3038375062a04740908bc7143605b2005c00b02130ce436740c9804a15cc3478241094e32944dd83c911fe032421a86a301da21e4180851319063104372823f052626fc13782c91d021d2a064c6830be22f4c5714083804a1a0c12084a7009e19ac33284350eb2144c4dd83c906ea03b45be8c41062a042201bc037034e020c637887d137d020e01b8241094e26e43438083107a04cc064804f0592116415f857b0d3e048c4328579144228d44f783d3039e188c21a84f88193032401b89b90d0e04cc253857308b1032668e81a70106090405f80f51a520e0c0648315062e2f1c35d81930ac903260d380bf07062d143188037009a30141c08b3116ae0bcc3d38083112e366c12080f51a5220f46d58ce10f860bf46ad8d3316fa0e3c1c88353177e30641e083a504da032469c8401015e06440bc847502a231cc702813d000d064e17482e1059e0e5209ec45d0fda08940f881e5098a333467a8993043504ce04180371372338431881a7009a30141c082fd0482356c69989bb183609641ba89d301da04cc30487390c0e21e418a8d291b3626fc68e83a500362d5c1e782f315a61e8c23a80d3188a32cc22e8225138a04d62828c1f15da086c3d88d3b0d4e12fa069c19d017e2f1c35d8a7b05c20e0c6054083937200dc0418135137e013c5a54083937200dc041804f0ec5020e01b81a7009a26ec39c8c0518362efc31f8ad3027a09b4702886f061636ac31882fd070209643d184751912366c439802313721a1c3e184a71ab634cc4df8d1d068a253c1e7845d044a27144e78027188a33c40414027862e0c544dd8c8901da06741e480bf032a2f1c1c186bb0aca29ec15c82e1059e1d544478c09181639fc5c8804714020cc41b288e711de336c0e3805d1642034c0fc87e503ce009a09ec037034e26ec07683c919120674439802313721a1c12084a71c4616ec4df83ad074a0e7c067823f13f60d941af80e51a72064c09e855d008e0f5402f880707c6105c0eac5b103a9020e4df8d1d010600cc6668d3b0462088c60f825f15fe12e46e084bb032e0fba0d3c037094e26e43438573034e131c3518672834f00dc4dc85730d0e0904253802511fe069c7048879062a0c5c18086a3137619cc08083c9009e2da44d589bf047e0eda084c025137e11ac21a868311fe129c5e38b6905720b2c5bb8109148a0c7433384f4834f1a0c12084a70be22f4c351867a806f26f401b81a70836345a0d3c9bd006e069c6018469069201f417087e5042909a66cd84c4842b26f40b480bf040203d45d983c708dd069e4dc89bd006e02fc12089bf034e074c18a8317178e1aec2b282e1059e03d4694816f070601a20e9c9bd017e05a40e6c9bd048203d46948669078e0e441e083a51a71069e4de80bf004621cc06781a7062a0c5c1858301071a2f1c5b48e2b129e05ac4dd823f033225bc4a283df0bfe213c6ab41a7937a05a405f824106a60d441b1837901ea0f1c184416986be0caa040c125191226ea01bc9bd048226e401b8d1700f601f43f28081006e01b44dc408196fa04944dd406d9a6626f45e881bd168a2d5c59882f30c621b342e982610416311c6e684131a2e01ec03e87e5177e16843bd8c6f1a3a234c27d82dd095621cc4df894f019e01b45f084b11c26089460287c31ab604944dd8c1b03a6) (ReplayFast.packedGroup 6 0x21cc561403380ca26fc0278033003626e44de868700a20eac50e8879045e06cc026404f809e006c019806500da26fc1178203075621e4026406d8952216c1c280bf040626fc16c822f06a22b0c0f6890106da0de41bd88731ab2008c1ef85251a62201c1e18199026210e45bd83c702e610c40bf8c0b05fe042c16b8325045a2f1a032c241006626e400d8831095228c442d8385009e01b44de8203017e019443c8093078e34a41c180a9006626e400d8831095228c442d8385009e01b44de8203017e019443c80931a520c5c18a83c707060d5466d83631cfe0eb41c983c108de314408a40a9870a24041bc80ff1a6235641e98969063a0e4c09b80e5074a23b4473832c812725bc5a18d3111e22a92032c01b006626e403689bd0482013c05f83511202080c019801b0952216c1c289b9106228c4032838f07a612a442d83850ab61aac4228ba51c4d01b64ff89b1173a399a032c831095228c419e89411685013e01981251371013635584a910b623fc1458c3d0a4900ce4dd804f006626fc3048763137100ce5a28b5705e618c40278c4503b61b3407b8dcd13761ce460d89bd00ca01346028ad319661dec1e480191b36006c69988311372145c56683cf000a159c5078cb100da182468e845d044a00cc67083cf16ae0bcc5698cb315da086c3d88d3b1a8a2c0c1ed8ccc8067102c5df8cd3020600cc69d83c91a6609042288a8d0a0a21e45c88e2f0db6352466680aa80db26f4254898d0eee072a032c04f137a006c25489bb0d4626e43b1871d0c1226fc4ff81d7086a2f240c48092809f013c032801b137602fc4df8e23062a0c5c42d822f07920654036800701d61f94014882905920a62036c0bf1c55019602789bb079226e40368065075a2b6a032c04f003626ec1e489b900da02a447f843510b620c425489bb137228c40ca85731796001c35188b90f4232f40878065143a21e411f40a995d20ec420c845080db006c41884a9146226ec28b8d7d141e02fc1e48873129e2d0c11f8a4d19b60c744dd8195160e0354320404f937601b4012804f1c460c5418b8cc0809f26ec1e480a9009e0eb456d404f809e21e400d89b9137e12a44188a3113760f2411f8b0702220d04074411191fe013c43c89b9137e08fc18b8315003612a442d843502922f1c33640a9809e21e400d89b9137e12a44188a3113760f244a7823f160e02a41a080e8815323fc4dd89b9003626fc0278879129e08fc18583c9095220c45188b0710b627fc21a80e901522b540a485ab0d26218c6be8925174d02a6254885b086a03a40a485730991013e00d89b9137e26ec0278e21095220c451889bb079221cc11f8b0701520d04074c4a910b610d447f86f70c3e1e5c2e140a990e608fc2548831146231ec4a080e51cfe062c6be83cf0d2605cc0cc8d7715aa160459b406d93760f2400d89b901d2013457480bf032a35841e38e0b02fe047408d81110aba02a4023805f00ba04cc30480a3035a0c7c1c1813512a2151c34784a9106235f421d8a31023e2eb4011806d0b0a2bc209acbcf021609cc1f34133817e151c347801b095226fc4188d7d1462283c0998315178d04ce1a98a1d10e63252074c01b137226ec09086091c460c5c18a83c919822e9447f843512a203a4036845f035a10cc02f82a48243151c34784a9137e20c44b18d7d09ce10ec5188a0f024221e418c8e7f100e2c1c47688e70b0a154462a84e30c9e0772090c9bf095220c4518868f1afa283c4b1846b049613b42e5855118aa1844090834109c6180462f41218aa220c4254844d0d1e139c1a889411202039451083cd10ce13c42a0411f817e313c0a08ab6822b2f1c42640ff8d5a25cc29240e9974a0202069c8f310d102de22e8147028902be47984e2806b12a434780dd01be10742e782190a1210a420f84e90afe07e441c882b038e124c5c888e7119a00d4404846d0e8a200c402894315a9020e20e84ea8103008c41b406d804617ca027c10108a100de34e88ff03bd006e00d8c6f137e013c43e89b9009e1a1c2b9801b006e31bc4df84fb05a60904173879b0d4628c40f18cc500da21e409289bb0c0e0eb411f8c8280db26e4120803713a604944dd404f806e006c68b8241137a26e407a807b00fa2a0c3f283c91376049405f8169039900de00d8037052e1d8c4dc4037803613ec1628d17048226f407a807b00fa1f940f6803706f602fc53c819b099900de00d806d1371009e63789bf08d61a3c277401b848200dc6ad8d330c6226e404080270106013434384a7107a30146d583810f86013c43c8315062e0c046cd8b5705e61e9c00d83730d3e02b462284731b9a02bc54786df0592306415f8ad310ca0b2c05b80d31ab208fc17788f50f6e0aa43d989571bc9034e18e83df01ca0f4c172896911da239c2f08b2103c616141f140b79a3e165c4e289cf040e0fbc0fb84b919fa307c576845d196630c43258cdd0c3606ba057c69f06e61a1c4df83cf015e0f7c07282e512d223b44738b2107c61c7c2c286250cf1006e3188081010601346028381009e0c5418b8b5705e61e9c1808d9b10f20bf412089b9004e33846ad8d331376306c547873901da181c56989bf1a3a1e8c69483a5079e104c146801b01a63114659845d044a271409a40af863a23fc6ac40ad848202fc07a8bc7070634a415b81930569)))) (q (q (ReplayFast.packedGroup 6 0x24401389bd094e006c3f18c45168a18c45df863f0d9a02445e886451372174c1308dcd0416104c235868f15c2333439989bd0ae6329405d821d0096306c6ad8b5716620f3c191876301da2384362807f014e307c22080d315ce36ac26889cf0109034e347836506c216544bc8510812326e4347801b13be0dec43e809106aa336c4de83510a8e2e5420d80e910f203d40b589bb192a06644ba840f0902283c317841d09ae070c42740a998de00d64dc868f006a26f452589851316034c4df84e710fa141c34789bf09ce006c3bc80a9106211ac4de853504aa143466382ed07ba23dc53a410181be111a069c035137a263406989b881ff26e400d810914a2172c376822a81a7264430489ba806b26e400d84a910ae0abc06980350036182468a40d3937e009c4b184d7061e047a01ac981125e24b448b80ff0202048407f8917125a24bc4c0810115ce26e400d896d0a8e1a3c06986130952215c157812f0036215c25486131372151c34780df006a044405f8c4e825f283c0848a510aa234d42e586ed01ae29fc5784121937e009c0488b6e8213060400d4101937212dc00d896d0a8e1a3c1b28ab10a5e232c4668417083a283c445864d0382069424681ad0e09034e4978917003625b407a830106c203ac584898f111a034c06380c507a208ec4ec8101161e0912080c3c9137503fe43c892b156e38b401340d18036038428140cd81a22fd4709408d88160232036c24100d902364e78e2f011901b603689bb009226f401581251371023667e8085840e0232036c049137a01b416882b700e601dc3f286a3010a26e42f88aaa810b0b4402489bd09860ada036c06d079201244dc8085062a0c5c12b408d897207dc1f7406d80da27fc02489bd005634ac47f89b90ae61eac35187150af902164de86810982314c1f94071960634cc090406d937e01244de806d07ca01cc03b87e50be201c2036c06d009226f44df898d0c1101b64df8609009201b2038c049137a0f9426186a3155626e202ec85709522d3a024c04900e204944dc40499bc226e403888ff009201e459c85730f56130438a8713103e2a62024c9a7018e26ec024810108a21af43f2404980f22ce44dd804900f205f42934049809226ec4dc805d140626fc4aa87830c4e02140dd405d80e20d0402489b9011a26fc22b88ff09c60172042c0c70642118c5b0890d01090236385807111fe01e4114886509c6375402ec0ff07f501264dd8079009205f4293404985a226ec09a807100f226e425b8341018e031454984070582213417488ff086a01244df8955019a0d840808301025e32fc1e4839b02f6272c04685b7038e06e45b08ce70642017402c813319f607643fe8a76819b01244df895500e226ec03c89b9096e0b4420388ff086a0334592834110e608fc09b8199021235da09bc079080901264dd804916c206dc03c82d115260b04174884d018a031c08083c90fca05ec09b8549057a0d6c0fe83a3187d04d64dd8101189a04d41688079080d04de1a682bd0fe104d62598e33103e1c4c2f987cc824702244e5412182420374091413390b610d425b88ff0c3e33ec0668749041e18e2097c2df06ce060a091cd331a3a26fc576821b065e2daa090cd1d043a2c0c68e89bf15da086c17c87b0807b00f44dc411b91fe2f12084c85b1c6104166d587c3098903fe0828880807b108401e40f793761aac1a540a797c6029c11840af89aa13f2019c01b137e1de4418846b0896258c2aa87c90bb2151c46884ad160e1f1c2a8856f0c2204e451082ff15aa14da013c0f50036002c68a8027137200cc09040278036002c2548857055e26fc41887791a2a03d423586ef11fe10d40b389b90d1e048458b8361060202ba005c01b1b5a2d145e8810904b2306c00d8d150e722cc40de8b57137e1f8c68e800b01e60c4466689a901ee26e45df85d311b60c14133877b043a012c0138be300fe33c42638c46804f322401340f7968a2f4408482590016006c1888ccd1352306c68a8b31037a2d5c4df87e31a3a03cc67089b9177e174c07f830504ce0874581804b191226e42a384350036217c47f89bf12c61f0c68a8d5b0fc634746cd811b1372006c42f8023096e213c07b411b823636ac2628be31a8a0da4120884b024634d46004027825e36ac3e18d5b1b3613144df812f13721a3c00d88730c2612dc01380e51a6a23442e5836501ae0a3c115412f86160dc4573824d02ea07aa08dc01b1a2a03d41858450822b213c52141119372006c157852f083a2452087c9b9060207141d383610e020b2411b8307095614bc129820506b5042e284801b08be11f40974053941e26e4347801b12a221cc0298b9107a209ea081c41d01a6173c2bf40ff8e66159c13340f78046006c30988730dde1a3c15788ff086a020456a874b14fe21b458340eb86023092074c41b10fa158a06ac54712c61b6418c81b113f502de5988b4516ae0fd400d807f087e1c0a013c9bf12c6009a055cce10c76125a054c8310941024e6e680b680db26f42f7890a80670d8418089b911e633140198301075216ec1248361048e2d841a94033937a12d4343898d1a1d006e00d89df1372006c64481251375006e00d803301ea26f425a80ed13761a74077871d1371019634384b5174a2f540d74051847e0f7c18e404f97aa04fc17f404d90f2) (q (ReplayFast.packedGroup 6 0xc5c5e387010036202c11b82c90086205c410808f084e1c4c004802510260b04185804d075603d414282871c3e142c65c87e50daa00a402a83b3026237fc39d8b14811f002c01c8315062e3302041cad50b66321a01cc38b007231bc00580f51582006c4108209011e19841eb8b5901c100e60058009004a05a400d82370592217c07a8bb3158201341d5820101aa33e4468808300362d740058237009a03d456080e307d2008c01c800b01ea32645d94039909e00e409681070539020e507842b0106002c4108209011e198458d40838e020afc33184ab078e238c05d817313721a4c6be88610105038e3e5800a81c3002c07a8ac1046e013400d8a0f01ab2d743e5840c811f006c07a881f0daa26fc5d98209046e0b2414282c081130254044808f01a701a46bc40d181ba0402031c0c5001e004c736406180c601844f3402b80560022064c0c10051030e4de898d02c502964df82cd014900ae024802b137902ee04780950245002e4dc8763107a002c3b189b88153006c5078a510dda2a1c4dc868701fd02664df801b0ef220c407080e304f9024600d89bb12ea169c55a84a700fe215c054842f141e288416d8bd4804f0c04707400b801626f44dc8a63004e26fc4de85730d0e23fc00480250036129c42f833707e6075c42385b50e0e06243958041082902064df801b1c021762013c01b0f3a26ec076802707962b041fe8879021202a405d406f9cfe283c4cf8a8c80b30ea41ae400b937a002c02989bb00b200cc4dc4059937a002c02989bb01da129c02c84510482181c43c83ad00dd00ce4a7801b019e00cc2aa887d0dde25b4109802310e603b44ef8687079e2d0c5a68a0f063a23c40f0854d081a27ec06b83891cee29fc31481d48067006c06786ef12da084c4ef89b910de21cc4a7801b12da129c34383cf168608fc0198b4d141e23c447388ed063a071c3d787b503e630b45194075803602c462e406f886a01ba02cc9bd0016014c30489ba80a7006c42f84a712ea055c1c28b3b06e610c451083df1a621cc438340358036217c37784a70ef218244dd815717d62cec4288483086200d2019c3cf1cbd00b600d878f12da26fc199847f00b200b43ec400b80161d8c4dc402d853e098a013c4ab096a1c02005c00b003625d43778a3c801726fc30489ba801300244df800b0956006c25384a510be26f401380bf02de158c0cc89bb163225d4240840f0c5e15642a982a68013002c25580091805002e01989bd001600b401380c300ea20f2016c00b00661f2c4de400b806626f40168053005a006c24780810015014e01380bf01d500b601989bd005a002401989bd08d20b2400d80f507561c0411b807d057e1f941428398805b009c03a8033137a02fc00483830036217c02989630dde00b44dd8975081e0e1450781cd052221e45584075803600cc4de802710be014c4b186ef12da1df42aa821300ea006c029896d0dde00cc4de877d042621cc05f89630762158c4dc807b09ae39fc3f2894080eb26ec1a78448805b26f407a80bf1ac20ec42b18117023a01ec0168489186d014e03a8033137a1f2c4df400b838a0d8400588ff0592006c377885f086a0abc029408180361bbc61c4075937e00cc4de801b00161e744dd80e707fa23fc37782370796217c02688bd086a26e46f3874b17062d94347837c80a71d2c3718930806700cc0298027001600244dc85730192346a029c033137e10d44dc80d500a501be47f801b1a6a00e403f8d2f10be283c2aa86470ad9014e47f801b007234bc35183588073006c42f80d08067006c00487010cc600cc11b82c900de0abc03f8a0f0036345437780ed077900ce005801b004617bc0df40098952002401c89bd004e080c0048039137a009c00d89bf08d61de441887c90fc2002c47f84b30dde1e744dd8d610d2605344dc8a0f090600cc45f4039803600244df846b12c6112c00588ff09661bbc3418471198e14fc2a285330aa2153c46881ff08a60f8464b80ed00be2f4c0238098806b28842224009806a00244dd800b137200d400d84b30072184c040403987563762004c01b0f3a0c2c00440359372264459986091375002e01c89bd01ea006c01a84ab001612a401a400b8e02002c1fb8d14806b00e44de8053006a01d401a8c6e80eb0244005403580a611ac4dc868f007226f400d88310ef2053401a8027061e258c256811e806b014c4dc801b006a01d402e405393721a3c01c89bd01ea006c4df83ab0a8e034c3808df308d2043c11b83cb00fa219461b87e51a2a0abc2e2810300a5034e069801b10ae26e434780dd01be21a4521810b083a0d042ba869b0d6216ac2d78a210d2e1c6c5518a6e81a7006c42b82af1a2a26fc01c89bd01ea006c11b83cb009a23541fe8108807300e44df887d004e00d425389b90ae61aba01ccc6f007212d40544039937212d401a8039137e001401385730d5d00e64dc8683006a08dc06989b90d0600d400d8879061601fc68a815f0ae603b401c8a0f0bda0f2c07f40d392fe2ea456140bb8036129c6f98865055d02a600d86a307ad02160cc8347137501fe00d84a7182900d600d80a9137e01fc3f08035012226e401389bd0ae611ac34784a715c61194283847715960abc26582ad10761fdc193860d0c1e0bc412885cd164607d203fc01b1a2a00d405489bf1a3a) (ReplayFast.packedGroup 6 0xa4016800f002202b2019c7e5186e0d441d2839f06f2014433181cc805b090400d802d017e03d4014800700ea26e40198879156d00ce01980f500522b0418a8317198100ce02a80f50052009c05f84a9005a006c0028c4f01ca00cc03e87e51c3639fc6be869300c101d6033806906160c5418b8bc71372014c1d582c915020a14160406f81ca21e455b4053817e12a42af8d7d00361de4418805300361bbc07a8029004e02fc22280e50d4e26ec1c1836519b629ec047837902fe05e404540538066020402989ba80d3006c05f80670dde1de4418885715820e3c70d8b5d00aa0f4c0a585d9141e154446440678dde1de4418885710f2240c026838f1c362d741e9814b117a1764425889280c3145c04281728067006c3bc88310abe158c6be89bb067609f2016c02901ea26fc11b83ab05922a0461b807d05820a1400d4029800e006c4398029005a1e4c0208b87137e071c164823c805b00a403d8321002a0034003802d137603f44dc8a71006602cc20b8b3e806700a41908015001a01ec01689bb01fa26e453880bf10e60bfc65c85570df900b6014807b06420054006801b12da02fc07a8481026200cc014807b01ea02fc098802c806715a417f85590c5a0b5407e402d803610c45044029805a26fc067801b005212044b680bf01ea1bbc42f87d90066120c58c8409070900ce00d896d10e600ca016c01b005212044b680bf10e603d411b83ab05920184016841b090d00b601186ef10be0e1403380b10f1e1f643e5829f088a120c01688bb05fe0c9437f8bc7026228d2033c01b059208dc07a8c35057e1f941428bb280c312ac2548700808b319c00d403384060f7a014c0f513760fdc00d896d0dde322401989b90a2e00a44df894f019e084c6be811e8067006c0038e328053121c03e80a2803b0d042b989a6800f090400e8045000e00a4185836f06a100a60228007013e027404d8097003a00a44df800b01ea006c075806100d229744f0835119b621e418a89b9178e03946b6816b079e2b3438386ef00a61ca4019406181d6002c004801b004a0ed4175837713760d4466d89750902156c43c8315062e26e45fd8bc701ca201c3a382b4808b0074004804506be00741b58354808b0e0c0124007803a002c0048045000e0094030806700de05e46058c5103d101be07a8177031e31440f4806e80cf01d400d89bb12ea001c55a806100120094022801d001603d443c830b010e314403384a700fe169c2fb865b0eaa02a2043c2b7058202441718c0b02d901d60038061001200940228e4d003a00240128c7b003626ec4ba8ab5001603d4628871b0466019a030c00700120094022801d0036002c07a8663041201840b98075059e0b144598acf137501d60048007004a08245eb406f93961fc4556406182f2302c62883f8800f011400e800b01ea006c0038061003a00a44df800b01ea0c2c18a8317178e01bc0058315062e2f1c022817918163144426406f94f605b402989ba80c30e441d280510cc608240e64051801603d4028817918163144426405182ee06444e48068806701bc4dd4007808a007401489bf0016001c1858315062e2f1c01989bb014205e46058c511099001e01489bf129e011400e800b01ea006c028802310be01840038075056a0adc04382cf01a5018600580f5003a01141e38c5100c2011400580f5003a0f1c6288209057e0b8469c87f118162ab2030c16d05820b846054051934a29e41e387f118a20b8c15f82090581011602289bb001603d4694800b1372006c4ba801d005226fc07a88730efa253c030830106160c5418b8bc71ada04c4256805108562822050c00b01ea0c2c18a8317178e014c0b6406181ea07b2022c009073e007401489bf001603d400d83bb028602844a7839911f621cc3be8301062a0c5c5e38d6d095a00cc012806102da04a403f835718fa32540224061937e006c3be84ad0aaa1a4c4dc80611372034468b406184fa018448a40338ac600cc4dc40a1801603d41cf83bb0725023e1d6888507260f4c148408b937e35b463e8b910522071c1e98bf901150116507800b01ea006c38d835507a217640228911021101864a08b7510f20f4202ac0d9013101164df85d904fa0eb470d86e7003f007c1c9404384fe034201cc01b14860f14068401d803a002400580bf004a345c00d8029137e0d0400580bf1372002401280c5018e122400e8d6d104228c4395873f0e7a187c1138706803b002c06280c70912006c03d87e5003a0f4c4b68668803b00a44df8009001626e405f8d1d004a00746ad804300721074395830c8087002400589b9017e009400e84fa8073002c4dc84ab05a628c400d87e30012301405f85d3168a03cc5df8bd10c8a088431883810f4e0434105841316ae2cc41fa877b004a056c0e884b1019a012c07a80c5018e122403d87e51c36234c1a087c30072002c4dc80bf024900e64dd8c1b0e7200e41df8873120635140138dab014e09a201cc9b9003600e407883d11ca6028201cc31d02120bec11f40298016002407a801b046e0f2c16483ab009a00a406280c7017e26e40128039003a12ac03d8bc702ba058415f87e5046a27cc0db81b5008a219437882af14a233e44688a0f100e000c5ac865d06361aac02f8061142d00e60058009005202fc01282c9080d00a60058039062a))) (q (q (ReplayFast.packedGroup 6 0x3e442d8029070e07bc4fd4029937e18244dd8499059a1a7c38683ab00ae098c14f80a5038e2dcc2798669002221e415188ef07e226c410b895d14aa0bfc18e81a9093500965608e11062a0c5c1388aa9058100862a1858317d9007e06d89d6803b1af4194401b859a01cc01d89ed05060b0200bc0770191002e001800a802b0eb41d58a3b03560c4a004c315062e1f94630831f13621092003c8ff086a1a8c5238a748007000c03c862b0012001c21580df01ba000c40484cf094e269c1a08868800f26e40018079000e00260cc86a30939001e0018c430012001c001801d002e001c4df80150482002400180f5160e172c00d89bf106212a400f89bf106212a41d6894f1c42229c1c9860710f20f4c4dd8b0f0f8216a4057401f84f213546894017802e007c18e8551086a0e7200fc9bf1062090450780f501e2007c07a801a803f1f2413c826b075a253c00f8e208037275440b87850f022c7417f8a210aae0bda00bc4dd09be1672004c507000609040048015800601e4315400996ee12a468840078006012407a817d00f208dc3f782cd024e0d5c15d8435000e000c50188ff086a01e411b82cd05761f2c02686e51ab2379c6ba852b0e9626ec4b3826f1a1224441494007800e068425488e4800f283c583831d0aa222da001c01b001203d400a8025000e26fc11b83cb008a013400b89b90052000c5078021005a0d0438d810914a234d43768082805b001c4df87cb0042006c00a8007137e011400b8003137208dc02680f5079604242a885cb086a171a010c003001200544dc801b000e26fc0128045002e08dc02680f507961aac4dd88d5021216941e88d350a8616bc1bf83651ca6018c18a8cc08007001c4df80291372002400a8025008a006c07a83cb05920eac11b80030a1201fc21482271162290c6f6803100be06644dd8239017a23543f2802115aa24ec2d583ec804321a43498173018a2d845c081b7039200fc010812a805312ac2548700802f141c23b82af0e8e12ac38040079372001c03d84ab0036198c00b80cf129e00a407a802d148635f401981990d621a6c3498691038e05cc5b081b703722cd427b8b908067001c03e807b0956006c3318009002a009407a8a431afa06643498173018a1e52016c033000e01f403d87e50036005c4b6802900120054012802d006a03c40844035941e0c741e885431612394c42440338012005401280070956005c067894f0036141c23b84670fc20abc3a3804518da13ea003c01b0012005401280070a0e11dc3a38d16800f26e4003801b0082005407a803500660d042b8866d022900d60048015000e2c7400b801b12da00a40208025141e00b408483d10aa234d42a18c9506aa163406b80c70fca0c84578892f00ba345a019c45b08f100b600b8009002a0094185825b17e62d0a00bc009002a009407a80171a3a2b0418a83171981005e00a8009004a005c019802900361f8c0048015004a234c5e88c0516ae152c5988b4505e61b343d3807d00f6056c01687e5058637341a189b9177e1dec2e981d10962384c02580a7006a0f4472980e4806b01ec0168d9b137201f43f28029003603d401c80c50912386c11f8807006a04146ad8747090211444dd403980f600b46cd89b900fa1f9425580290036002400a802501ea1c6c63d81051ab6016c42b8e1b047e110c70e4017890e00a40048015004a006c01e8013002e031418b806b13720f4401c403d8052006c00a8009004a00f446883d10aa22c244dc80e50a86172c1b2856f15ce23fc106403d80a200a40048015004a03d40638341137212240138d6d00860eb411f803d1a2d010e07a8d6d000e005458e80290036010400480250726229c61b83d306420bfc2ab8bfb1a2e1de4021827c80a326e401cc009002a009438d8029003603d402884a910621de402a80390bb204241d683d315b5014600480151a2e009201ec01b0ef2010c24240338052001c00d8041001200540128bd101ea014c06280c7068226e40288489163a333401386db0d4e23bc01980f500360eac1e582b3008a30dc12e807b0a1611a4403805f09521972019c03305fe084429e83ad109200f461b8a0f00f6026468b40538012005401280f500a62b0418a83171981014e00a8bd100c20c5418b8bc700a63334028406181d600a4003801b0082002400a802517a203d41a8894113720f4458e8051199a1b6c420803315aa0bfc29e83d9080600f4287827c80a703ac0148007003601044dc8b1d0abe23bc21186a70a5e00cc37a4051801226e42e98bbf180a006c05b8739074100ce251846100361dfc36d88410d122b1c3c84029803603d4014402d81ea009c13280ea805321cc43c8dad08a226ea00ac02d006600a400a8013015900d61858c8c806700b4127807b0026003401480bf01ea014405f80f5095200cc014802d049e01ec00a8013000e006c0338069061600d442f897502620f7c05c833b163500d64dd8e2b137200d40294051937e0eac164820115020e5c5c08383011100ce07a8029005a093c013807b002a004c00680bf003600cc254885700a213640b589bb137206642408c4f09fe0184037824280c3006c016807b0026003412789bf07560b241cb8275170101460168015002621f466089be806700b403d8d16805b006c014802d048203d405f83830066) (ReplayFast.packedGroup 5 0x5444dd8c191a8e1f0c5698597196600a2003c241004e26e400189bd024a26ec228860706ea182443c8315075a2cb44df823f000d005600b8003137a2f4c168824108a2373c1c789bb07a61a8c21a855b0eb223fc2168a8b002a0adc15f84c310ca054c0d08155118a389a00bc2d1000626f418a83171552159400a811b0d4610d414089b88027000c3b189b8801b002c006801300e6122a00ac015137619444de80090952263400b89b9137a1a8c2bc4017802a26ec64480090ca226f44c684a9137224dc30289350c0633ec168885b0e5e005c3d48827105e26f40028603126a18144dd83c901da0064011886f0b6229c459f843113ee00bc24a86a5172e16440e38a5b107e07ea00bc2410d7a26fc05280a3038e0c7c5d04015801226e400184990bf6030a004c0090932090400a80b513fe26fc052801b0da500564dc800300c900264dd83c90042090400a802b0cd20c5418b8e7505d20b8443c89b9107a33646028bbf075e0e045ab81190f4e216c6998dab030e12a4076801d0d7a2a3c69480170182275c4df8d1d070610dc4ff89f913963024004851f14ca06140238c1b1abe032c02f801f0346145428040299a3a1a7c6028bbf075e0e045ab81190f4e37346998b03043a01c40468d3b1a8a0da410f8d56804b26fc0cf8ac08043061c1208021137603b400e83c9033a0dd40088077018239d41638383050e36f200fc02b093200146708ccd0e72000c6228c050c7e2b4c6598b031b9a0ac439980ab0f86366c00f809319b62bb40728335011900864298241093200840128315062e1f9473a8aa9050e00ea012c2410cd20f24120849910a6008401289bf095227fc3bc89750dde214c5ed813b08622144240869f09062f5431940258cd22f941448158804305944eb4015848212644dc80150042005440d8241000626e402c8cc5137603bc0b140218e1a006c4df87850db60cfc5108e608037206c00184a913720b341d580570c12006c4dd89b10d3e058c19f845513de098c61b827100ee22a200ac9df002a03b44dd8499137226c401288ef13fe03ec077882d000a1c2c12084a910ba1c3442d869f14aa1cbc17f804f141e261423d8a1505ea1c9424a843713ae2afc3f283d3151618cc516893b116a16440f140159372126401280050e16090466288ef0052009466289b913fe12644d8802d0db626e447789ff105a1c2c00183ad002a32042a1802109221c94386869f0b1e2f540a7402d8e1a09041c88317062a126417f8321186e39d44eb8865086e1092014c9bb0792274c3038a8d10f200540c68e7e804b09044df82cd0756015c13180250482029438584a91372)) (q (ReplayFast.packedGroup 3 0x269400980ed1b7226ec00089b9136210d4212401f800e12f4218831f0016002400687e50036269400980ed0c9226ec34f8b7b003e15ec4dc401f8016136c0f1401d84ae002a009c01d0015001e24c800a800b004c0038005062a0c5c12b4005800e26e40128003137a00145e98758803b004c003401b80260092004c013001100660098374802f004c55f40158026274a003c01500da30145df83af0702061c6668ce105a2000c62289bd0482009c6cd80070012003415b82bf16ae130c03b81190fca1e9c2398ac1071e27ec1af8365012a34745df8b57023221946028003188a26f441e828505c200741388dab1a66) (ReplayFast.packedGroup 2 0x41208019002a0c5400e800101da004a000c9bb0016156c1208003137a001c004800501de005c6dc83d3000203dc54387588013002c1688241000626f400780110226007401b4007803e002c004800705a2003412087db056e219403b87e50036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a00000800000008000a000000004080800088024000020100040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a00000800000008000a000000004080800088024000020100040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a00000800000008000a000000004080800088024000020100040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 44, 53, 74, 77, 87, 91, 107, 115, 122, 157, 159, 175, 207, 229, 231, 234] 0x4a00000800000008000a000000004080800088024000020100040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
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
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
