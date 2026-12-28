import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ce33c648c7)) (.fork (leaf 0x101163) (leaf 0x120810))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1922a444809) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xba16c0e81b)) (.fork (leaf 0x1762dc598a3) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1c2344678cd)) (.fork (leaf 0xee1cc31833) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1622b45288d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1be33c4f85f)) (.fork (leaf 0x16e27c4c897) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1ba354668c5)) (leaf 0x1f62ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1da3446688d)) (.fork (leaf 0xe21b43584d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c23746d8d5)) (.fork (leaf 0x12223c46889) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xde1ac33863)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e635c69893)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x102145) (leaf 0x87)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13a844))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xb8d6a236)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b234464889)) (.fork (leaf 0x1ce1dc37867) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1de39c6786f)) (.fork (leaf 0x1c629451883) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ba36c6585b)) (.fork (leaf 0x15a2744680d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x720dc1a833)) (.fork (leaf 0x17a2d452895) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ea1d439835) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2023f47d8bd)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1da394718c5)) (.fork (leaf 0x1b22844c889) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xb0d5a2b2)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1a233c4784f)) (.fork (leaf 0xfe1bc35867) (leaf 0x12681c))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1d22e454889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1a62cc49883) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x14227c4e89b)) (leaf 0x17e2f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x2022043c871) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x12222408809)) (.fork (leaf 0x1e22c457891) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x11e80c)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1181c7)) (.fork (leaf 0xea1b432845) (leaf 0x121892))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1da3946686d)) (.fork (leaf 0x1422744c821) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23646a8c9)) (.fork (leaf 0x19a2444688b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x15a29416825)) (.fork (leaf 0x1762cc49833) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1c2344668c9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17a2b45288d) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ce394718c3)) (.fork (leaf 0x13225c4a889) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1b235c6a8d3)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xda1942682d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1622a453889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1a228448889) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1da3345688d)) (.fork (leaf 0x1722dc5a839) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b235462895)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2402803004003004)) (.fork (leaf 0x1622bc56891) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ee39c71867)) (.fork (leaf 0x1422744a88d) (leaf 0x13b846))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xbdd742e6)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 89 [93, 73, 25] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 3 7 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b63346588b)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1b634c6585b)) (.fork (leaf 0x15e27c4788b) (leaf 0x107607262))) (.fork (.fork (leaf 0xe214427849) (leaf 0xde19c27847)) (.fork (leaf 0x16e2cc53897) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b635469853)) (.fork (leaf 0xee1cc33857) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023fc60881)) (.fork (leaf 0x15e2ac4782f) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1da39452865)) (.fork (leaf 0x1762744d88b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x10215d) (leaf 0xb4d62234)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021c43786d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1762bc558a3) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16a2744c895) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1ee39c5b8a7)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ee3646b857)) (.fork (leaf 0x14624c41803) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xba14426845) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16e2d459893) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d239c72869)) (.fork (leaf 0x17e2844f897) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x11f80e)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 1 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ca19431825) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1c22844f89d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f23646b899)) (.fork (leaf 0x19623445883) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1422741081d)) (.fork (leaf 0x1e62dc598a3) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1a233c64851)) (.fork (leaf 0x1e61cc31833) (leaf 0x128820))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2023846c8a1)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1de39c678c7)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xda1ac3282d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x14224446889) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x2023f44087d)) (.fork (leaf 0x1822e45b8b5) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x6a054)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x13a26c4a81d) (leaf 0x125643484))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xbbd702de)) (leaf 0x17e2dc5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x19e334658c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f637c6d89b)) (.fork (leaf 0x15e2444788b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1722dc1c837)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ae35469853)) (.fork (leaf 0xf21dc39837) (leaf 0xeadce252))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1de2fc588af) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1da3a472865)) (.fork (leaf 0x17627c4e89b) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xb2d5e2ba)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x19e32c4784f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x15e2b45588b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1aa2644a893) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1da394568a5)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be3646b857)) (.fork (leaf 0x20220438841) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb212422809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622b454831) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12d653278))) (.fork (.fork (leaf 0xd619431823) (leaf 0xc357f2fc)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 0 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 5 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d232463889)) (.fork (leaf 0x1ca19422825) (leaf 0xced96242))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e23bc678af)) (.fork (leaf 0x1822844e821) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b23544c859)) (.fork (leaf 0x15a2744888d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xda1ac1682b)) (.fork (leaf 0x16a2cc4a835) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c234466851)) (.fork (leaf 0xf21d439865) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1e6394718a3)) (.fork (leaf 0x1422644a889) (leaf 0x1378be))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1f63cc6d8d3)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a233c6388f)) (.fork (leaf 0x10616d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1722a452889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ba3546689d)) (.fork (leaf 0x13625449883) (leaf 0x10e615266))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x17a2d44e895)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x2022043f879) (leaf 0x12d82a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x11620c05803)) (.fork (leaf 0x1e22c4578a9) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ee39c53867)) (.fork (leaf 0x17a2744a88d) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xbfd782ee)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 4 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x19a32c6288d)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f63d479873)) (.fork (leaf 0x1ca2b452825) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f636c6585b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b635c698c3)) (.fork (leaf 0xfe1dc33837) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x20238460881)) (.fork (leaf 0x15e29c4782f) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x17627c4d893) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x10915d) (leaf 0xb6d66234)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xee1d439863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1aa2744a815) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x17a2ec5a8b3)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ae31c4b857)) (.fork (leaf 0x15224444809) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xbe15c0f817)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1d239c64869)) (.fork (leaf 0x1be2844f81f) (leaf 0x13e84c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xc758723e)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 4 (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 6 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ae33c638c3)) (.fork (leaf 0x10c163) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1e23b4728cd)) (.fork (leaf 0x14227c4e891) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b235c6a859)) (.fork (leaf 0x13623445883) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1a233c66891)) (.fork (leaf 0xe618c29833) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1622b45282d) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023846f8d1)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x115623444))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x1ea3946a8c5)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1da3344684d)) (.fork (leaf 0xfa1b435865) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x16224447889) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x2023c440871)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e636c69893)) (.fork (leaf 0x1021e43a859) (leaf 0xf15db256))) (.fork (.fork (leaf 0x105145) (leaf 0x5b036)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x124e42274))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xb9d6c236)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(filled h 26 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 2 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1d236464889)) (.fork (leaf 0x1ce1bc33827) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1fe3bc678af)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1be36c6985b)) (.fork (leaf 0x19a2b44680d) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xee1cc1b833)) (.fork (leaf 0x16a2944a835) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfa1d432835) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1622bc5582f) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1da3a4728c5)) (.fork (leaf 0x13e2744d893) (leaf 0x138840))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xb1d5c2b6)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x19e32c6384f)) (.fork (leaf 0xde1ac3382f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x13a2644a893) (leaf 0x110619430))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x17e2ec4f89b)) (leaf 0x17a2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x2022043c841) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x15222414809)) (.fork (leaf 0x1e22c457831) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xc2d7e23c)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 0 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 5 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1a232463889)) (.fork (leaf 0xda19422825) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1c22844e891) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1f23646a899)) (.fork (leaf 0x19a2744688b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x7e0dc17827)) (.fork (leaf 0x16a2cc52895) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1a233464851)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ce39471863)) (.fork (leaf 0x1722644b889) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1ea3cc6a8d3)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a233c6584f)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1d22a453889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c23746689d)) (.fork (leaf 0x340580a012223846010) (leaf 0x10de14266))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1be33c4f88f)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021fc3783f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc56831) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1422744a81d) (leaf 0x128649276))) (.fork (.fork (leaf 0x10aa13) (leaf 0x11d88a)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 4 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b633c6588b)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1f636c6985b)) (.fork (leaf 0x13e23c4580f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ee2dc59837) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e635469893)) (.fork (leaf 0xee1cc2b837) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xca12422843) (leaf 0x2023e478881)) (.fork (leaf 0x17e2bc5388f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x10615d) (leaf 0xb5d64234)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1021c436851) (leaf 0x12789e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762bc5582b) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1be36c6789f)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x17a2ec568ab)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ae34c63897)) (.fork (leaf 0x18628c41803) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x13a2540e815)) (.fork (leaf 0x1762d4598a3) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14227c4781f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xc658523e)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 1 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 6 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ce33c63847)) (.fork (leaf 0xda1a432825) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1822844e899) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c23646a899)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x130830))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x7a0d416825)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e234467891)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1da2c45688d) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1a233c668cb)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1b43582d) (leaf 0x12589a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1e638c69873)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1a224446889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1722dc5a899) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ea35469895)) (.fork (leaf 0x104a07) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2102202402803004)) (.fork (leaf 0x1622bc568a9) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x17a2744d81d) (leaf 0x126645274))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xbcd722e2)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 3 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x19e3346588b)) (.fork (leaf 0xde1b43582b) (leaf 0x123816))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be36c4d85b)) (.fork (leaf 0x19e27c4888f) (leaf 0x106605262))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xda19426845)) (.fork (leaf 0x1722dc53897) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfe1dc39857) (leaf 0x12a824))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023fc78881)) (.fork (leaf 0x1de2c45782f) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d239462865)) (.fork (leaf 0x1762744d893) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x11a804)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x19e31c4784f)) (.fork (leaf 0x1de1bc3584f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1762b45588b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1aa2744a893) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x17e2dc578a7)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b235c63857)) (.fork (leaf 0x14622c41803) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd216424809) (leaf 0xda1341680d)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c728c9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe619431823) (leaf 0xc4581300)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 5 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b232462889)) (.fork (leaf 0x1ce1dc33863) (leaf 0x122814))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1fe3bc738af)) (.fork (leaf 0x14e29451883) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1ba36c6985b)) (.fork (leaf 0x19a2b44888d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1622b41882d)) (.fork (leaf 0x1722d452835) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e234466851)) (.fork (leaf 0xfa1d439835) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b22644a889) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1ea3cc728e3)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1be3446784f)) (.fork (leaf 0xe21bc3584f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1722c454889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16625c49883) (leaf 0x134838))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x1ea3545a895)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x2022043e879) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x14620c11803)) (.fork (leaf 0x1822c457891) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x17a2744a81d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xc0d7a2f2)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 4 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1da3346588d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x124818))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f636c4d85b)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xda1ac32863)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b635c69893)) (.fork (leaf 0xee19c2b837) (leaf 0x12b826))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x85)) (.fork (leaf 0x1de2bc4782f) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x17627c4d88b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xb7d68236)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1e61d439863) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1da2b45588d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16e2644b893) (leaf 0x114621440))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1ee3cc5b8b3)) (leaf 0x1f62ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c23646b8d5)) (.fork (leaf 0x15226444809) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xee15c1b817)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xc7d8830e)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(prev h 6 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ce35c648c7)) (.fork (leaf 0x10a163) (leaf 0x120890))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1f23a4728a9)) (.fork (leaf 0x14227c4e899) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b235c6a899)) (.fork (leaf 0x11e23445883) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xda17426845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762dc59893) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1e2344678cd)) (.fork (leaf 0x1e61dc39863) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1da2c4568a5) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023846f8d9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1da394668c5)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da3746688d)) (.fork (leaf 0xe21b43582d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c23746d8cd)) (.fork (leaf 0x14224447889) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xee1cc33863)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e636c698c3)) (.fork (leaf 0x106a0b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x103145) (leaf 0x5602c)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xb956b236)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(filled h 21 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 2 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d234464889)) (.fork (leaf 0x1ce1bc33847) (leaf 0xd159b244))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1de39c5786f)) (.fork (leaf 0x16629c51883) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1f63746d85b)) (.fork (leaf 0x19a2744680d) (leaf 0x131832))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xea1cc1a833)) (.fork (leaf 0x17a2d44a835) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21d432835) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622bc558a7) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1b22e44c889) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb155b2b4)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x19e32c6388f)) (.fork (leaf 0xde1ac3384f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x110619268))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x17a2ec4e89b)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1be3646b8c7)) (.fork (leaf 0x2022043c861) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc48831) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x11e88c)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x19231c62889)) (.fork (leaf 0x1ca1d436865) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1da3945686d)) (.fork (leaf 0x1822844e891) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b235464859)) (.fork (leaf 0x15a2744688b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xea1941a825)) (.fork (leaf 0x17a2d459835) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e2344668c9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1da2b45282d) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ce394718a3)) (.fork (leaf 0x1422644b889) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1ba36c6a8d3)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfa1b42682d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1722a453889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c23746a89d)) (.fork (leaf 0x1a22c448889) (leaf 0x10d613424))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x17e2bc4f88f)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ea3646a895)) (.fork (leaf 0x1021fc3b86f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x640a813024043084)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x17a2844e895) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x11d80a)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1b633c658c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f636c6989b)) (.fork (leaf 0x19e27c4788b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xee19c2b847)) (.fork (leaf 0x16e2cc4b837) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e6354698c3)) (.fork (leaf 0xee1cc33837) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023f478881)) (.fork (leaf 0x1de2bc5582f) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ca31452865)) (.fork (leaf 0x1b62744d88b) (leaf 0x139842))) (.fork (.fork (leaf 0x10315d) (leaf 0xb5563234)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021c437831) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1762bc5588b) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1aa2744c895) (leaf 0x13583a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1622bc568ab)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1b235c4b857)) (.fork (leaf 0x18624c41803) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xda14426845) (leaf 0x7a0d40e815)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1be2844f88f) (leaf 0x13065927a))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x11f88e)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(bitC h 45 0 1 (by decide)),(inc h 1 4 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ce35c678c7)) (.fork (leaf 0xea1b434865) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14227c4e821) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19623c45883) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x14227c1081f)) (.fork (leaf 0x1e62dc59893) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1c234467891)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17a2c45682d) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x202384688a1)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1ee39c6b8c7)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfa1b43584d) (leaf 0x12581a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x16224446889) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1aa34c62895)) (.fork (leaf 0x102a03) (leaf 0x12c828))) (.fork (.fork (leaf 0xae12423843) (leaf 0x79072)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1ee3a473867)) (.fork (leaf 0x13a26c4681d) (leaf 0x125e44274))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xbc5712e0)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b633c668cb)) (.fork (leaf 0xde1b435863) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023c4768d1)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1f637c6d85b)) (.fork (leaf 0x15e27c4888f) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x20230440841)) (.fork (leaf 0x1722dc59897) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21dc2b837) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x2023fc7e881)) (.fork (leaf 0x17e2c45782f) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xb355f2bc)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1be33c6384f)) (.fork (leaf 0xde1ac2782f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1762b4558a3) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c237c6789f)) (.fork (leaf 0x16a2744a893) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1ea3945a8a5)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b235c63897)) (.fork (leaf 0x12622c41803) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x13a2340e80d)) (.fork (leaf 0x1622b448831) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe619431843) (leaf 0xc3d802fe)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 0 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 5 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a232462889)) (.fork (leaf 0x1ce1bc33863) (leaf 0xcf597242))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1c22844e821) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1be3746d85b)) (.fork (leaf 0x19a2744888d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xde1ac1782b)) (.fork (leaf 0x17a2e45a835) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e234466891)) (.fork (leaf 0xf21d439835) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e639c718c3)) (.fork (leaf 0x1722644a889) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1d239c728e3)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a233c6384f)) (.fork (leaf 0xe21bc35867) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1d22a452889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ba3546685d)) (.fork (leaf 0x16625449883) (leaf 0x10e615428))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1ba3544e895)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x2022043f841) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x12620c09803)) (.fork (leaf 0x1622bc54831) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x13a2544681d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xc05792f0)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 4 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x1ba3346588d)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19e2bc4780f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x20238440861)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfe1dc2b837) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x5)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1b627c4d893) (leaf 0x12263d272))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x11b806)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1da2f4568ab) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1be35c6789f)) (.fork (leaf 0x13e2644b893) (leaf 0x11462126a))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x17e2ec5b8b3)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19224444809) (leaf 0x12f82e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762d459833) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1d239c54869)) (.fork (leaf 0x13e25c4781f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xc758730c)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 6 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ca1d432863) (leaf 0xca58d240))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1822844f89d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1c23646b899)) (.fork (leaf 0x15623445883) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762dc59833) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1a233c66851)) (.fork (leaf 0x1e61cc31853) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17a2c45688d) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023846c8d1)) (.fork (leaf 0x16e27c4b893) (leaf 0x13683c))) (.fork (.fork (leaf 0x104159) (leaf 0x1be35c678c7)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xda1ac3284d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1a224447889) (leaf 0x133836))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x2023e440879)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ba354698c5)) (.fork (leaf 0x1021e434839) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x109145) (leaf 0x6704e)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1422744d895) (leaf 0x125643274))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xba56d236)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(filled h 38 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 2 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ce19c23827) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023c4778d1)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1be36c6585b)) (.fork (leaf 0x13e2444788b) (leaf 0x105603262))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1722d41c835)) (.fork (leaf 0x1ea2d452835) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ae35469893)) (.fork (leaf 0xf21dc39857) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1da3a4728a5)) (.fork (leaf 0x13e2744d88b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xb255d2b8)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1de33c6584f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1762bc568ab) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x16a2644a893) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1f636c5d89b)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be3646b897)) (.fork (leaf 0x20220438861) (leaf 0x12e82c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x19222424809)) (.fork (leaf 0x1822c4568a9) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd619431843) (leaf 0xc357f23c)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 5 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b232463889)) (.fork (leaf 0x1ca1b432845) (leaf 0xce595242))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e23bc738af)) (.fork (leaf 0x14227448821) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1f23646a859)) (.fork (leaf 0x19a2b44688b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x620bc1682b)) (.fork (leaf 0x16a2cc52835) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1c234466891)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1e6394718c3)) (.fork (leaf 0x1b22644b889) (leaf 0x13783e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1be344678c7)) (.fork (leaf 0x10216d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1622a452889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x12e25449883) (leaf 0x10de14426))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x1de33c5788f)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822c4578a9) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ee39c638a7)) (.fork (leaf 0x17a2844e81d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xbf57723a)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 4 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ba334658c5)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1b634c4d85b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xbe16c2b853)) (.fork (leaf 0x16e29c4b837) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e635469853)) (.fork (leaf 0x1ee1dc39837) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023c460881)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1762744d81b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x10815d) (leaf 0xb6565234)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1622b4558a5) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x17e2ec578ab)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ae34c63857)) (.fork (leaf 0x13224444809) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762d459893) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1f23a4738a9)) (.fork (leaf 0x17e2844f81f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xc6d8623e)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 1 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 6 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1ca1b434865) (leaf 0x121812))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1da394668ad)) (.fork (leaf 0x1c22844e899) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c23646a859)) (.fork (leaf 0x13a2444688b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xda19416825)) (.fork (leaf 0x1e62ec59893) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1a233c48851)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1622b44682d) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1e639c728e3)) (.fork (leaf 0x117197) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1be36c678cb)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xda1ac2682d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1e634c59873)) (.fork (leaf 0x15229c52889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ba36c6685d)) (.fork (leaf 0x16228448889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ba3646a895)) (.fork (leaf 0x1021f43a85d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x610a212422843084)) (.fork (leaf 0x1822c4578ad) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x10b131) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1ba2744d81d) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xbd5732e4)) (leaf 0x2023045e8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 5 (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 3 6 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1b6334658c3)) (.fork (leaf 0xde1ac3182b) (leaf 0x123896))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1f636c698cb)) (.fork (leaf 0x19e2bc4888f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbe15c27847)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b635469893)) (.fork (leaf 0xfe1dc39837) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023fc70881)) (.fork (leaf 0x15e2ac5382f) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d239452865)) (.fork (leaf 0x1b62744d893) (leaf 0x11f637270))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xb4561234)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1be33c4784f)) (.fork (leaf 0x108a0f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1762b45582b) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1de39c578a7)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ee3646b897)) (.fork (leaf 0x18622c41803) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16e2d4598a3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1d239c728a9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xc4d82302)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 1 2 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 5 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d232462889)) (.fork (leaf 0x1ce19c31827) (leaf 0x122894))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1de39c678af)) (.fork (leaf 0x16629451883) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1f63746d8cb)) (.fork (leaf 0x19a2b44e88d) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ea2e45a835) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1a233448851)) (.fork (leaf 0xea1cc32835) (leaf 0x129822))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1722844c889) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ee3cc738e3)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1de3446784f)) (.fork (leaf 0xe21bc3582f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1d22c454889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fa3746689d)) (.fork (leaf 0x1a625c49883) (leaf 0x1348b8))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x1ee35c5b897)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x2022043e841) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x101147) (leaf 0x18620c21803)) (.fork (leaf 0x1822c457831) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x17a2744681d) (leaf 0x13c848))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xc157b2f4)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 4 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1da374688cd)) (.fork (leaf 0xe21b435865) (leaf 0x124898))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f63dc79873)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x11718f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xea1cc32863)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ee1dc33857) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x7)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xb8569236)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1a233c668c9)) (.fork (leaf 0x1e61d439853) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1ae2644b893) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1f63cc5d8b3)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19226444809) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x4207c0e81b)) (.fork (leaf 0x1e62d459893) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1be27c4781f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xc8589310)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(prev h 6 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b2446b82f711b514fe193832d071914f67a08f50892b12546df4535892a36f2296c4951b75142e24a8db88a1312546db43fd87fa335a283c3fd19a914161fe8cd28a070ff4668450187fa333a22cc459199113fe22c8cc689fb116466244fb88b2330a27cc459198111c62388caa89ef11c465444f588e2329a279c471194913c62388ca289df002c64d44ed891a311a275c48d188913a62468c4289cf123462044e583f2309223cc4791829138e23c8c1289031204603448f89023012237cbf7091e11bc5f444e1891e2f9215fcabb057d0af655d82bc80bf2afc02f44df9502202c4ed44dd812a0f3407e44db915a22dc1e1839289b31b245ab86c689ab170454f879089a70d0c1c344cf88da131e32086c6898b2b1c23182d9063512de36686310d3912b63fa89ed104d12866e88dd305b7203416d8ac6892b36cc0008db48927225c44d8ad6808b03f4022810289172b0c34e8b4d0d3511de60e8c1f08eb15e45644471993e0edc6504459997a193465f444b995a2c4465743fd99960f6466640ed991632245848c6081d703ac63a400b8016321463a83ed001611cc2468c8501da30dc6238c59001612340fc8c8501da321c6368c6f18c23154622849318690fb66258b07189903b663a8c2d15f630ba005c49501da123462484731876122c61584791836112c1fe845908e211d41f6800b1e9e3d345d5400b80162ee21f6c3ed178d11d623a8bd088e311c45ef445988b22fba1fec3fd17fd112e23b8c0c81db123423981f908f2120462e8c5f189631346238c37187230b46138c15180e03b4237844b17ce2fa45f18bd703f62f52076cbf701da2fc224ac48d08e607e46388c7318c2124462c8c471872124e6128c1d15ea307a248cc6118962c0c626448f891e2f4c1d88bd4891f112c5eb448d987a0f5c61f447383f2122c61441f9891a123c239846f08962fe45fd8bf317ce2fa45f18bd703f22f52247c4811811123623c8c168917122c24084771815122e23c8c18890330040018c0288f3303c1d98c1088ef0ff42398bfc87fb11641fe8bec88b311c422c8bdc88e311d42388bce88eb11d423b8f4d1e962ea223bc00b176d11d61f68bc488e70ff42378bea87fb11641fe8bda88b311c422c8bcc88e311c42398f4b1e922e9a239c00b176911c61f68bc288df0ff42258bd887fb11641fe8bca88b311642378f491e8e2e92237c00b176511661f68bc088970ff45e4844b08b23d147a18ba088b3002c5d7444b87da2ef21fec3fd08963d1c7a28ba28897002c5d843fd977e0fb655f8bba80172aec5d6400980122d2c00543e380122d2400543df80122d1c00543dd80122d1400543db80122cec005400780122cac0054005800a2b9c00343d9800a2b9400343d7800a2b8c0034003800a2b84003400180022b7c00143b780022b7400143b380022b6c00143b180022b64001438f95822af4569438d957e2aec5684389957a2b04567438795762afc566438580162ae4004436780162ac4004436580162abc004436380162ab4004436180162aac0044357954a002a1a5c98b00150cd64c3800a8657261400543299306002a189c825000d0c464118006860b208400342ff903e001a17bc81d000d0bd640d800685df206400342ed902e001a175c815000d0ba6409800685cf1f8400142e58fbe000a171c7db00050b863ec800285bf198400342dd8cbe001a16ac65d000d0b4e32d80068593196400342af8cae001a156c655000d0aae32880068553193c00342a78c42000a152c61f00050a862d18006853f1684003429d8b3e001a14cc59d000d0a3e2cd8006850b1664003427d8b2e001a137c595000d092e2c88006848f156c00142438ab2000a120c5570005088e2a9800684431544003421f8a9e001a105c54d000d08262a58006840f152400342058a8e001a101c545000d08062a1800683ff150400341fd8a16000a0fdc505000507e6281800283ef001c280800483eb001c27f800483e7001c27e800483e3001c27d800483df001c27c80048377001c27b8004836b000c27a80008343000c2798000833f000c2788000832b000c27780008323000c2768000831f000c275800082ff0024274800a82e30024272800a82c70024271800a82ab0024270800a82a7002426f800a82a3002426e800a829f002426d800a829b002426c800a8297131c004414988e600220a3c3dd001105161ec8008824b0bb4002412385d20012090c2e70009047e1728004823b0b8c00240fb85c2001207bc2af000103d6155800081e70aa400040f1854a0002077c2a10011039614e800881bf055400240cf82a60012062c151000902a60a68004814f052400240a5828e0012051c145000902860928000813f048c000409d8242000204dc0a9000902660538004810b029400240838146001203bc0a1000901d604f800480e70274002407181360012037c099000901b603b800080d701cc002406980de0012033c06d00090196035800480c701a4002404980ce0012023c065000901160318004805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x263c52d47e781920e5a3d1c7a304ee2b0a3f1cad5050608d411647e1889e058421947df846e04c410b47dd8282089a3edc1d500f11f6611b81d30256085a05bc0b701760e1a3ebc3fb07f20e1a3e9c443089a2b523e8c895113e0e3a3e7cac90ff225144568a650f911f3656488db170a23723e4c8d715911f1611b822e8f7b089c11680a70f6b08e41c64615943e1afa309c6130c2a2b5a306c9ef13d627a44f6838f0c1a183c56b47b39da227c4769476d8aa60dac3b3c91312320e3a3b2c913121e24641c786dd15ad19861088af3042914ee4b2897315ad017602e853b158d0b3e167837d06d5186e25a86608c33186430d8ad68ec715b42f240a5814a0e322cfc8c50b3d1d76335870d0f0d1c4638187010bf720bc1c44599958a1ca43258a830aba276a18ecf1909823c6a031c79f00c50b863638b530d8906a63dd87050f15019e3cf878680c7199c2d487bf0ca100ce3ae8ad6806327cc4fa8ad6805f15cc564402d8ab6212a013c31d158d009601283c3005e00cc56180670f3e166456383210b3a0c7451182db004e1b3432086a505a6199c34f4027805e2b0c507802f00c6009c012802d006606a40018031078604142cc8ac700ce0c741d88ac30f3e17ec3008711071e0bdc22e82e10bf61e7c300855d0ada2b2234dc9770d351d266898d288e8f357411e8d5e85c300c40178ac3004a019c1e185990b3a2b1c18e8a230066009c01685fb05fe1d2419082db13ca1e7c2fc862d00c606a408283b10c021d1c3b182e10fce2b2453188de8ec70e242b68ac88e8f1d143a347498da6224c5174747958617ec35c47118e2218022ccc02d0066009c012806303520f0c08280310bf600bc561879f0c02000c1d88a0f0b322b223a2c6070c121aea3a0c975127d1cfe32487208e73199c3c7473587de118c218473391be2b22398ca230cb90a9612382a507111cbe4058a1f0bad1cb61f7872b88ca10c2170c2e105ca2122394cac50f8e161c38586548e4b191439d472389460852390ca830aba1af64ef8b8913c51ace33586b18c5a189234dc7cb0d7919762188b3d0869189e23186b0899f11ac267459b9df60f7477e435b95362aa214ec62d071106a60178ac3141e2be403380250d360c842ce82db158e0c742cd8097005e2b0c016803100c600cc0018027076206a4013802500c62be438f80670d360c842cd802d0bf600bc561803300061e7c33386b90f7e0abc142838f0cb906a61ad879f14462b1431383930bf61c8c0d485f9158a192c56186670b6a1a3c15786990bce1b4c142829d071e0bfc35989dd1092211c5448a7b105e0d2c39047238bf22b1431383930c9617ec56181010b56199c35c82af0d320a143038609053a0e3c36982ff0d6627744248a8914f620bc390cad707122a5c12387908cbb0b6c01383b100221c8426a870f0cb2157432e472186b60e4a34dc59b005e009c0198af9158600c400183b1141e17ec2cc8ac88c4f1f1c3e481008b33197c56185730ada16643f98627071e0e2436686650d35189e32f85730c4d1c7e57b81008deb29545bf8a5a8c4f15b42cc87f30712189c1c7429d958a0a9415387450dea0a7238ece411ca11bc674f83db1d41187678e86f08b37009c012802d0066018c018802f15862be42cd806700060ec42ea8393012e2bdc38e8ac3159217ec3cf85e50b5a1f0c507861c8e3b0d6c190461d958a17e430e85990712191415287448e3725d438cc34107251c563a28ac48e2315cc56446fb958e11ac18e46f58d6e0bfc4f043df87be3c9a378c3df1e491bae4f589e915ad0f3e4c083cf158d1ba62d585e68dcf199432385908d7b2a6455446bb94fa29dc56b42ff85fe0c4442346b98f3e16a42f346b785d20bac42346b38fe62b22358c3e108611abe54d8a7d0f8a2aa2157cac30d320abc34b46ad90020bfc352c9dd173e278217bc29905ee0e3a32ac655158916962d285628d4718cc1c742f785ee0c1442346958dea1892329ca8b0ca50bde14c82f68d1f199c3d786cf0d8d19ee36786d315ad19860eb84968cbf21245c6884687bf3c841ef8f228cbb20bc46187e70fc9196e32589da8cb31c3c38683888caf157452846559506194e325873a8c47230431146518f122dfc3c7464f966e0e522cdc79f0b35188e45f8388853b0a74164838e8c431afc5b986c08c3b178c2fc829d0592156c30e461f9102220c56b461d871e1fcc42346018bca2d842f145fb92c225341cb45f995861a5c5b9869485ef0bdc1c745f586260e3a2ebcac710e62e3443845d58f3e16522e8c959159117363fc8a65136d16ee5b485ba8a83150456445bb8c5a0e2441487ef1091168e2ae84de8b432b143828a830e75167e46183888b3b2b1c1908b3106390c861908ac689930f7c264459b8b2a04041cb85a912c217922ccc8290b2f1fb44244595929a16d42f2459394d62b222c8c3b70dfa18ac312458f94d6294a2c6cac5027608c22c2c6470d7d1606332854e8af3002454c8a1b14fa2aa22b0c875171221e22afca59173229522aec99b133a0e222adc88510fe0e3a2acc96312de2b5a2a9c8ff0aa5155e4a3894115ad0d361a6834f070d15062a088db0aa7240c1c74551811e089a2a7c647133a18922a6c6c916de1b0a2a5c10b021a0e322a4cb270e51151e3fb89ed137115161a48347070d150e43b8ac68a83) (ReplayFast.packedGroup 6 0x3772285c8cd1bd514166f68df68a07140c28284a11bb514164668de88a0737b46fa44fd89fa140c2508dd88a0723346f344fd9bda37ca27dc4fb09fa12846eb44fd919a379227dcded1be1125624a84fb11f2368a27dc8cf1b6113ce29a84f311f23682279c8cf1b5d139e29684e711f2367a273c8cf1b59138e28584e311f23672271c8cf1b5513862708505016a32d427e44e182d23382247c48f0a0613ec2798cb2891f05a466f447789ce22a423b84e3091e13844694a019de211b47794989933218bc37e86248ecb245c3b247bd8f7a2b123edc3b3011e1f6a01dc037007200ec4c44127876e05ac09f8126931b099c09a821491ab3994733881b11a91f960008833100e1f9246dcac914ca24922b4cac90ae6243446d4563876615a42b1485f8d9a217a48dc34507860e4a03cc3b300fa01e231cc7bf0c710f261e4891b073121de000887690c32b0c36888608c2b015402b805d0c2a2b1a42bc3b310ad216e06481e5051205cc12f47c58762216a358c3b70d611d8e1d9809300f1184e1d987da8c1b2b1409d87c487b727a44f586130c190d6e1ed890d13190026004835a8e5f16b43b1469b80121a6a38dc72f158d0f3e1e7871a8b4b0ecc2d246af80121aba25bc4b7158512b600284ac8a9f0edc2a74581876e16024fdc36f16660dc24fcc37315f20db20c3c5e716b617b20c2cac3030a2c340c3471f8e3e0412373c99d0dcd02ae1eb80aa8e871d0c562473d8e7a2b123eac0070fa91a7e34f8ac293eb00043f2487187ba28ba413c005104d13464388ac687c70f8c26848dd91ba2b2246cc8d9159115e64b985788563000415849f391b62b222aac0030aa915862b08ac690f721ec563487390e62b1a43ac875158d273e1db81268cc70f6433149cd876601e24e2c3b10055055e1ec81568317062c561492d830a2b0a0c0c18115851a760c38ac2831306245614625876e1892115c22b158908b61168ac4845308a456242a3800e0a8a117c22f15891a5e34e8ac28a4b1a5c56144f587c62a8a191c323158d13a618d8ac689af002455444818766158a1f6c00909ad010e0218525158502d627a80b5192603b46448c8b192a182c63a8c7918ca120462585b7189902d649684e918ea0fb449680b50902319c62784e7115211dc271848f11a613845f08aeb17c50fb66308c6507da120205acc4b016a31324d5c1d1134b0a2412f49a38f0e2ddc3c549a18f3e1d720c1c1831585267e5418705102d262e06380c3070d262635c8ac2930f0eb44a28396930b147c35c4983953e0e4a4c0c29300aa03f24aacd0d0daa343a4a0c3e9070d24de00484d68a1b0ec441685370a19131e36684c6926b153419e86d1071d24ce486891515ad234e4698bf489d313a463e48c191823c5a497c8c11e2924b62748c7e88ef11dc61048a9915230c2495c16102ce134a494cac5012a0a4c11348d795921fe44ad88d6924f084c5898216924b2b241d688df8ff2237a197ce23065e38923a8cd5d0ea2357a48fce65120a399a48ec523109d2426022838c920f1b8c0e2838f000a0e3247ccd990f86365a47bcd6b1ada35746af8d511652352247ace23110e389246ac90f15ad1cee39d8ac490bb0e4c580839c8c7317043c2446d88da288456345c78ab621741c744ef8192097a275c1410f722b12272c90111fa2b5a248c46b02be10f2246c517109111ce32586be88e304dc3304459958604dc13981828897081c1108846863f0c7c56343fd8762143209bc1370c722b0a19cc8af11560e220fcce2306723892005c44b11aa0ff422c8479197611c427584e5001607e4239848d1936322464e8c4b092213bc6268c8b0b8e307a277cc25187213bc6258c8901d230b2277cc47186a311462d8c6d01d63202272c4e518aa13bc0768c6889d713bc07684eb18da320c0058c9c91ab05a4672444b99f233dc46a8ce7089633a246ac479196e13fc28384f782d2338a23cc4f711aa13a4641847909d631ba46acc9909d231f463a8c9719162c2c64444e988f231ac6348491090311bc628447988de139462b446f89d2235447a84790902234c23748f588ee308a46ac8a91865234e5f8805d17e5233e6d280071b4d23366ef80051bc1232674a83d31d2523167748a111dcd23067898a691e2122de79883e31e6513b679c80091e7513ae2728c5b09da22a42398c3689cb13ac45b847709c922de4548c3482d333640b48cd90cde336a0b4cac302d2336a113c227158922c6562864b0f721d0a127cd5d049e357a454cc2d012e30ba44ecc891916185c308838e8b432b1432587b90b41224628985e4911720c44a68515109121f61eb838c90f3253428f882f109121de16882b090df22b43f548618a321a7a42fc6410d8921763f988508753255c4a88ad6805f0ea401785e890b7169c289850c90af22d42b685628be317c42f447378c9a025c39b822690831b0c19e883f84460e3a41ecac9104a2e5446e483993762e144de482591aa2b22411c1c715a90cf635f82ab0d850cee19e833b0719207656284bd103a208656287bd103f02341c6481d958a04f43e2481b9cca399c48b8ac8903307140c0481794a22e5452c44d3867e134a118c23115892056231843a90270da408f836e8d331a645614811958e0f3402b831a901f18141c7480d81920f141cb41d583a607541c347eb94ca))) (q (q (ReplayFast.packedGroup 6 0x2afc2968bea97f3025c1b44bf7871e171c3f98bb596a2213a3a5cac50e962ed25fac62507112fce14680fc97e33974737484183e206ec102884090f7118c21d47ff958e156c1c787ff10f52fbe0ab838c97d72b2c7598beb1d7a3b2476b4bed878a21725f5c8d311920f7c53d84f70c3a141a3a6c74d071d2fa6332866907112f9e69d8d5097cb212c5c0884c97c715bc2404bcd88ca2f325f0c5390e3514464db82d3137d0b7e28883fc855b0b7c156874297bf1fe4105c849041621425eec51b0c0a17aa5edc44908652f66224849097af2b243fc8a750f912f5628f8a0f10912f4e22e843c97a3256428f8bcf8aee1e9c2f24bcd82da10c25e5c16d08d610c22c5cac50c96162c545873a97631e7c5d84bc98c9a276a5e3cac5097a050c4944bc581920a2407e4bc3959215d45a142218442082c2f34b3396462cca5e0cac914ea235a017c3a70c0600ba5dfc7990e712ef605c80bd070d2eee2368434977308ac58a822c976f0e245cc83fc976b190c3a14bb38f322ec63338790975f11b421a4b0f958624b4587818a8e57057c3954bad8e1e2d9c5a58658975705cc0ba84d28eb326545c747538ab61d643a94ba98cea05943c245f18ada17c42d24ba78f0a2dd43c54ba5943e11ca5d1c51507f91e8e3d182670f152e86562823702762c425ccc6730ce20e225c7c67508652e360b0838697130f6c5918519030d2e161e180b3073d286650c86d30d852dce143825e96cf19b433583888d1b1a0434689b696ab153436986cf0d751f5614f82a10fa92d2e28b83fc95d70d0c05c8aea82b304b40ac89ce96932b242b78a7516852bce4c58af2968f29d43fc89b8968b19ac3584b4395921fe456d4b3f8ae6180c2f44b3b8b8225242b986030f3e17a259cc38f0ab6200443d4b33937e26f43fa8635071d252e4a1894b0dd52cc64c8899307112cb63f789f49657111c5834b0993222c22576c0bf15d92c9e13480bf03a2097a592c38703aa049a591c9ed13de0e3a58bc57b0ac52c4e0b6815f158619bc03347e58fde1f920d9cac3036600fe01f818496232b141178afd04612c2e05e803696131fc43f24b0788662c6c21d494187ce2502140c281052a2b52581c7b10f2a1942580c035017a05744e2479385ae0ac20f6c1ed03d60e1a1fbc7b10f261e2a1fac3f707ea0e1a57dc181162e060a57cc1af03660e3257ac0c915e70f0c1cf4aed850e09b40ad825e95d7024c03e8612806f00dc0b789c495cf16e42404ae592b62b22571c99713320e223a9c61f0ea6156a570c997100b20144fa4adf85c60b9c4ed4add9ce239647218e4895b72b244a287c895b319cc2e2878495a7111c1f088148a173abc745850a95a339a473c4a919c8e396a53cce471cad29be7138e3a945f12847094a2d9bfa384a467cdfd1c31233646788cc9457358c6bb4a299ac635f2513cd371a99241e69b8d528a031404694416982d2341247ccced1a0923160b48cfe8a1333b467f44fb89c629e471444e3894223e470a44a18942138c27d85091b9112862508dfe89c723042718a6f1b1d230645b8a2f1af122de3f18a2d1ac91f8e39f8a2b1a9d1cfe39f8a291a711cfe2808a271a551ace591849d158a126c3f1450189f2140468a44f982d213e4680416989e205a4677402b8762015c01546958db606f448344cd8ce61efc2de8784899719c44c983b70c8e18bc34a44c3833e064439f43d5876e266438686b287730f541dc42c787aa0b1a030c3d500c10b1626182c4839713340e544578996115a160c4cb058111be2378a90891f11bc63c848f118a3242278c46f09e222dc63d459b8b362302544c59b1511234e4698a88959f3b3476d4acd9d9e3b62565cecd1db12b0675a8ec2957f3ad47604abd9d0614d255cce631ce92ade7308e74956b398c7394ab39cc239ca558ce411ca52abe70f8e32955b38847194aab9c4238d2554c5051c1112566c18494954f361424a4aa59ab635ba551cd591add2a866ad8d70953334c46a1400b8016348254bc00b1a3d2a4663c84f088df2a442378c529523313c63344ed9e5613b2283cf2909d913fe7958f2e89ef3ca479740b5816a3422270c0b51a0d002e05a800b1a1511e62708cf0816b2a4427b850709fe02d423c8cb89523138467a4a8f89c233ca276cf2d09d90f7e78f83de91833c3c4604a899e1a2302497cf0b125d29ee784892e8b373b942cd48d39dc6166a464cee111a522a676f88a88a6b3a4429a452d9d1e14b2378ce8d0de2232474c46f18de23a9253cce1111f312846fd45059b9e1412281cdcd0a0513f66e584fc919b371c27d44a18a1223e44668dc509423752466c8cd1bc523e66f68dee892b365424a44f39b2613ca273cd9109cd233e6c684e28a1329bc28488cf1b1623e46cd48cf919e36a2537cd75145f3584516cd4b145734d4514cd27144f3444280ccfd09f305a467544f1991e123a0b4c8c502d2140427c8cb1191a13c20b4c16919b9231663b88b7989e318a23bcbe308ed14f65f0847689db14f427688b71e6d13b62768f3e8a7b14f446288b71e6923162768f3c8b37166c77c88c51ddd166e2cd8f0291a7234c77b88c51dd9234e2cd8f00915322a477a88c51dd522a62cd8efe8a6b14d44648e9c8a6b1bc4754452d8a5a232474d452d8de23a9a285c50b11923a5a285c6f11d451416282850b0942) (ReplayFast.packedGroup 6 0x2dc4e24d398a6e19a428983fc9a6f19a42864d35929a147c2f347dd958a12f43ee418d825a0632496cac304da24b2663c55d198d070e1c084c8837f06fc0e18ad49a5702444e64d299cfe3b242968d2799663af2690c09506d9347e561816119c91e763ce8a0b09e934562b9838e9a2717142e183889a2311d456d4aff81fa2bfc07f4d0b8e0a2a1452e4d098ada1fc41c4436d86de2cbc1b640a5831201940524c139012304a033cb6700cd341e02d86fa9a0b0b6c16c8b6f93ca2dbc4ef4d01812a0dba67fc0510e3d33f6532898f19e50a8656482a10ac533e63cd85770bc93396561844f19c933de013832108da0b6c4ed4cf58df229ac52e4cf393722da44df4cf18e0a2a0c52e4cef92322c8c676c00306fa0e32675c53f06453396020818299c7025c04a85a099bf0f3466f4ce1825e083a66fccbf06d2337604b85a099b720244fa4cd994ce297238dc96d0e35335e4cb8cd4845f2b141178af7045533564178b2c99a719bc21b4ccd8f861ee46668ac4992b1f0c1498c95174d334650f84de999f20bc4fa4ccd812a089a56ccad915c5175628f85d499971ee456c4cc9931e331e5408a5c998b040403880fc8217042c02288130719330e56388f51c551ede428820b060a0e3a085c10b0116040a247c7b7091d33064ac8ac8838b343468781bd038a0e3265fc3cd101f02541b441118c06203a054c183015224b2087c10f02222b5265ec12507192ece3df8bb28caf2a0c32b4cbb8b7a19b42998b4a99730f641c74c5f819216dc3c7425d84ba16dc3c74c4395c62cb25ffcac914d6310a55ecac9187e236255cc5b5153e268a547c5a90f1d28065008bff18be38c471f8e2b157123365ff8abc8a17317c5ff850a9153280445446f197fe1bc229ec53d151d12865fe88cc88ef14f45fe84770942386227ecbfd09f922de29e8477116e35f2281cbfd0a052aa65fe8aa889c314f427044798a7a11e20b4c4770a7a05a205ac53d0169138e29e8bfd08ee138a517c4770a7a2ff451747e38a7a11dc3f144fb88ee14f45fe84fb1c75231623b853d1189230629e8477118132de23b853d116e35da280c53d08ee140227cc53d08ee13e2278c53d08ee13c2076c53d08ee03b239fc53d08ee1cfc6a94a9980162a62469ca0111a5166e500859a9513280454448c994022322560cc5f15812afe62f8abe8a5b2ffc296453597fe3a1429a4cb598be3ac2659cc5f1d65257e2d685b107111fee4af84f489731fec56443c7897211841e3829707d905060a089ce99630e1c2698caf85ae0da2032c18300ca0622656c66f02ca2b0a655cac90712328c3f687c8995305cc0ba838699371d1c6b548619586218428c86d11935329e1df839295bf0e3c591880113c107f638087030f72192c56f8389173207f42394ca5958609b40b28182944328842184b81900e301a4f9c8d9170227ca651c8b3116a0e22650ca83185329946144c9f8166040a64ecac30d3e326e5b48698993311ac0b7843098832524620437f9aba09346af437786ee0dfc56a4c978e0a2a145284c958e0a2b12649cac51506192c3a14c919916182c6444c8f958a12f40a18228991b2c8c4c786bc990f04dc31b821696eb1c140d487bb16ea1e12642c98f164626f254bcae3152e0e22641c7b31dad32063fb838e98ff1e9c2924c7d88ee14f427c89550e9131ee227816518f310cc5a0843498ef20d4639c96d127d31c63fd84750f91020604087c898df113c0af843698db01fc11c821688a304d40208451031931ae3c4878d0b7a1962634c32f1c2e319e6fc8e0098cb20a4416838898bb0e9c327c64f072d2a5e53287f1136d002e29e8a9718ca33ec6318c5d00153196270800a98c7308c6734c5f9d562654756453d995a04dc657447788ee148c29e4bfd97fa2b2262ec4790169316e0b28463087916fe2df8531169531662ad87d10b39315e4aa8ce898ab2b0c01a8449026a060a629ca4d1486276a628cac90aea313e48c8824809b013401289c485df0eec1cf424385de278a0fdc24303f60e22624c057188f00d44e244bf950a12fc1b94b598c0a146c5ee8b590bcd3116303860915ad310e56487fb188315dc3e44c3f96b61cca61ec30505ea23622d2c5870b4930ee5618a0f0c6e17e261cc84b05ea212261bc039138930d636686410d810bbe17789da8933129c24c849698670594618c449086530be1df885c895b20042564c2d8d9a18fc26c4bf78ab62fda55cce3d1c9e397455c4c2b8ab60e3c3fa8850984f309c5624c29931e2952613ca830e952ed65da88508c630ccc1c644b795861b3431884b716a21a7a3f4c6cd071d123e36786c288df1fa44fa40ed88de03b42474c259c02385a611cd0d036e343a610ce650706399a60fc64113c60b743634c1d9d723b1a60dc09501f92fae239864b17d5306668686e31a1d305e6998d3a982b2b1431f86c705aa1c52609c2db06e53046562863f0e860b543634c0f826a083a606c49f092d302e1e18c09820a204c2a5475f9aba1d7c6af47679cca1d9c73342a184fa092c4f9428f85420a3c4f942998e660a643e44c078fda27d20f2c1e503ce0e1a602c1db03ba0e1a601c08901552e1e3fc8a11041521d65638875170e150a600cd0d0db6343a5ffce8715ca3a225fecdc10ff6370a5fdc7f913812fae10186c695732ae456e8abd1cfe)) (q (ReplayFast.packedGroup 6 0x5841a6458b958a1f1c2c54dc18742370265cc37d122632e273ec5371cf5203e25e880e9cf716cc5d14e7985b212f465f4e758f36268a739c6f9134539a62738d671af50cee711833b1c4931066208ac89cc71b6c3604e5b959215dc72d44e797fa139a250cbfd094113ce5fe84f2954f2ff4553449597fa1252271cbfd09c528be5fe8a2e89f72ff427d4e5b9cb62b22730cac908ea396e53587c89ae316ac6b84e578b56253449f4cb999720e32729c0b10226040a728c2cb0561391e0638055138935b604a8d6c931319144c44e458ce218e2388c8310e21390622484368853050c214407586e601d41b44e3b84ce2dca71cca11089230e471bc51f158538d64ac851f0bc938ce235865c8b1f22b42c74e29953e22ec5284e2783c60d2404880789c43247c72a4c179ad623dc3a88c1694ff1c1454d8a7f14ad2f962ad85c70a3a2f9270fc5311bd136562978d949c33113c0b2843296bf2b1460a8b5f18210cf629c87bf067938563a38d669be7199c6f98b8e9c2712741f14b9b93b62e6c4ee46319c4638940fc86309c2329946644b5190f62c6439a46c98d921b1c02e846d09d11a5e34f8b510d2d382e32586c69c1304dc4c785cc8f2b1e543d08ad69c0f14bc36886c28a8315045644bb3953e1be45d94e05958a0a2411680a7044d37fe23184289bfb191c3634d15953e196466445419a2a1502601c07f1805370e56488ff1b8537ee2278165086537de14482269beb06440cf86650c5a19146f34df3889e2b0a358c9990d6137c654f8cf09bdf19341174af1847608d456a46ff958a08dc09e822e863f2b1c1918af1063d1bf637e86ff071137b671187d11c49362602d84e89b0f19243124c81962208dc4104b4d99022d3459f4d1b812a0f0c1b4460f8fe6242c46e435b8c1e0d6a5fecd8904ee361a05acbfd016a2c7c68140b5816a346a58fcd0d1a1e2c7c67d4deb9c720d1471b4de98b622e8a6f3cae317e9379631b87f91bc726d45cd89b69bc327bc5648b230ae615026efc267019205944d54ddd843e0e3a6edc46d086105060e983f302813766561804304e6062a6ebc46d08c6278a6eac83105bd21ee1f7887a987f059c61f4dd393722e0c4de40ab8b7216f41c44083958e016c1e284e880ef15b4240406f80ee020c03780aa9ba305b412f4dcf878601126e6cce911f22b0c68b8d191846372e67d85088e9b1fb419c89f48e972b1454186f30e961d343a14d9d8a7236725b9c1d116e537262d487909b8f39ac736891f1caa29e26e2cac30d9a18cc34b4dc38fee2af26e0c3a515a936763e384729b1f02fc62e4c818ae6180c2f54b2994ca2c8c6428cfd0c663202552cd5d0492357a550caa5154235746af8d551a922ca46a34d3794ce26da68ec945115a24fa142c5e7050a179267bc2691967077c12f4b7d8022005c26982d1077e0da2560ca5316fa296a55fc33f194d242626983c31026242229ac535158113f629a8abe89cf139c27e44e189c2346a5fec0b51a392b066598ac08a5b32cc75f45058a5a39a473e45038a062ff42828e0a996b140c70346f18a063812296c6f119690336740852c8197032c06647ab95921d9c37086dd11a909de13b87ab158516762ce8cf696732ce4563431b8d7a2b1c4f189df14460b6c18d4cf583de3672621c1a11885335e1fd8ca0992b09a405f816d16e531264568cf4813b066c04e4a8f851a3252334c7bf151d16fe33485be88a309cc2284c3f815e31225c0c82917012b9e1df839a95c322fc57046f78dee15bc5734c3d94ca263c52947e593221f92447c46d0875222602a8d8e8677222419d888f19712c264618cd693e7145c69b476393e62b222bdc1e701960d0c3b142f585ea2b241828c3f1879159e37b857b0ace2b9a55dc8ab16110af625c82bc857712e455d82ba857312e455d82b891f314f447c4dbf8112040a6deca6b14ad36ee5428a569b730fc41f983869b6f1be4529426b88ba119c1354cf5953e33d26dac51b109d36ce5718a549b6316d43dc8705176136be0b28ac29b5b22945408c289b57111c2194da99cfe14b26d3c5390d7d369602c89c484d709ac1308ad49b4719143778d9a819b03341c34da194d629526cfcc39071d367659186351371366e31786249b33254c3754d9784860e3a6cac6d10d89364e1e2839e9b231fe45ea4aef82062bbc08248cd919a2afa6c7c0af02ba311a6c6c4f90a021d246118cfa820f040c578810680df01bc0398212857f12e415f4d8b9cd6361665a8e7b0de12ee66be8784837334340dc8d0e810b2ee456240838106026c109407780ee02141094d838bd22d342f547e98da21fa26bec7030e020e22601c021003e00643da8c029af3322c08a8c889907320c4644d7794e213d25bdc78916f61e1a59ac8f5158d2b467118b351c490cde4438337158d142e568850a9aeb1e243c387c316f608b22fdc8310bf535c64ba8d6f929224fa5b1c78516c61e326b6c289020535965628d470ea2358e6a88d6698ff2b0c28f8c7e988329ac6204c038a96300a3dac2370f6935863208a1f0d822ddc3624d5b8c6626da329c653158922f645c88bd071105de54f83890cb2170c3c2409d813a00a40bb48f79ada23dc6a38d509ab3263c6a9cb2313c52cbe563831f165e009a6a7ca810fd535365628289047612ac04a822c9a970fc43c94d43870e) (ReplayFast.packedGroup 6 0x3e1e24d84969f0b33b46c54f7986923de27c1c08b07060daa34ac6951a1d38ae7158e3c8afb0a4c26e45638afa158a7c0c5090e913dfe0f081e3070d3df6039809b06d93dee1a08c2e837f39947338f1307020de40df4f7981220da27bbc29f11c13dd628d8b229ee72c841144f71958a074c494c13f12513dbe1e1898b07252c364c58d2a8427084458682129edb1d2469e4f6b810a3da640987b49b4f1efc6d34f678e92289a7b2c745030d3d8e7328e67184232e27b0c3c301920e4a497c3811b811876497861c9ebf0c3c6fc4f5d9c06385a65cc91919713b662b989190f99389676c822a9c4738ac71e8e488437086c10e83688667388c1998e249e0f29947834f5b97d6307a6b2cd0d1a1e07141eb86da863b385c18e4d379a7a351c6b28d511a6d207e1b9836f059a207a7acca6514b935ee6bd84e680f701ec4e64cbd86e601d465e411b82362b527abc0951301384e16882b09b2f09d470948c19182128260fcc1f1b2d3d56061809101f93c7e13381df1e3d3d4e28d884a985b1ee46164f518ff2299414c4f4f8f861ee46668ac5164202541144f4d816631727a5c3471a950c4e18987329e93392c72c8e431b8d366e3248d9a806f0154057803686bb0d741584f47812a2bfa7a2c0b104d226aa6eac5291ba929be58b8388945f28bc2718a6f1e870cbc6fc43e387560f8a7a0c3ab15a93cfe5168a6e9e7b1fb466d42e985da0ba43994f3b806224444134e8187763a026dbca6b1b6d14ee2ab853a89af1f0426b4f398c5a257a79bcf21166e3c6279acba110413cce044838c9e6329dc52d49cf825e273a6fbcdf715891ff628c8605030d11be3fe846e9e5f0d041d38b849e5b077c3c34f2b8e1219143124935898e0e3c29589349e53032427d4f0d8222061a412c7f9104901de381807696e32dc47864f0f99f63c3a103c2070bd10ef61de83a1072d3c9e6e78f2590261ef2791c7c90fe2257a790c96112920e5203bc58900ed3c7e14684ee85f70bec0c24f1d84ee099c3c74f0f918a3c3a78dc5530ae61f32777c5b51ddd0ff629b83fc9e3325844a483969e2f09ec12f48058fe220125ebc57717ad3c564bf896b0dd53c4e610838d1e2339941be8e669c2322947084f0f8e92315c500497d92fa135a786c1f103ea17aa29dc53b127d3c2e1eb8af899db39947338c2119da1d9a784c1ef03e617aa2d2c56d0b4904a609c81289e0f1fe43e44eb18fee3ac2781c7f1100e27d2780cb8b1dff370c2a04c4f8ae6313a77ec38307193bee26084b50fd53be63f887c88db71b6c371838e828304b40a046439aba09246af45eb9646279435e88010c860e3a104c12d139d080610085eb03fe082436142018402087c3614ef18c861af26f5c3c3183536362698392994f0d144568ca6995725646554025804a3bc26a2ca2f14dd34c617689e097470b6c15845338a662e8a691cbeb071d29ee53d861c98fb0d046174c4b87861f9a02fc05d00bd28066918c4b1b190c766f5831d14012ff66918c4b18f929be6f58a6e88ef348c6258bfd08ed22de6258d23116d2ac66f58ab08e3b37ac38e4169989605a2517cc4b1a4628ba3f1cc4b1a461f8a462cc4b118923066258d23118132de6258d23196d14066258d230a0113e662584f881db312c07647499a461d2239fcd2318961cfa54ccd231531002e691800b1a6235121efc31d07bd187618e861c9c7b37ac71e4d2f9a4634ba696cd231a5938fe6f58e3e9def370456a83bb073906c613881b103113bd64ac85230bc92f5e4ac8bd69de7202c4f24ef1809627122cac5e50b2a16dc1c94eef878a0e4a776c395160b2c141ce4eeb878a03241c94b8b8c8227bc5c54ee99dca0d32773c08901fd3b9601c80c700553b8e01c8e469dc3262c1c947918b6a1e4227dc3c30e31138e6918deb1896138c5378ecd09f52bb60f28aec9dbf1d1c6a34edb89d6333269bcd691a66289a293c62f1a6d09161228ad485bf149c16f4a299452139a76cc64d0d7d104e53484130ff226fa1e5c3cb07d93b3e3fc8e8c825304a44e74dbd915a36f2766ce0d15a2383a18ec31d1e322a3478d431d863a2b1247bcd5711ed34962ad87d1158e118c16c83bf0645341e6838ac68bdb17a45a785ec84930934124838c9a47348c0ec8d249937113c5834707958a35246aa8c9a83b31c1c0ec8ac49d8f19345884ec38f6a249a760c2b7131531ae3df8c6a992312d46484ebf93e6196275ec93112421cca75acd271d9120ce419883507113ace6668df70f113ac64f689be971b059c5c64d39945612822d9c5b3106a34e2285ca790a153abe4f68cf29d5b20042a14afd86e22bf41b942eb85d60c445b74eab8512059413680b104bd3aa609a8ea49d4f0bb41898b6e9d4b09cc6364ea3878a02cc1cb439b81660e6a750ca1108693a2e2da8e8a9d3f0e2445e89f49d3b0d441c94e9b896a24a274cc12f024d3136563846b09d113c62788c4b989616dc6264e159a7a354470a4df7812a37da74bc6f11c353a5656489590aee2092667c8b9199d3a4e05983989d230e1c049836899230f941a08c0c89e313c40768c9118e93a3e56483970726256c1a287329d1b2b244a287329d171e7c3c445bf906216fa744c1651d0f113c21a4d0995922af468487cc971727845c589e29d0b04dc09a89b69d0705ac0b7834c9d030e8c1cb4e7f82ce)))) (q (q (q (ReplayFast.packedGroup 6 0x3eba7a5c2990f6e1cca3becac508da3d2c3258a65131e2a0c4f187b919e216843828a951536324c1ed826f1ab2146c5f5877d1fb13d2e2318ac707a61fe45618f4b14ca3e5c6bf8a6512b21fe40b084331c4e3a6c39987c90a2a3f7c2b68ae29f2f2564414882d1afe0edc36c83888e8317043a040cd9cd60332780ca0513d226fa71cce15019935f63dc864b0b6a25145618b991c722cc41c48d7d0c4a3c7409b81890316148c7134d318166364a66accb51c35333e73680cc82f7085c0bd82a297eb3e5c6f64b418a5e150a43ac3fb0fae151469547ff958e156c3ff852f10e92b665cc8bf492e72e641c481370c491f962ee8ab887a72f5c1e947a3966233541c443d395863f8c1e987e51fc60f4c2368ac708ba119c3d183e512e6265456c85b50ff229947678b431c7a23b42b68647199e2d024b9c341096a299456383bf132a075c4a287f915863b3c5a1829908ea11f4109823704723c040eb82131ba604dc107827704ea099c5788ab906f229146828afc8f472b1c2da83410c360efc5328ecf1fba1e8c54f88ed11d22c2468e88311a291f9623687e492cb2c8c6988dd28fcb1f9441585b512ca20ac2da8703153d25961a084b514ca2d0c54f898f1a3a15b44b28973173238e46ef8d1b0cb20e2416d8fd313453c065918cef0006207a698cb230c8e34c25d4c98b1b252d065cc8dd507112b664a28f0114c91e8e25a8fe487a716d45a0846308b611842598a65158e3b3c41583d314ca2d0c2b68463158e20ac4a287f905323b3c2da8ac30f722a7c3828ba90f4613bc56c8fe087a70f4c41585b50e062a7a1e9c3410c362a7c68e83d31fcb025468083790d653f8e5628fdc9fc32d0456184331fbf28442278449137e26dc16987b6800f001c56b4fa58ae63e927eeca651da53f6e3258beb0d8e1b5c1c74fd98ed6061a7ebc573120623827eac9911e7905060b081409fa7191c77389e09a6318a4698838e9fa31f444234fcf9c1e2b1c7018e3f1c2e37e41978e2a9a0312d4680492987122cc431789b683d72b1425a81eb12513f365cc83890a6e1ee42394fcb8fe2336a7e4c6290c493bce4048b988a0f2a0477944f789ee141a768c64b1da12dc65b88ec89f8f1be43cd8ab89f8b1bb43dc878e9f870a4c7e0c09507863c927dfc7b908e6192c541886317353ef61d086b28db315b43e44177933205da36bc6d70db22b5a7ddc9590a2a33e27dcc05d0d8919a63cd86689f6f03b42844f9b9c363c7e7178d2c82b7056c78f4f8b9bf238fa7a8c2cd06d53b4e4c78df09da32a2c4058b9a9cdf01743604e4f9a6634ec4838f8a9c9b397c7374aef878602545774981931626020e0cd0d0382343a71fc8cf1c5638b447a8e0f14592d7669987e31a723b7c25048dd928a3a345ae88dc8113008404487bc849f07cc0dd854080ef16b403b42459aba357c12782448d2b1a546864df59da227c47694d819a1a1b6c6874719877e1c623a6c52b0d85169e41781b50e9914ce41685a70a65183e56489510c1d2a9e0da87091be9140e5538502892b12542814aa9954e2aa227fc49515510f7e1ef84fe89ef0f7c27b4ab19c7e2ac2697ce3f1c9d34b671f8e4c89c3138469740b5816a34ba279cd8109e5346668c8d2c951b2a342608ac49d673acc5624d1591763452640cc8115891b2626c86c8998716d41a08cc29e9316d46614eef8b6e3bba783c99508653c0e7838ac89d5726447814e9b9ea22b22402c8a3100939f674d8ac4836306c45614e7b83d23aaa71cc8311cf9104e50884129923075c6484e1f8ce6387a713c44f14221fe432f4d17888e38e25d9c5c1176533d60f98cf4988706546214c9583a232521ffc99507fd1bbe4c986ee88a7114c68b4bd797ae2b2265dc8311cf50d6e4a9835a815b02b47134b45905a32ea380c701132619245a24d379f3634da70acf491591327e70a8d368e0725146394653821e327a2c4cac50e0616243dc865299ff043467f4fb594d2235a080c051022e04027d9c08f01f93ec61a08f6e9dc7030c03dc08700f538ee4ae8d76996f056c71d44a1996e12820aec15d1dc53b9e3d287970dd52a1e08a8ee685f70be417d44d7950e135a7d7c3411d253eb63e182890f093eae6b38a289f373e6c70a4fa98aa62c8c2b988e095d3154c5918ae9071d3e9e32c8e10916f00143da44e7916e139a277c1e9051213ba607c0c9135525f624f8c0e8f971f2c4be4fa5920623727d1c749120d3e865138d650e9138f647688f117352ba640187f7104d1a760c48ae90d3937366e68d2c9c5b38b471e4f9f86823d827cec7b916c53e6e7ca8d66859f0b3c77e4f9984020e3a7bccc8b022e322237bc3cd1ef1161e04a8f4700ba2b1c1b4810b05b60f642ad85428237161c37b41198232046a7cbc3d90c613e563a88d48945728ac2504b0f961e062c09b89b69f2722745174f9193da20044f2439b87860e6a7c7c29301f93b260fb81f103ea2b7a749c3c31d25366e2968ec8998716dc1e1839284c7098c12f4a2b9ece28aa377c6ef1b35081e10385e495a338f45688cc29f1b385c7154f8b9a6e1d1c6b34f899cca399c1c0c37907022b5218ecac71c1a23d418e4d9787b20e326bfc98b09f506fe6bf84f2807f2b0c0df803f1e2532e61c18cb89a2f0e946cb4caf89620e1c2a28cae86a7345c696422b86a608aa748c4d31d21) (ReplayFast.packedGroup 6 0x1752807c66f1c654036508843a993f05bc64f500b942210da804c13b0465401e3168524a00b016c1498fba825704ac59250039dba2322800cb8919e53ffe28c8187043e32727fecb8907b615cc6c14ffb88d60f14041839301e2030c7d74ff983c601e27fbc63313de26ea5eac5fb17a911562898186866f0e5c4c383ab0cbe211c22a8337004d01be03f806e854b26dc15287c897272e4c45783390bf612327facd5b1e953a1e0af8e869ac734ec6b18d7a9fe7113c2484ff191f225541a94d7d804635f2090c0fb02420c8a184c0b106113f9e07d812106493f56509843a826708dc0994fbb879a3d1a7d9c66f08613ebe2358c99193e10c27cdc60d1f353ea667b88209f3720846bec123103d33de0298c77865a2cba071c0e31afa31dc2da8949115a1e7c25c80f307ca0fec67e8fdd14ca27bc5628f091dc20f1402d898b1f521c7c28c8617030d31de0718d7d0b6a25244568a9f0f3e11ac5e58431087605ac3378b130ca21c143e18ac518ee28442da879f16761ff467b8b2898ef3b841e2805b1b4a0004078865918ee020a784c5b50f3e2cec3fe8b229dc3016c25a857d012a3a565be898a9b4b05bc0b5838713163eca6becd7d01e6121c1fd8d669afb12e42358431087605ac7418a11078a3bb41c989610606262c078851f0cbe020a6b3c3c51dc133de3dd8c911589327e0b583868aaf155c14c413382661982585c0591615038e6298f7b01c63f745624c81877e0e7a443c05b078a020c4438324861305b41468cf681c73dec62984b903ae32445328a0f1a220c244ca80f3090e0fec23e85cd177a04dc31b820f077e2bac1cf87d701c605bc6d2430988d60c247418430861332445078a6503ae3dec4a28c53097211ac218843b193205ac1848cfd1fba327c4f784b5077e2bac1c38e9b1e9603c4594882b189a2bf4001819b033a048c6404c9f941e29944a28a9f19921c3c38685fb10923f5428b8fa698a722b41a28c2e9747266c5c04b7194ae2e7c5294b6581660a4c04a83c302151e363c38b650f192d062da87869637263c4cf4b059ace13ca1cac395061a2c121cac30d072925ce3788f9a9157254c77347ad851a3d52302c51b0c0a179a3c8c5b11f7510ae08b838c863b1eb43a1430f9cb2380c5a042ad861e11b456182ad158a11942358009158e1e442158a11089e1fe44b982ad061e002456288ab115e0c724b9cfaf06a2328c1db86491afe2e8c6294791861e0024156879107f60fe46bf8ac5115622bc18e4791963610ca18ec46b158e2c6c0cc8d7c861f2b142368ac3055a11942358ac715063a541a2898f133e0c3c2158a11089e1fe41e189831f5e328c1db864913162e8c5cd430f855a3f9c75b8e95061e3a54456834507862172187cac3184633a463084f111f20d4c5628d4708f202d46a08d55182e002c5508465131e11b42358ac716e22a0c784889d133e1ecc76e88a51caa22b473b88b3116a0d147068ec516361c1478288f5061e1c143c0876f0eee1e42187cd73037e140c557831d1dda0c3c0cc8184863b37e437884db1c3616dc18e8d7b193e28040cc87b90c962e6463a8f1d0a6625cc0c44fe7855a3a54561844916362f847f383e91316136a7f3cb1b158611242194e95958a2a0c3828c28980b30146e84dbd953e36f25c8cb911d292d767178ab08ea334e43a88b5c863b2b1c6fc88f51c0238bc558831c94472b0c2248ac304ce3f9a211c7f910910ab65628705055a108c5628a230f723fbe4c78654855b0ab4339867119453fb61f28bda90ef21dc5634ce5958609cc6724feb958a192c5f582438e76090c3a14fe9958e383447a8f3e8cab2b14541864b0caa324c5f5824384de090a7f3c13503113f963af837f0d293f061d38eec9f7f18c41eb8dec88470ab44528ac50e0a0d143dc83c3084532965618449026a32927d7c9590a2a197a7cac7671cd5352e6a585409a57134c6954f75958e383c1978f8c8dc3154c37084e49d0b1c1452a4e5b80f60e1a6a5c7f315792fe61e180b307310ab60048ac50e0a3282121c9e304860ab41c74be187ce10ca5a0ce171c45108e211865508422fe23c8c3c301920e4c4c1879089db2b8c56044a592b2396a1f1c4a507c50f7e1ef84ec92cb000c37181c88e832a7c3a042ef87460bba494c6e30d8121de2ad8b4087a72e645f5400987a624a4004887712b22b0c0eb846b158e1fe425a834114ca125c14c898f160e389c7ba841292530fec1fc8d7e912f0d047d74877801211ac563846508da2b0c4ac8b071c4e146c562898f0bd72a0c74d85ea8efb20a4416892880130f4c00483fb07f235fa2a1cac712f62f82225ca291f2a139a004c77d07a62b0c6a5800907a60d041e1885c8013256453287f9053225641a084b514ca1fe42368bd7157a1f2423a856d03ae324430d849d131e3c042a1846710ee0efc77789651422113c20989eb1646000c28d844b108e061c44b82770f4a1e5c56b86bb1d0a1f7c3e0800906f223a440f4965886605846bf4543931e2b1c5c08b991fc6150c6328fbf0b0a259432387c30006137c7e04543958e3f8c7e98b99158e37a42a18389110a25927f1c5370a5e25941c44fe18a6e37a27eccb8d08653a162218a1115e23a1410b4fd385b6202c68d4d4b8efa0f4c1a08ac30282352c6bf4faf878634023bec3d30efa02cc27d4f979782)) (q (ReplayFast.packedGroup 6 0x10ae54d8a95153e10ac3cf8eef0bee0f14776839312c2030c06389411ffa1fe467e4679952e1fc4319867919e601a44fe81868bef11ac218816b153e014c7098d6688572a7c61743038ff2299421187b70a2e2b8c6ad42f187f20fec4c5816f1efe21d423a85d4857f0afc54f42c19c6a147c69a8573055e1a6461c8ddc857f014c1a087190186031c3eb8e131f5d0af64ac8d90846304dc5924121942210ea079c65f1fa21bea071ca750241035e2d4879f055e01a2050cb23137a3ac435140698f3e3c32029c46b01ae0f3402d8fe700a603cc071806908d60f3402d8fe700a603cc0718a9f16fe10ac05082f1057a0c9416082d908020ffc0b5843506060e741a2835919423dc2050c4b901c6014c07980d7079a028454d8a95153e26545ca834518a6329c1ce8d670b6e25841f4879f0a3e0a1480040a196fe2a7c235805b1fce265481482bf14ca0b0452a8401151a02848028ac519ae0eb41ff40a18f3e256428f872f205a0ffc5418f7080d32c6c1e6805b08d62b1404a82930afa03fc6d2898b013e028411881ad00d21ed22c7c05b132a0fa44c5899f08ab15f4562442b87d238cc80f8d6685e71be454f858e8243283c6f240d785e62b1406b805302420fa40798959130a182c188c3bf00b60254149898b0211035e029812107d20efc1798ac501e62bac5de8941193e01644e280950526035c084412188560efc029899501c612e45328cf302420bcc562842b00a6314c77d80f308aa3dc481d41218f3e16a43fe83111d5e27bc4f48121164604442b98b4d005e061c4ae89530d1a17dc1a2839c8bef1fac35d87b10faa236222ac2f301c610ac0298c5314ca265425c8cf30fd62b144e58efb01e60aec16084011ee20ffa0c9c19302ad10ae02980f3153e10ac1f48e3302de134c6b3442b95362a5454f83bf00a6265425c8cfd14ca10ac0718b7f097233f454f82f300a6314c6148a8d139611540598c5c88ab03cc15d82c108023dc41ff442b8f3e16a41ed8ffd1712061c4b0895316b61a341ce86eb068a1ec43ea88d8879712ec1e542f38f76038c3828053132a12e4235899f152a2a6c17985a9085619bc719816d203110ae3cf870519fa1c0465083db08aa328a179cc5319410bc617982f1086a40bc1ce43118622147c0c343ad877e2ef46178c5d0c9e0d0c26983ad193e01644e28a0f098a148432f421b963630f477d81d90109067637c8a6b16e104867848cfc80df1ed4037838c80a740c41df8053200a016c2be82931eaa025407f879f0b6e3fec5e289a10242067474c8ec0833b40c41df8053200a016c2be82931eaa025407f879f0b6e038c7fd8bc513420484063846b1fce299458d898f0bee334c3c381d91742049c0c385130cb2328c0008efb02573dc44c54127950e10aa090c0c708d6016c7f38293097238d44ac851f0ada179c4438a87022e03c41c6812b1315014e2358fb302422cac25c8cfd13de27b445b90310972038c67e89f1131e3fec6a78a6502421e340ec9037077e11ac5758b0b18a63bec58a8053024e04dc4db8a11086e05ac0ce84d31f35049e093821a962b40c40908b0b15d6263c53283bf08d617dc21d48b78f3e16a4088851f030d10a625e84288bef12e42358a1105e626dc192813701e22c92090c0e31ff640c481b878d0df207641df846b162a04843c6870d1166328c055851718a61e7c0c38bcb0bee4062090d01d024240c4071878d0df23a640ec8ffb206e0efc2358aeb116e014c02c8387056a1ed47b58bee916f3a642358fe709d203c45de8c9f070e10dc0268415082235f2090c79f0b52406c4ac851f030e2d34720900d00a6048428f8a11082a104415788b70421048621b819b162204843da500d8a3e256425c8b2f201a3f4245bc8b702213f461578fd09ed7105420886609afb1ed43304bef886e06740cd8b10962b038c3c6870d03b23fec8189037097233f45328d4f131e283c4f885cd026e2c5425c88b3194602ac28b8c530f3e409258ac7eb203a3bec53e8b15024e0efc2358aeb043613a40788fae962b1e7c2d489590ff63ff210dc3bf00a6016426983871f363dac6be80f1162a086c0c9808d17dd1e362358fb30f193a660e98e9888530b64214501f82de134a805c38703aa3a623c6cffb207211ac3c6816d20162f643cf8dc90a3e407a3c6cffb0f3e1e3281dcaeb16160e1a81cc0e31ff612e467e8a65187a263c52c89c90d62328c5e584cca06f267c4ce899b179602ac5ba503188d63ecc81850358b722dd2819c9590a3e197a276ca6509d940c656280e31ff6267c382899b133a2f2c810502f8686327a810c79f2041221e4438082a05b016c1df846b05b21314443c88718ca2ed2815ceef01921e1a6e4c79f1b9140a6507862d133217327fdc4b908d62a7c64c843108760efc0b58a1109a60e7418189610a3e197c7fd502785262b126ddc7051b7535c64198d708423198410884751c6927f64fe8c44a04b0c440c3502382da10f2589c5a9162610f2810c95f0f0d15461498550a0371f0c143901892af255c80d501f8d561a6280ecb45174619626a7c8a51a9d0c4628f895914ca283c6798d5b108e0c44088501b952a298c27a448d9062123280cc79f0b5219424fac2db13e9405e7be838ca02b0e3429f80530649404e5de83a7073d39060af8e408cdf19bc32e50118aee) (ReplayFast.packedGroup 6 0xfa43cf82a70a3e061c30583e706210f8e5d082f11f510f5e05c8053064e03dc81b8ac5069e00bc74c82a70f3e147c0c3860b06210eb62fd8e56869f03dc05c834f132a267c562802f15d60f9c64f8b3d08d610d21a7c0b901ee40dc5628053064e2bac7d743378ae617ba173c13300dd0aae3df8bb084f3111413c83e2854f16dc2d4805b0afa02e407b8ac5133e26744cd895e8473256428f82a70fda08e2153c5ad0f3e2d9c4af82a70a4908e6173884883272b8c529414b92c23bb205cc02f01721c146488ac4817300bc07b846b01721e7c2da866f07ca2f2c3c340878a960e340438106824f15746c34125881a052c33040b9805e03dc807879f06820f14815839280eb009c08e84e880d31e7c5a04059869a359a017c0590172049c034899501ee1e7c35180b914ca0164235802f14a6296c56081d90e1e2b142608075024a406c5d08193059a208480e8cf6832702e453280f700d226540178ac10325049e02d879f01ee11ac1e2823916362b142be80950b6e03244d082ab00b62b14149809501fe401445a88b319460cdc2898ba1030e2a1c093853f0bed0aae77d8f711d2908e607b8d4e84631fdc757412594ee29f42d4879f0cda1154503867d1ec901d605c8a6501ee01a44ca802f15822b1464a8062805f1e7c2d48059068a22b461787fd077e283c01740698b5203dc3cf86a3017211ac11887fd00d2263c3f58c3d14fa29dc3878075024a144c0c386030e8a281c59441258b521e7c32c8bcb0fe22c0c67e8d991ff901d63368cd314221152034c79f0b5208c43fe80b900b203dc2358345116a22cc5b383bf00ea0b6c16c806914822c4c508802e80d3263c3cf85a90ffa299440b86590a26061c3018b2916462da44ef8c6f0a8e1a7c155806880eb02e445280f7163622d44598b67158a406c2d483371742263c1df83450f3e08c43fe805908d608e41a288a515fa12f4214807513e2049467e90150fee232c46383d905f108e61a78ac5131e0f5c11c807516522c8c5888a8d1422193421b86bd033631321a7d0150a7e0014178832500ba0d3c5208bcb00cd0d3e5b385a90f3e205c32c85130f8a31bc0348c9d10ca219c1a7402f805e2ca21a7c2ab17350cde0ec81d100cd0be60888d82846302e402c805316160be45628aeb0461086e32c8a52832702e453280f714a6076456283bf00b211ac3fc8a0f203a173467e8cf7189a0bc409b89f10f6a086c0469015174204ec0c94327867e384a118c98f141e0c9c2e6833f04610c9e50783ac85f30e9c07b82f90b822f2c5ba42f99b1e14845ba83450b6e2b9a178c327066d02e61a7868d05f2016405c868d05e10be656284b51ee23b82178c3cd00b619e43cf80f708d60d043d883f907f635fc57982f1086a0be41858d071c8e2aec3eb83b30f5a1e823d8c46b1f662f2c5bd47a196ce2dea346c68d132a02e433c879f0ffa01641df8341005e299450780a08f1b22b47ee47118e3a2aca346c0b90cf201642358fd50f3e1ff41df8341005e2ca233cc5b70b6a1c621a8c1d701090d3e05c80590e2219e41fc83fb1afe25241a8834f00b603dc23583411752262c2be8ac50e0201dc17887a1165e0be421a467980b20d3c388879f01ee014c2358fb30cf2016c1a08e130f1a2b1473e868d0af91e864b68833127d1e363828e108e2302e43cf80590b521ff41df8341005e283c594402f8b521e7c59d802f07391a8e5068e3a86a30d444508d668d1b04fc4c5434f88d616dc2da8eef078a3a0c1a7839708621f5c015830b086919e60ec8f2c8bef0b3419240b980b202e41fc83fb0bed02e602c8053077e0d041d3839f1c2602e47d745f7877e0d0480945958c5a264c4db44a9958a075c254823b0459158e00980170bed016607b87f9141e01643cf89590a3e197c423856300b60f34683889f0cf20f3402c8959141e1fe428f865f108e341c44f879f068216542b987d1164618cc4da8a648cf32c6c5948ac5050a16dc2be45f787f63eba2b1ca0f0ff201644ac851f108e1e7c2d4828504422ca2290cb75206a16f427643ad9c26382459241ad82be2be40d640ad987e0e1a02cca0f00b225143fc848d01ee0eb42fb8995077e01644a28a0f0ff20d041fc83fb177a22b47fb839f015a0af464f87d7127620ac7238d070a42035442383110fa22b1438087110ac617ea1d6cc53075917de5078059128a1fe424680f70bee014c1a08e13015a3eba2fbcc53075b1fe44378c3d19fa263c4e385a70cb1016650787f901ee11ac7bd8c2f068a0cfc1a18a65193e17dc4ca8ac114b62b145468059185e0cfc1f983ac80b310d47b880588bef30bc19f83431f5d115e3d0895688572d9c80344018c6627bc41c4337859a0c8a199cb931e9507e67158fcf066607e43218d38857f228453689011d9d05ae3f486ca825726447e540f788d60afc5bf842b068a0cdc0b580f70686327c32e8435142230a46508a8d02561e7c2d487fd165225645a6412b825610020b5c42b08d63264218816b09a511562d48a650f3e19ac33c8b66866f10ac2fb82bf153e2dfc19b8e3307d205bc269440180b6328422a433781ee26541a2846b14ca30a46508a0f0ff22b146798343151a272c64f84351ee2016607b8343193e0efc2358bbd09a640ec1ff8059138a2c04200852108ae0cda2fbc42b08d63264218816b09a5))) (q (q (ReplayFast.packedGroup 6 0x10c1f28ae51e0611d43fc8a65053224941fd83f9070e0ec41d38bbd08fa12242418487132a2b0c5c68c471fbe033c0e684cb03f633646218b8105b6337c56341cd95ca0f943fc8a65053226544928ac31fbe010c7818475074e0fec1fc8bbd08fa122424380cf099615bc37c8389039a299462189c70786260c52e41cd93720f0c34889831ce5001e0798849109e2b0c5088a0b171a00d4623843509120fec1fc8bbd07ca2b9478184750ff2299414c8925074e0eac4ca8f0108fa120c24380cf19ea132c2b786f90ab60e245638c430632117423389831826297453e8006832f0f0c1cf40ef941e147459440cf9586084c22c818501de033c6e98197086a2c8c004814912ca0aec16381cc8a630e242988bb681fb017429c828901f9138638d8ac687c7138468680b508f233a46738b1d1a1d0ebe564895b075d0b4e1f18ac68417082c169433386662b22160c2c11585352e7e18ac497df2dec759444b817e2fba1a7c44b069d035e06b8ac29a572b244ac8d4a8e7f3ffc56145018a021cfa093c191024d1e8664f87a083f307e4563423984722b0a43bc1ef10ed00360068d2a962b20ac1c948fb889223ea2c7ca810b1d1a361b3868c8bef26442fb445593222c52205c34508a90496205812485e30bc456342ab8b520aaa69bc6731fc133de7d28ac8894b129456444d7943a135a127c1f5049d33664518f3c99af3b3c5644b9794b22e5c529454f8ce2153a22bca1508ad0afe15f8ac88f530fa474c46a38f521a8a5d1c8b3174501de45380768b4f06542d343c992c20f22669cff11b99331600e80190389007e011801f0389325e25e836a84673da411948dd91ba2b22381c8a10e050126191804909d1248604a8dce8acb2c8c1c7880316dd0e465648391127224c441887cf0ada17ec386805287230e4456444818aca12021c8c391106220bc4c583b7071215b43e74391992e0e44669882b106224c45618cc700122b1c0788a65136a12e40008931124224e43e4856d1989334e562878c998f10c458c843a998b19646634afb95f62b0a154c9ef0552278a65fc98f14ce2cca637c3e7165528365068a6118dd32663198662992f325c05985d4891718cc2454b259e1e2c9264bc0c91272325c123870d0bf5325e3338068990b02f43eb4c6f8f5213d262dc89310e118ee31d815f08d610c231dc82b158d18a631d862915b131564a08bd8835f29e45814157846e06bc0ab4c418c66321261cc15f1585305e37c8a6714b1020e0418ac683cb07944d2408388d6020a602cac30c5631fa5a7c3c500b63312426cb4f10992fbe1348c04847f0e3c3e88f52821f152c11f810e96f31e245bc878497cb076438286f90fbe2b125e6cac30f3e199c4304b959586199c6e24b93953e22ec5bacdbb173a325a5b4ca65110d2d6e22383e5160d2d265418e8496830f3407f4b3b85b62194274430585da0c1443945f59ab617d44df45818c5a16022a2c15f0869005e00b80110a8a12d41b4411f942210ca022c0c907860d0456282891a36225c04a8045023e38141c64b2599f62b0c67389551f012c563f78cda8abf1bcc541855e96270d5473240a3958a1ed41c68661014608ba585ca1f1735153e386854e86072b244a28a65141e3b3c74d8302960739b46c24b01958a02540424ae78df23362560c23720112a5e14287e8835b04ec0d64a8f959222b462044378cea10da048c09113992a1e5338a2887bb0f7456b4a41958e0f346c44a29917633224feca11086d18e65cc863893cb09c410a4429941a10a24dec82b1a3926d625a8cbe813320ac5f24071813201c41b749859a761c1c6ab8c1692f71934325822692bb287c76845e98aee25242f444c580ba14e426249578b6e0e4a4a3cac3089204d457c815f0d3924ee25e8374901f134c4074691826e09dc021869103051cfe278853d1a060d4c69e873f1a6e0d3a48bc4bd15d6050465848fb9422173246cc2d7101d231e5cc8f9c916f0d1405983a708a9227e0af844917c1221e54f88ad14a520e64c587da896f2b0c33384b68d43147c50786a084fb25647eb424b849609f43b14007921e0e0448b800688bf057c22f8443888610d2402c3c30fab134c42e47c588be10d22e3cc6510090b4e4db89bf05a6171a3dbc8851b690aa615489b88f6315cc7bb85e88d3f2bac34f444b8fc6112a250cd490941160e4bd858311f5023e0478f8e8d3b1a7456147a19c8e0e1a3aac9590e5d1d261f08bcc8b7316e45d3469f9282402a346c7550ea519f66fc8fe88cf315cc05c457f946e28c44f244818afe1202337cac9115e2d222fbc8071659178e56489cd08ea25243e641c5838a2554561458f95062a345628095102514860ec86f90425139e5408e2889832b0c1398c5488ab22b41e183988853251c6bb434f89e214f468183530a121d247278d330fc6139c76f8a28854f113c62d421f8b6e02fc328419399523d1207bc51d193903ce50784228173256428f85e280a729940c9402f805e11ac337834f054e03cc07b80b9054e0d3c54783c500b63d540299005158a267c4ca83271f5d03ce07b802f0172087c3cf83c500b6014c71a851f12b215cc0c380f3151e0f1402d8f5508d60c9c64f8438843f0f9c2c740f39422111c22482af0d32087c1c787f301e50f5e25184c8869f02e407b83d7132a267c562834f005e) (ReplayFast.packedGroup 6 0x1c2c2d247b792b21eda2b0c7f5104e244c564431d958e156c2b08a1f0a5e2ce2019cac500660c7430f4e6d82be38ca728ca651e0136f64c78b68961b00540098b0c84130fec1044b9f92822f6a179c2f3173e36f26e4c70d0f7e3722317c62f168d393e507840096db381c5b68d9482070f0c081475b8eb608f4562490f9cca243c7334e4187f2359a1bbce0f158e1d4c5578f430de1071e0e38376888711742214e3b959238ec00443ed852e0fb237dc6fb0f3e33a2669c59f0cad039e086803d01cd1bee72083450df6334c2788c6101660f0c1c94e4199a613c463085e10bba3c0a71dc4b90f91112e146844a9c530f0c19f83929c3f20c470f46fb99a613c463085dd0f9d04765638083078a016c08e86fa8c73196431c49f9971a10d21b8c37113f2025c546873a9c4b33ec4aa8de4952f26140df4903952e1a622c1c9030b0509fe4508ac884c709fc131446188b6118456a4b598376146c16e8847040a1b02301c659055503965ac8602811b03945134073958a0234039822c9c37265454684830de9384e3cb87a515ad35de5468d769c1336ec10b4b3f92b21fe459f86050a220e3a6cec01703d92b9e0fb81f30db52ab6561851319392aae4c78ae68ea72aac5568ecd1c3513a602d846b09d11a3650f8d9c802f0f3404a82d1002d142627885088067220c440868d00661d4a702c3411a3530ae2ad8f531855372e3fa89ed0b1916462c8891c910b1edc442851b0b211bde16d88070dee2b1a6b7c1df03ae3f145624373914235ba091c0ed1b9503ee07d812306e5365e6bc8f791b2e22726f2cd0306a518a60c8819f036a1c3431444738c4211cc7634ddd932a0fbc5b744e7931e139a042c0851c4937361a08fd29b7711d43e74db78e0a377c56246e982221ba26dac27b05162b523a0c46d1d110f5e415874082ab055457883d69adb0f0c6b64d6b8506194a6aac7bf0e71280e56488a10e6527fe6aa8d6a8dcb27fc5018ad681372b1c70688f51f1901ce039809b06dd1b7e6868d0f0dbe1b9456b416b8cce05aa6d2c3b7161d366602e83209b232654219433b867638aa6c4c7a5152a1fea2b8c1110ae1361e3828a589afb11ac7434d77950637da6adc7dd1961355e4f786410d49348e54684b514b122be45785a496d72c8c3524603997e180c2b849dd8ada17ea2b8c79b0ae126ee3fa81ca8a4b1494561480388da11ac4ee88031732348a0acc98f1f2104fe09f81588c7b18f47e444af88ce12ba45ec3890bf622f2257c4af07d916364df8b6b1375102611b858c841f101c204820e9a87147c3cf84571ec9165e4ac859699e729a424f8b708ae315c42f64c7f95862d9c507863718fd336656287dd186d3016561866b1809149628f8524962315245884cc9877e0e7215ac2b51ca132ce52f8c12988711b46634c3b95861e6461d4b0f8712319469b484b8a36148c1c78f0b161d16465c1884a8767193409f838707662d9c1c4855d0b2131064568c3c986f12f46584c1385321ccc488838e980f1efc3e187b909ba2b1215bc2b71c252ee63dc8bb88e7b1d0c137873a8e2b1c54522873c97fb05b47194afb826e04d42fc483f9586099c57d42dd85ba211c17f883e977b032426d4b4b868a22b45a58a0f0ff222b45de8961068a30bc1d38ac70cbe145c3738ca296971e9c2bb8b4a977b1e9c45683450aee3a4c5a5c3c316952d864a08b2a81732f443d3857716c202e25a5c9571c6903ce28b80f2964b063c2fd866c963b1b4429486c494e314ac368854c94370fec5834545937e33cc5088545158528061448f46939b0cfc4ab49bd942210ca45ec8bd08a926de5628a8b1fd52636459805292ff2294029493787a224da4b2cb83109d21360ad884d133a266c4af484d909a16dc65b484d8f062b144cf8ac8909332dc5624845915a014a421c34519422b22211c9450845207e0178ff315851c6e6328c068e0731041c742279ee6089a357c835153e17143818ac88cdb19b45a5413383a204ca348c071071912b62ad84ad071d17d6008800f00ba262c61b45f184ce32ca2f7c7b90e71151e0c382851bb913d64ac8a7114161e9427a4471897a3a421e0ce87063300bc56142c78a72287c2c2425384ee094c32841cd94360732161c97513790aee45a85f0854b06d40cf81371bcd07ee2b585ec839b25fc35741cb909a21420d3c3c107d9065e25a881e8293328c6db40ef85b6266c2d340e589e22c92067c1d104d231b2054cbfd14022b0a051c4d31edd024628f879f0bdd003624f81df1319001e1fd83f9177a13ec0548007001a0fec1fc8bbd07ca1fe4532847d0912120c2438995128a20bc4158939158e0f1475e8b43053211d404880ad1586038c50785f5136e0a94001847114ba33247be8a830b1e028a03ecbed158d003603e83b10fae0fec1fc8bbd0912003203ec3b100fa1f5a054c3fb07f22ef426d4007890e12241fd83f9177a001c0cb8ae51e0611d44e6809701261682003c3fb07f22ef4243800707f60fe45de84da800f065c1fd83f9070e0ec41d38ae5177a1fe40038ae507ca1fe45328299124a0e9c1fd83f9177a12244ca80ef019e010c57287f9053232a46a180a9141e3fd2054cac315ca1fe4136825f034e3f7c02187f9030624b4054813701ca26dc6e985471086211421a89ef0012052414c82bb071e0b0c0e58964819f)) (q (ReplayFast.packedGroup 6 0xe4c5d5873115920d0c1a28397157e11245618445087e2c9c13487bf0cce09ec1458db515e212ac251806f14d6049423a8575043224d420687f303862af2092c9611e0501be25184ab087e1114578826902661c8c092812f09920e1c1bd89f500dd01e603c8945159101e65648449158601e428f879f05f22a7c2248ac300f2111c508879f0b562b0c333866b0bf60b0217cc56d0c01079e2fd8597071101e61348079181d024e25a834106dd01e659e8bcb08922b0c1df842d175601841c9896105f210442248ac3077e2eac1c9809303ce15ec23a80790ba9104665482d1064e0ad45648049097210542088ca708be07443da82690cc2398410c42f988922b0c1df8bab072601844b08cad0a72287c415848f10be0be4223882b143e284459e8327159212e46538cbf1e96220c4408a6314be1aec52042f9995215ec23a8aeb08922b0c2d58d1705f1290634d8ad693eb05d402648199586112440c445f8b56074456480b90f6a117c10a498983b235d222fc277042110f61f2843c889b2b0c5078524880719c44c443b9833e0684387902086b32b2419c87cc862309dc13985e4804b2b241a08345004a0a4c5628705194100965648341068a00943828ca0804b2b241a1833f193e0d1402d83cd077200941dc8ac5159200bc5618343067e327c2358341068a2a7c5bf8431079610d422f844d14ca30a470d8b011ee22bc44c58311028e193a012cb1f1ad2031c012870f0e1a100c632811d189a0d6479a4403959211ac1a28343067e1c3c5bf8b1f076219642ae87ed174627d452043b9991e2b14564802f15860d0c19f8c9f08d60d040ec81d303aa35a44c580ad0622057454f864f0cba10c421a814707fe113420183b9075d323e5628095178e2c846474d6995920d041a28c3c963f2b141c38efb1ee10dc61b883531a322c7c2844d5b9a7207147b34d419f4639a451387471555259e1a98c6301d9250e4b38943127d0cc656382cd066134fe14980950166042269ec9c313921b1a5fdca0f17f5281e50388709a6f03b40318c7499e329940338cf09a5f1e7c39c4d2d92021b5c370489192be1e7c4484cf38192097a499c9330fd132ae47c87068f2712e43c943ed8a123d9a1e8c3d107d91ffe563896d0ffd2aae6a38f668e772b143dc873a9367113c7ec441b823e106c750472395aa2bc439145c7958a35243a38d5116090b9e13481d10f321da467982e686cf171c1c4436599562b221b1c9b11366197a1b0ca9b06ca0d8c1b083670d762aaa076c0ed06a6346458f8fb6996b1f8c6818d191c4a33a47db4b9195921fe453a8b9117ad1c5e54c8716948714f447c8aa10e0e290a425c84b1585200e231880296af2d5c7f141698fc605a2639ce311a5930e67188d2e956338c45584c379c5e34ba3a9ccb50ea5307e65a8e1c8de31bc43a944f39ad213ca513cd691af50f8e1f18d3e920f0f8c6a0400b87c6002a05ac0b51a7d23e605a8d408a7b02d400540a98152241a278c0a9144d0fd60548d3c86e313c447c419b89e214f2076c0ed11f105e6508846d0875055657e8370829b262c0bc409d829a0552030cbab1901005600a83f480bf066c014809d00c2017a335c66b1b91304e25a8dcc8e37304c56442a583220a92298c1b50e3514060558530869f14041a74bc9953e36c2592c99d183d29ce2238e36904b2094564420982c2082237bc8090ded10262048ac4926f0a4449b479d94e61e72421c341108526360d0898c961b06445924b01951a2c02093c709024d21de0dd887691730d0c58645a5916a1692314c9990c5118f64c9863c827f074c09f48a3818e0092129c5b704a504ae451812a905f20b469b4455905e22e422a4a97905631ca048c5770121293e2d48c74949b263c5a449ff99462d2238bcaa113fd1c4e38b87130bf1290e0df849493ff2a5c24a47e381da14f23c2cac51a921d1c4ff47258dda067c335862b024d06de534849f0de9062e0178c38831306dc0c4818b0a46389a385c141186d03fe4c78d2280cf1f8c45288ad0786019c5218a4d149e292445a88b3068a2ef44ab84db0186031c5cc87d70e16231c3c28cc7158a11b425a8d1b012a333416d8d5b1791022e04b87b90e4901c6045807101fd1f8e3f187c3149e29247588e950f093ac645a88b317311f8e4568f28858f19c416343f587ea1e4a163c7bf058d019e03388ad1e51019e5618a4f149222d44598e9500cd129e2538f8689431f8c25046978d2e2b0a047c3c5011d27e622789f89b2b287c6ca4c1f8c8e3342101c5850c8e1b1c1018c1e9d5f28f451c8b6287ab191c1ea44e989d22b1a615c3a7072d2f665ec83188ea3287c70384c7071d12863a884a0811f016c04749658ab625946154e379422112471b865e9b8f2a446e34e99943e3f3274ac5b50b6e13ea749cba3071115f602d857c96cb0d045b24ba78f860a1c5d34669973219a2412ca7510492a164528a850de93a462e08a9f05853a1606485b70ca13a0e0f881bb0f72192c0b54e5b8892057c21c4cbf9422111c4284b8394ce263c65f838f170633d23ffcac710561ffa142c51f05092b467ba8ad11c55230e2888f4a8bef20ac46185f686632b1c198832282f3134c72d406180c205e2739c6f316963282716c64b16152ce61f78496945b38ac7168ecd14591c2e0ec81d71efe2b1400088c68b4b) (ReplayFast.packedGroup 6 0x16a40f98570914f395456e80cb1cb9224672a8ab71cba390c06b40cb986e032c61c46d79036243c36b46179916185c6444883812a0f0c4c048819f2a361242bc55b1d5a0e3a3d5cc8b19123de430b8f628daf1b5c3d547279c1a2b1c47a8d448c1738345638cd50e4d04263058108883b10741b4411b916a046a414ce031c2e2b423fec8f51a891fee6af875b1ab90086011802102491e760dd81ef1bd91dd60fa81f71bd91d1600c801b02491ae656485530d711c9e47a8f1e8b23010c2c8472395c62a1238fc46507c2396a26aca8309a9158640085608e2737e47c588cf1871142e33e8a78826704cc6c242058cfa142a0ffc20503fe211a374c11f16651a6e63e806704a21a6c1c446d992961e7437546b98ade229c3b1469b959215bc3378f968d33062c719466b80c23192317cb23132618ba332c7f5138119867d183aa83d707ac562465b945a3922329c2f90ac6390225bc1ef096d18c668189668ae307d42b8461d929a2b0c63f8c050fde2f5230cc293183507ae14981ea879735241e58ac48c13032438c4607850e032412f46018df22a7c54341ad835a0e32047c98b011e0e1a2f9ce2b187117962fd8d9e8b3f2fd479f4597935e3ada0a5cfc1029515fe66a841081af380406b414b829617921e5cf6d079515f67b68fa2878311ac1e0457b87b204920f5c3c3158a07ac4c58c1a81af307c06b455199460672292c55d133d0abe157802c889b2b0c31b844c86a32b1404a84b506a113761f28c3089ab263c60b44c98c3a3b7445444c183de07cc25bc1f71705128e0648d7281132b1400c808887af25342cf83d6838720a40e1449990ae15b447788e088e72b0c1c38b8d098111be0c881951121117e4c78cf11635111640b806714b910ee5628d490e8e28aa216cfb7082b1efc63a44119e3e31a4639440d8e8e358a1e5cd5107571d1c73443a39a6635020eec1dd1b090e7e1e18f4681ef2b0c5078dc50fd203dc1c7437b923e395472c41058e3e337408243378aa22b12009c013001e05845cf43278f861ee411643019d2a2dc20e3cd0d1a1e07040e381c483f71e6c0fd42f988d6331a173c0c90b6e1ce2155c2ab15850b063338c2c85571e6425b427b92c20e5a039cac503d2011414483c300e500b6142802c84b3380c4674251958e266c40381a11592019c29842199506196a108c6f9177d080e5418e2c83bb371c56440c189e23d9c6bc869480f703040ee807a83cf12ec49b41c38fde2b820d9c9591e05051e561815f089e06ca099ce551c2904be231843a824b18c459a411996ba032c558410f86e2389467440d999f632d206bcf1f18e6032e7668e1680f30f1467f406f80ae1372035c16504ce097a018c0311bbe2b0a030cac9116a1b62018c06f006203240358061086501ae018806f086601e41df806b012a0a240648dcf159200c45d5839304b209445d585d5202211d4761857b056a32a203cc06b0512025409280c91ada2b24653806f00620efc1d580d101b215ec42d84d3070e0ad421d843308ce117412c8653021e126406b406b80de00c4219807907460eac03780310232199c3df8a7112c22b240648ca7077e2eac128825704b20e4c4c18bb30b7e3a4421d8c9115d611b4233845d1952131c578800105a20c9c15a892701ae11cc32c84b908ea017426a883d06420b9c2a9806b15fa0a8c1c040798f7e032433383bf0f3e01e45d5839313061354335870f0196000470f8388819732a42bd84750ba901e6037843300630efc1f383e90196051c0e1857b19522504018896100ae04bc4e280d50c16148c35c403197fa0f9c1f480cb1592329c0a381c30af632a44a089f50c9e1cc41df899507c200c43cf8133159200143f984a500f104ce333851f0b562b244a281330f862c9a099c4c7126a044419b407983a209a47614031959225141d8879f0b5638d469a8b4d0ffa1efc2b680310cca2fa42fd80ef174611bc1c78c3500ba17cc4e283211cae0c045498079141204ca018c4c7126a079c101803114c62a4c50a87fa83cf17ec237838883872b241f383e90196070c327894508ea051c0f3827704d2147c30041e787ce0fa406581c300c207444d241c381c2051c4b084750f3e147c300414787ce0fa40658125077e134c1cf8d6d128215ec06884750baa0e4a099c6410e8a278c34d89f7188904be04a828900ae0422092c3bf012a015c5e2403194ee29f428f85ab0dd234d430386090e8a19ec0188a0918b50466235902280df032403740798a3e16fc0f3406f88922b0c222843f14220efc0378d6d051201e4656842d175601841e5839312c2051c5648ca703a2324457880d70a3e1e7c2928afb02322b0c3938713179e24f45b841198b6a34d410884a30231035e0e8826901a2249c4c1819c80f301bc2be8731077e02545e2805700ba0a246b684491586111421f8a11167a2b2465381d119222c9c607866708ae09dc28f86990da601e41c984d3139e193431087750ee61f043bb818716e2297c30c4079979216d42188d4d1a6a119c08c406f967a2b245ec81d1077e01e41c98bab0e620d141cb896108922b0c2238a110f7e1e7c092806f159215cc561851f0b52199c30284c701ae1a6417b87f30d6e0bfc3698abd108e350c69282eb0afe28ec1554125877e01e42248ac30f3e147c1cb89610c0201be03c8e81077e))))) (q (q (q (ReplayFast.packedGroup 6 0x2ab41c448d3915a35c2441cae3088921ce0308388909b0b6c44147ab98ea31845f8856b1cb239243d588288ffb31d46308b031b1629e433e87ab8f5612823afc6411cc5188e2a98d2a8b8b3adc75c85c50b5e149c27b8c83097517b627b85c50bd9060e5618a73026a26a40c185078a46197a279c7f9141e40ca240c98b12410dfe582837f09010f5e4178a9f07ae1c347224481960a13cc3af86951ecd02e65638a1f131e2e2c28389ed12ba2b144058b25105e070c31186590172257c240838f0ab62f34297851b10e6377c4bc89691dce268c54a83db0dd61b742aa40c1958a1d1c6a48d3318c210ec69c8c0109e203040fa889c8e733adc31d461d9d7617143d9852d0c3911863dc879f154e257c39c44398fa6118421c4661906e21343308c57015116ee70687fd158d16be3d985c0805b2b0c2d9851f141e20ac4a685f90c6616ec2d7802c919f22742784807900e22a62ae8883943e0862426c3ab106d212e3258a1f0a721f1c310483f8a5e24a241bcd471aa22b147348fe51a81043e0cd810e904b263c3d647d5920e1c1a3e2ce4311c11eb653586f3150611123cece0d1bf23a5c0fd877e8f3320a40fd477f9c022244453863a8ccb37e472a8ac703f638043768119114e15c4332477d88821f1236cc6d906e11bbe6d483b317e11bb647a8c368dd323d45ae4079816601e2332c4fd0cc918be2b88a7909fa333c31746d998c6379234ece590f3a388a0b4c0ed18c605a234dcacf0c39163675c858c8d33383456388f5155d03966fc80e48cd315c472c88cd0ad619965658da90a4e3ad41ef85ed9dae17b231dc8cd1b5218be5658eb50c3b149c76b84f70bdb232425d45059cd614122f4cd031a3114b62968acc8b8b14b476545c19a4e2b322c6cd271d9515fe72f8e708ae3397455b456b9cba39c229eca99154514c629e8aa08017002c55045279e0a234a26acf05151112ee7828a7a873325844918398896f147c425415191fa34b204ec1510139069e25d81a68923004444141b383662b2200ac34700290f460d08530844f089c562436189760f42054c361015108260f08208889b06544c643f78b8a2c32093c19f024d0fd633a8bae876715fc305436186e20fd21a9c3c31a7d05a60b4835286772c8c332838e86031c7455a429586763922143c961074e03ca0fdcdf91151046e5718526822720ac77640e59c02026c72440b9964a2c3a05bc113016e02e456480e501c62b0c05f8e291112112a072c0b91592044c0b6828701ca046c0fd8ac481cb03941f483e7016e044c05c80bf052a0f0c1438301158e039405c8ac90226001c4ca83b3133e0ec44168783128219b402e87ac852b2b1444184d306c10a1e07280b701722b0c1f4829481732b2405c80e30172044c561884d159215dc3cd879112b217b40d98825040e328c14f862e81732b2414380b915922b0c09a82870b52039459e85770f36044c77a883e876729ac39289fe8603044c0b68e32850f03941f38ac907860a1c0178ac717a20ecc5d1872512bd0a1e08980e5167a2b242bb879b1586213409a8ef5107d02de5648a6b0df203944ca811302da22b41798df107f60fe42448ac5050e0c0405b826904bd0c0607286f915920bcc4ca8a6b115a37c42448c49153e0c043cd8a8f0aee25242f487f7040e1f3414f838f0c6a152458041fb84d202fc5b940e581ca0fdc0718ac882232b244568bd681cb044c5618e19089a2b0c089816d09aa0a1c17c8b27158e263c5338113109a0fdc0b68571096e124408f8dcb01ca044441b81fb0ef912461fb8571131e299c089816d19822b1c44286e8889b113408980c91c520f0c561884d09aa3d5c576849089ab11341e1811301921be45628843072512960648718889b044c561844d019232da226cac502262a7c26a815b1585106608f8bde87ef0fdc089816d08320a1c5934419822611343c08ac907ee03240b68ac50dde1a64563878d18ba1064739869b12b220b407944199586112472d8199055a106434e444d8226113464a83f6889b2b24562845e87ef1e6c08983f7109a1dfc22643f782260fdc064849195922f4465b8ac287ef2b1437688430226032424883f715862cac2b5449187860e4a1fbcc3302250d861e1839283cf11a40f34295878622243ea41a7852a069a089cac902260d840178ac717460fdc37380aa87ef044c1b087990df235521b0cac906c22b1c0898a670ff22e8c1fb436186c218740128c2e87ef1be44ac80610cd10d8656181130df2187454f85c107ee2b244c785c1153e1be417988ad09221fe400383611422112431d858d12861b62248c5c1153e1be417982c3000e124456341138c3a12944678095052602cc0818113159240145638ba30dce02464ac895f0121129656487f911de0d1425248ef8c3a233c47780b3012a0a4c08180dd17f123be56188cf0c3a401454f86f915923104456898f14ce2b1c30e882b1786335c4a287f9000e3f7c58348e19bf22b1c70688f512e5046e392811b005e2b1c5a28e92919f2b24562861d0df21e341e1884310b902664a280989153380404d48579dae229c694462ba04e323a30ecac90aee1e442658ca3036505ae320816a87672b14149851f0df21e6c2bb8a6b12b21e4467c8ba30eaa16dc1c48f570c560ecc0ea8b108bab215c563456b8baa283c2b5861c8ae3) (q (ReplayFast.packedGroup 6 0x2b0c3cf8667070a0f4220fc36f15890f4662f8392835f0f0c1a088d907de025425a836905b6225c53280671bbe05040d7898b162a25643fc83d11d361edc0308abd161e244c314838e86df09445638c9100ce1fe44ac882f14ca3a6c0308abd16ae08165cc893680bf2b24532805f114a29543fc88f11579017e5648ac7002a2da473b8a6518c2066c69980b5021e26142988d3b0b8e140c34c8d491aa22b143a38e0d1caa08145638ac9002a2da45328ac500be0dbc5618bcd0f3e199c62f891b1e6e294c52a8a9b152a107a102cdf909e623d44ac87f91d2e2b0c7218b5d1e3e01846ef85711ae639a40fd8e01114e36a429a8d3318c2043c69d8d491aa22b143a38d731cd207ec7248e5919f62b1c56484f319d21424561882f1dba2e8c5cc8389126e18a4163852f0ece31d46c580c1040a187220fc66714ca287c26383d513b229dc31086c70a6e19ec684890b0ad20e3a1b7c14106dd0e162da8a9f176106be1b78df3153e2d8a02fc01518c2066c69980b5021e26142988d3b0b8e140c34c8d491aa22b143a38edd158e2b247068cfb1d8a287c5b487b31b5a39dc72a805f159236b472a8b691cee1ecc5328ac71d8a31840cd8d33016a043c4c285311a76171c28186991a92354456287471dba38346ef8d731cd2335437489930ae206bc5648015158e2b146ef8093152a2a6c7068d3318c2043c69d819b016a26142e38d491aa21d1c6b98e6919aa14c428186990dd236b41e18e550f662da450f8ec519f6107c674879f0cce381c0318d2f18be31d44e68f4912361b944c08343125630a41c28eb7136612045aa441f9c8638346998c61021e34ec0cd80b5130a171c6a48d51158a1d1c5638ac91bbe35cc7348cd50a62140c34c86e9132615c473b87b314ca3b7467d8509013636a429a869b1b36107c72c898d084e31d20d7cdf909e607ec47a882f12b21fe45d18e0119d2229c6d485350d36366c0d78c75058e01841c441af99f631842848e771c1a26340608e431cb206ba02fcac319ce2f344aa879f0cce13cc26385091ece317c3b38fab1236264c5f88cd50dd230a472185711b522a3429a869b1b36362c72c8e49105234e402f8d72835f3cfc0d744818bea2502213c2c7084b20bc4ac87f9174621ca20fca65143e362c36b882f12b21fe45d18061173237f41c4409b9a662fc42b58e651cce308472c89190d2a25e47244093889a30f45b188b51731017e0e887dc802b2b1c564801500bd0116532882f12b21fe455e806109ca0d9c50286290cbe146c77f4015958a075c0338a6516ee1f043df87c3078602541a084b5044e0c9c05380451db612040498a9f130635fc063801505ae12e449d89051579024e0338a65088a23c43fc8abc808b2b1425a8095044e19340eb808906820f0c0338cd1143e3a546098093008a3c946ab89e112d2000c56f8cef147e15cc3c388ab0f99017e5648dad158a2b24532809b097a3d3c27586910eee1efc5bb87c300bd0dbe1e1844f18f224ac46c8f6e80bf0f0c20f8427084a203c0638deb1242331c02f409b95922da43df8c750f5e1f047628dad1caa0dbc54a87771ae61b9472a8e0d1a6631840878d3b033602d44c285c71a92354456287471cd2335429885030d322b1c37489930ae21ecc73b8edd159233ec30b8c19118a10ec701809b114e36a429a869b1b36390c60c8ac7143e33ec7248e591b162c0c48788d50dae29e4375888d0b7621c45078ce886df2b246d68e550f662b1c50f8ec5158a02541e18b691cee29943df8c7516ee1f04630819b1a6602d408789850a6234ec2e385030d3235246a887471dba38346918a53089a3d3c1a2864d06de3f4c7648d570d4a22740468fab19aa1ba43328e0d1a6631840878d3b033602d44c285c7158a1d1c6a48d510f7e31d45638a1f159229946918f4f0c9a3b2452983451fa6355c44e808d1f56335429885030d321ba467d86a5116a11346d68e550f663b145b48e7716ee3b7460c8bcd1b2a377c6748d730e4e2304701809b0dda392c3348eb7135e18945874665871e1d9c2b98919156619944d689af0c4a257c5de87871dce254c41e46659d6e19944668acb177a149c6b983df1a7212ec701882910ad1b967068d3318c2043c69d819b016a26142e38d491aa22b143a38e6919aa14c42818699158e1ba44c98571143e39dc5648a651dba390c37281fb105220bc4ac87f9174634e4030808d0712322c64486290c8e184456f46e58f662b1c50f8ec519f6392472c857f1b5214d434d8d9b1b162c0c610890f1e223d8c3b388d50dae29e40e286e51ef2355c6b085bb10b2281c674485790ae232202fc05f08611e663cc8e489327390c305498d9a6631840878d3b1a92354456287471cd233ec28480c11c06026c7218e48930339dc76e8e0d1a6639543ce8e430c1615c431d8bf10ad630847888f631cb207147bc8e49118a25e621d88288dff395445385710c750b3e56284bd012a0f0c37f8c97059e2af2240cac5012a0f0c46c848092d30254609896792f6276a240c4811e491a463df87c3172e294c1a283c3012a3d3c46c8813027a262c490869102051f760648ac5078602544b38df689032b1404a87dd0901259e32680fd0d7d252e386870f17462c3a4a1c165127b256428d8e2718f124de50f85851d2524a650f864b0c41248e1ed86bc91df) (ReplayFast.packedGroup 6 0x192c310852b0485040608a8101071912ce28f879f153e25341dc89a1050a179208bc051022e2d0208ac1151b7d04966998c611e7e04943ba83d9154a3e4a046ce0f1c2e02321b7c36f17e912b61e282d9101d0a466998f8b052238aa240cee50145116e4358865127d0a460108775052110e64b1896f0b6a156470987af0ca1109e3e087af11a9108652f8f30883f1ebc35d436f83e62272188c475062104966998f3f00421d14092864306dd06be67d81ae88233c7c20880210e8a190c73443c799f60f1a046cd3318c238ac0fc8775011a22746bc857a86df35e427142919aca10ea0a8c1511591098e6998c211e2205446ad425d9a66043c69d8cfb158633a4284883680bf07e402f8e2a84172d7408c832f18cd06be79f80210e8a1dd46b28643145e322c6448d790c222fd20a8c7fb154a33b205cc01f19d901be4c5806e81173c6c1c7405f80421dd47d04045958a1f0c3df83c3012a262c793401595922b1c00a87b9017220bc02f88a500ee29940e18ae317322c3c68586290c8a2a6c26c819514ca22944ac8eff0dba011202fcac71592017c1a080670172256441780150e0a0f0c04581df01922c540a886670cea1e04561826314ca1fe420f806b07de12c4148849700c22af424d849d15c62e6421c8a5d165a0de416d84be82a32b1c1e1834101922c540338959105e1c143dc8a6509e61fe45618ddf02ca09740308299157a2b8c7ef8c7881172b1c564805f00ce02e44ac80150116199c33a867114ca1fe420f83ef02a219c4128895e82a30544523876b0f622b0c4ac84dd023e19ac10541518cce1c144d183ef1586019c4ac8b8f1c4e17640d9408b8e0a1ee421087b90e0a2d8c5238a3f153e3abc563834100ce256474a86510ff20dbc1f781af02a21c140b3816100c20f0c27d8d7f01860004657808b161d0dbe563836f04b910865618e951a5d107e38287b9158e080c541864b1d2a094422f8c130e7a32345cc876b0ada081a0a8c7f912b2047c776865f0bb2235a02fcac7002a017c5618ac9017205443cf89590a3e1cbc1608667105e1c143dc864b174614942ae84d915b21e0c2a386830fe6197a0a8c0150f72017c56186670f3e2b1c56480b91d0a256428f872f0e0a0b0441780630786287c3258ba517d62e8c2ae84d900ba2b6408286830cbe1fcc1c786110cf1017e0a88ac7002a1c14564841f0ce21e04226805e883f2b1c564841f033e068402f441f958e2b2400a81510f721c146ef825d083e250c0ca882f15c61ee4382825d07861fe45328a1f1506192c22f884319c63c0460884d90e7a2a6c4fd87650959107e0b2844907c210ca12eca1f1fdd05465638ac9105e00540a885a504ba19c45cc8ca318ca3aaa12ecac7002a1a340a8cac7105e00543828ac902a219c46518ca0832b2a5427a4151817237e47068c61033634cc05a810f130a35cc0df8e971a7633ec5638ac909e633a428483d103f6380445388f50a622aa45578b5d1122256441780150e0a1ee476e8b63153e2a6c54a8e771b5214d40a885c50ff2287c541864b1942263c5d28ba3116a379c4d889af13ce2164431885082a339dc05c8c611a66043c69d8cfb19d214241e881fb1592390c72a8cfb1c9239643fe8d8b0dae343a05cc0150e0a1ee40a880b915861e7c3338bc918be13ea05ccac7002a107c4ae8c7b158e2b2400a8705083e22940a8895d07de331c236844f18f239fc6f98a650f722d8c54f8eed1b86258412780b90582065205cc41f15922b1c00a8705114a054453287b912ba0fbc6f98b63153e113c63c8e7f1dda258454a8a9b198e11b43f080091c7612e455e83ef1be613ec05c88f304ba30543cb85d30bb2154c370852f108215520cacb6d071d054600a841f158e2b2445287050f72109c5648015083e01dc563815118f63a24236819482a32b2400a841f00ee1c143dc81511a5e16c42104151889e005420f8ac7159201dc45287b914ca25745c98b75150a29fc63c8a95132a1d644cb899915c60584663888f12be14dc32886c30f2e054455e84b901720ab2213cac30f3e199c1608c5f14ca2f3479b8efe884329943914195964a192c74c81950b45107e20f8ac9002a10847cf8a9f08bd108656483c3083e330c1a080150e0a1ee46978ac3089e117c5238983018e030c3eb8df30fc2223c2108ce3195d10861b78fee883f39545638ac9002a1c143dc8edd1c1a34cc630810f1a76066c05a898519f6287c325845f0f1a210c65087b3131e39dc45988b51d322e640c883b7154e18a479582c707862fac5618ce90ece260c2848ce31ec23dbc06380c31c8635cc38b81bf07a21a6466a86e90c162acc5f883ed19620fc42108cc687db3b1439085970c750f4663a8d410cc2322c6448d790c221a5200acac71592252c00a43c79586339c4aa83ec802b263c00a40b982ce0f0c04a80a312560b5c05c8905127502e67b787931579017e532882f12b21fe45878ca30ada1f2200ac01500be02e4561879f0cce0e1462f84fa86cf256474d80f681732b2400a805f07a229940338ac5158e377c05c83c7105e25643fc81c300c20d9c5cc862916c63bfc54d8a950a5e011436e854c81732b2400a805f01720f421e3cac509660fbc1e38ddf03ae113c6f98cc718f22d8c22d8e7f153e3bb459c83a1012a1aca1e8cac5158e0f0c1a0841f035e))) (q (q (ReplayFast.packedGroup 6 0x2b24721813314ca1fe47248e5906c3362c7328c2104c6049c2cf434b830e33a4630808f158608841b8819b195634cc69d85c7158a1d1c6a48d511bbe35cc7348df91c02307c47c853115521bc408c8891059e0bfc67d850919821ecc7628e551cee20bc76e8ac91c8629943fc8ba300c208141c48c750c52153c0608e3f114e39243bf8da91cb23adc29a841306c6362c19ac51b0ecd0bfe1e180250726030c0638c551d6e2b141498ba102be11ac750898f0f663b1472a8e771bf23b7431d8ac91c8629943fc80d70a2233b45f842cf958a39e40a082d9068a24ac2698ac9114629943fc82ce840b1efc4178539174608120a2c13b02890bd623383608443023c0ca8ac8835b2b1c6748ac30a1213e467d8d791ef211ac02d811d052606b20caca81131e299445286f4830f061c56384f31591061e5648959141e147c3fc8847011e29943cf8755005e06541e186670bca061c2db85b1194e3a3c5718e9b03661bd417a82f7066a1fa40ff889b083e15320c3cac912b2283c28f87f9108e29940ca83c30cce1e7c2f28e35030e0a14110834b1a4a0bdc1c78e8f0d6e0bfc449898f16de107c74245838f86327407b86a90d4e001435b82ff103a1a922b4cc3b193a1aac00a45639592229453286228a8b14142094533941e1fbc43c4523973a295a261cac914ca237a024c2d90091121e099843d9b5214d4209cd9b0d350f2e1df8d8c876b3c7c06b80210eea35941e543af9c1e3efc4b94379879630921bac7a70c6e15221adcac919462f5a15cc2b907250b1675b8ec50f661e7215cc34517ad09fe3258a1f0d9508fe2358544829b2d9c1c48c651bd1023e0478ac90aee05320c1ce3b0879055e3e889bb047d05160988156824f313c564408f811e17145a8801502be1cb2047c145158e2b2404781270b8a005456284b50682019c0af89591cfa3f4c32681831a96000c50f8e9b16d5060e4c789591502160c26f8c8d08da146c7138434824f051456485c5011e1eec00a815f158e13cc4ac87f90b52263c532819504a207342d28a830e0a2e642998f1d07121924261812713da27a44f58183134e2cfc32f87971c26146c30f8f1506b6323210cc7f914da27ac2a241459592023c2e2827f06820efc0a285c5011e2b2413f83410ff22564532806100ce1e3454f8e1f158a3bec6ef8d1b01de18e20a2c219192205141fd83f91acd051625a84a500c60e740338cc70c36002424e80fb05720b141da83af028a340210cc341158a2a0c10c83fb07f2359a13fca6506ea387c13f437586ea0fec1fc84871acd0dd603389590ff22994399890111fa2a044c785a9198e310c2e986230ad218147288e1315361f2a1b7cac50e0a162a13fc4551a29090e4f78ef08433331c2368ac50e0a1eec4c782f9198213d4394864b0cea2e644f18243023e1fbc5ac414d9592019c0d9408f959225643fc85c5043209fc047814d158e057c5648959160e04fc71385230a36391c1a68ac90c36263c03384131d362c8a13fcac9158a09fc1fd83f91afe1e3213fc3750b8a08645648ac702be2b144ac8b071442389c28d8378829b0fec1fc898b159212d42488d7f029a299443a836f08ea09fc5a1408f8526057c17c805b0ac611ac1fc808f1d42262c4518e47169e148c0d6865f02390de6564898f00ce17aa1bac3410b8a08645628ac90ca61e32171c64b12b21fe46eb8f5b1aa619d44de8b58843300541e28ac912b21fe42e2898f00ce29940d9873308ea0de45648067036611d44ac87f914ca1ccc0ca80150b8a23f41718ac9120a2a045328067131e0f141a084b519c622e4476837505a22dbc1668b8d1bc2000c3da821308fa376c71e82191bdd0b8e540898f158a168417187050c9623ac50e8c431162277c375847d0eae084a1bcc34119c622e43088017136a34045c682db059a0de4221861708fa1f5c10988a30f69185e25a861b198e310c23382190d6518464c789590ff22b14382878d15061ee43258719018e1f5c6638c431bae13d41218b5914222e3a171c98f158a184410c87ef05c6336a308c589173213d2301cac50f72192c50f82428beb37541c745e58d9a18cc33386a08bb32a3435e45d388da2e2a215cac30f3e2534507851f08562f522e2cac3141e147c3cf8ac900ce1fe44ac8a651d36211c17a866701ed16fe54f85bf0c0511a656487cf13ba0af20d3c469034d0aee1f38daa8213252446985a90e1e0aec3c5403b821200ea13ace651cce09d413883808b4739545f8459796fa359a278c82b07250dbe149809509222b0448442af9586147c15741f99c1e37e40dc8e011c2e31d46998c6103f20dbc6bc84f086df34cc63083711a7635446fc8ac70a8e38ac278877506dd15a63028bdd04ee15a20a8c1511cd115ee11a89e48ad311d44be455992e222ec1d645479c1e289c61281f8848b39643a28e22837334cc63a80ed1a76354463085471cd2289c00286431ef213c2054cd3301da34ec27c80a91a8239a40dc82448a8f03b469d8c611aa239a451387fb119d14ae2558dc086230c4410944f5958a1c1456287b90ca913ae05a853086ff24ac772870a819716d43cf898900d1017e699819b016a043c4c28d471a7635445628ac319f633a4284837f1c1e3a5c12e8e011c2e017c0654325965e213419244e3833e1c2432b44bf9952197208acac50f8e) (ReplayFast.packedGroup 6 0x13cc0d68ac28223044400a80290c56007c0ec88430786055c0af8ac912b21fe46508a65174624f445a8ce3161e27ec31481271a4a2c8c2b0838e82af2b0c2798ac882232b2466087f909e60fcc5614101803e096c0e88ac503b2210c1e183928053007c0ec80290b6a04445628b930f72077c0f18d2f15860404563864b08aa1624545873d118e2e640908cc70fae059c56383c512722b1c4a68cc71d421f5c1d88057117a009c31e815682432b14545873d08da11ac5f58b5f1646200a080c01f03b200a40888ac51726077c2da87b91a5e2b0c4ae8b5102020052088c029003e075c0ec84e682030fbc41584650b6a2534396815f0cea0484561879f055d00a600f81d9020204440eb8ac50f722b240d7801f02222b243fc895903ae2b143dc81e1020207640d68ac30a3e1e7c50785e509e634bc4238ac70b6e3bbc39a83c51d3a0d340148cf718b106be4ae864b15162b1c39e81af03f212244c78c4305c6331a0fcc653090a0be20d7c7f912b22b0c28f879f141e199c697884701ee08e417541ad87de2d44395801483132b0c28f879f141e199c2fc85691e72194208bc959114a29943fc897f011e16b424c4111803e07646d68ac88203007c0ef81951591023e2918a50805b3b143d98412803f007c088808f005a1c1400f8dbd159100b600f808f153e0884630819b1a6602d43c2802d158a377c6b981bf1a92062463a808f06c2007c2da8a9f129a37e41e68ac91c861f3c4568a650ff211d42b9856d0986040454f882f12962112080ce0f1d2e07ec16780951d8a1ecc4c78c410fd6108477d870d14fa11a42fd8ce9035a34747ef837103f206e40608329076a040416d82cd01de1e8c5cc85151976222c10c8116820337e40cd8d33016a1e145628ddf1ae606fc7078e971c02229c72a8e491cb213ac55486f10e3a224445c809516fa2e3476e8d4909d206bc17a84430c5e10cc0808eb704ea083a110cac7105e17dc32c8c41159108665028e1283f7253456488ad09861f3c2b68a650b6a2a7c0fd8a9f159216d43e7856d0e1a17ec68e894d115a130c3fc8361057e238c58486591732222c502843883f7211452b883111ca347208bc05d0f12179c3e187c10d6a0f6c08b831b151a1ef20c4c01f011e07ec54f8e1f0e0a062456441fb8f7e007c70f8c61033634cc27580b5005a023c1b08a9f129a37e45628d490f0a1d1c6ef8aa91ae60f5c03181bf158e383c67486f11d2e0f341b88d3b1aa239a4700820b1c2e2b2472187cf115a29942b9856d09862b8c31c86f5036a2c245468559075a0b6c17688911f0625dc2ff84e91b020b3c6fa8bf519f63b14715850913ae274c21d8edd0d823cfc36b8100831322b445784ec8203392c72a80d717e20622016c01f0b6a25345618bcd0a3e1e7c5e48a0f0bca199c29982851a6a00b456284b3120616fc56380c9000a1fd41e6842b05121c3c08083850036160a0c4ce3914f22a4429a8544830f2e8c3aa8b0e82871e6c3c8857714d62b0c28f87550dce0d9200fce77011e37e4630819b030e2b0c674837111f214c41108e5505fe1c141b08ac91c86256453287f900c20864699801f130a2b1c7068015155223d4557871d1dba1ee44178ae3047e35cc0df88e10ae20a94721808f04420bfc10c801f158e23d46fc8c610336061c674837111f214c4699898515523834557871d1caa2b0c00a823f1ae606fc4708571078620bc5648a6512b21fe403087b9184634ec1b087051cee1c7c75b88cd0f66210c58d8ca11746338c0c48a9b19462e6463a862904fe2fc46d4834b1b16396472481fb074606e427c8d471ef212f40a1829304650a9640387b315062c6c3258b9904862a6c56c827f17e20fb213fc6d70ece14bc13f423f81920a341338dd0831314e42d4882f0f722b0c0af89590e0a32843258ba319462e641528f1d031209fa10ccac914ca25643fc80610aee1e442018364803f0efc0478ac914ca25643fc80611c860d8417f870504423954630819b030e33a41b888f90a622b0c73b8df91a6634ec4c28aa90f72107c76287b3131e210c5418b1b1942192c4ab839315363b7445984a301922e640df8f1d0ca21bc43cb871d0186031c02d8cfb0a1208646998df918c2035c1d183d1003e300410283ae843315c40e580131282359c62182d11eb6049c0aa41cb9d6e3c0431d88d517e1016e4c783bf0ff229944ac815f08d639b410c823f00b63a847808e1313de27b41928899108e072c28a84b7167622a408e441f959225643fc818715860fce16c8463198e0fc41f9898b1ace0f2c495805710223a8428389c488273b7473b8e330e710d865308a0b1b110d2e2968edd0e3e149c75b8eb90bd90bfe17f8a6715922f5c2bb8791116a132c1b242ff9bf231840cd818719d20dc447c853119562aa46a48ac5044239545618e77011e34cc3a38d3b0b8e35443788ddf1ae639a47008c1f0232224417f8ac703f600544538bc7052636a47628ba10a6a1ecc4178edd08262b244ac8a650ff22e8c72180611c920e2472c86291f0904ce4538e491b52396429a841306c204ca17fc08f030e2b0c11082cf0f663b146308ce906e2066c6558d331a76171c56287471a9235446ef8d731cd237e47008c1f11f214c455486f10232224472a8e7719820bfc67d85090696383c70b8291114e36a429a8edd0826)) (q (ReplayFast.packedGroup 6 0x256c1df83411be6310c66384f508ce11740048e3b1922075c25a84b917fe31c42b984a701f60aa43998dc11d4e09c41c787df00063bf40cb43659ffa34121a7c34f07f20fec6bf434f869e007c1a08395160d0d3e1a780150f4e2b1c50f834b147e291c52586671d2a35bc1b283411ec10d962f78651158a13ec67183c30f86304c25a80c3018e33644b3400b87c6002a1b1c90700150a161428906869f007c561844f069e326c50d83f91afd06c6561803f1f1204c40d8434f86962b0c00a8341149228e427d8eed018e030c56489610fae15dc71d8cc686970d2c22f8ac886970d2c1fc83fb1afd0d2e1a58ac5034e0d0400f861b093a126c58384411dee08d41a8434b86823d241a7879f0cce0d2c25282ed15921e1c3c48b7b12c21f045628a45096a225c68d898f00ce283468282af17110d2e00a834a869f0d041a783f907f63dba1a7c01f15860d3c17683a115921c6422f8341158a186c25a801f089e0bd40618ce3002e1acc5c68bd2869f00541a5c3411e921be47cf8e74852b2fc42b58e651cce308472c891905290d1e06485f0866b15f41d58aab144d0c9661086d70a7e366436042d3958a075c14983cd096a0b4a191cac503ae12d46a5413b958a04ec204822703b203fa17fc96f09ad09f64528a6504fa2ba217cc37d0f690bb61a08cc885d7256c776425984b2196a172c3eb068e0ada171c3791c4508861108e2104490b7636f89151b010b467068798859f25244ad880c858b217c5a984c6857f23d471142bd95861fa4245838e854f0a9c56442a5854a388a157ced915910a9e3fb891315790a961a784a11c0611da148c19109c50a160cd86d9021d09fe06c87e30c6109d676b84d484b73b5c2cd42539dae400a11fce03183d08e676e852684672d742b84225956215c2111c71d0ae108865588ab484333db447b4215932a10ca107ca9f0725082e3d5801e83f728bc2dd40458f7201120fcc367159107864818ac28397118c2e941638f3e179204ec163013907060078490835f140c34c41698e2e1a620abc131042904ce5648a751df1049e561879f10c22e5477f408b81162b22092c3ef054d04666868d0f0382208a042c3270109044645f89970de9040636786d3126502360b4810e81070f0c2278c7902ce058449588d9014501b673c8343079a02541bf405f85b20efc238405b958e21dc5fb40338c82287c0f981ef1aae35645468fd2805b1ebc56b40298012331a00fcac9003e1e44265835a803f00a400f81d9159200b40eb878d158900b64568a9f187900a6014802d158e0efc080801f03b22b2404188430726096c03680331586338c046805b0ca6184202dc01f005200b4563810101060764421898f1592338c04683bf0726031c6fc8e0f094631840cd8d33016a096c0198ce906e226140df8e9709d613fc3788d3b1586117c76e806d15361ee453287f906c21ecc7628e771caa328445a88b31732094c62f805b0f2e33ec28488371fde017c1058891188625040e5408d83a608942cb40839bf200a473b81011d8a1ecc0168ac91a92007c56281d103ae1d1c7078c61033634cc05a87851ae606fc74b8ac71dba074c041810f1a76354473484eb15521bc410588910222380470b8cfb14ca1fe44ac8e55024a00a4630819b1a6602d43c2801f158a07446b981bf0e8e35240168101158e2b240eb81d30106043c69d8d511cd237e42758aa90de2383c74b820b1122380476e87f912b20d843d98ec51cee395428f879f141e018c33388470bca31d404688a7087a390c7248e591b161d9c44d822303fe0462092cce90a120a447218132822335cc6998c61021e34ec6a88e691c0233ec7078ac71586339c1e3806312aa34e42a38c75024a0442037c06f03a90466213854c81072b1c041802505a2359a019c7b912ae34ba016cac909e62b0c3fc8959020200a400f81d906c2263c016801502be046422f8a830c961ee454d86bd124627ac09381d70912180c39e8033023e146c29782dd0aa9049e10182db0c96263c54186bd03b2210c4178ba30ff2256465088b515b2269c1e18ce30cbe0da428d82250c05046656484f3158600b400a88f51bf231840cd8d3309d602d46748371130a2aa47068aaf0202299469d8e770052007c5628d490b8e07440eb8b2103a61d1c6a88e971ae639a45ae8ac5052602540af8edd058a112444f865d160e262c0d284db1c3608a2016c101131e2b244ac8029003e07640168a831086080c16d8865110a180c1128cde805b3b740808ac9174629946fc8c61033634cc27580b509e633a41b88985155234ec56187f912b21ecc7628e770052395400f8ac51a92171c0e881d70e8e35443788d731cd2380460f8119112200b467d8509024e31d40608e3f0e26229c21e8e4300c239245878e590dfe18a42a78d8b1d6e1d9c28d8362824f29943fc895900c20812016c02918c2066c69980b5159213cc6748371130a34ec2e3801f158a07446b98d491aa21d1c7348df909d62aa43788e01183e046444881d702022e8c5328ac30ff2256472a815f08d6390c03080d7161e18a43fc8959005a3a845f883350cbd0446453848682030404014801f03b2044456383bf05b2118c1918ac912b21fe4408812703a612b2093cac507e61fe44ac8ac30a3e1e7c50782bd08c2199c42382e5112a0d9a088c1111592) (ReplayFast.packedGroup 6 0x328c650403b80a602e401f8705108601c43cf870101062a6c54a8eed1e922b244b08ca100763ff46518cfd119611ba041c05308be2b22038c3c301720a4c0d38053010a02dc01f870510862a0c4c787b318c2066c69984eb016a007c73b8d731caa2b0c674844f02be05741b88985037e01c41078e871afa3bb47a4877d0106042464d8ac91c86030c0d783a1074a3b1412181591282328457881b1113a3adc45a88b30e222334565823909ee12ec1298eb51b522fc44c980a918ea03ac3dd8b990332192c5858f1d1fa60a8c295407180a6117c564403b812a0f0c149801f0f5231bc049898b02de070402a8e471e3200ea02fc14107e2017a029cac9010a02e400f83c10786014c5d181eb03120edc1ea844f02be057474384d303320e747af818480a7021456280b9003e01c403181c100a61ea40494053807e0214038806318ea02e43158ec519c62b141498c61033602dc69984eb016a1e146b981bf003e2b2402983c1035e2a5454d8a651c861d1c6a4898f0f6639dc72a8eb7046205840dc8e6919ce2f9c743808d034a322c44e822707b619042ec409398de028a038c0b90c563b14042803f19c62b141498c61033602dc69984eb016a1e146b981bf003e2b241e081af14ca390c3a38d490f6639dc72a8ac319d205747438c9b06e206945f382271cd2386c0b084db1d6e030c5b04053810a02e401f8ac914ca2b144c7801f05260f0c671813b03d606440cf870d07aa014c049881701fe051c1a287bf0b1e3d3c1c681a300e102e601f80b91592061c5418705133a19c450f87b90b0a007c6d183d51852005456184db10da113c06380c3040636e409741878e0a3284099c8b511663a6205cc1330172061c1ea81e7158507ae5648a650849061e0998ac90172079c561879f030d079e00f801303d6007c0f3848082670054265823481832b242bb85b712be3c6409940b9959202e43cf83d5030d02e60428d7318c2043c0cd8a4319f60a1438381bf158a1d1c6a4829f1a662f9c7348753007e2b245328e43003e096c197898f0f663adc50f8e771caa2b0c674806d0a123b144ac8ba30ff201841028b0f18ea191c31480c11d9208fc78f8223119a2b2c11c84f70976094c75a8da917e202e414a429f899608d212dc015099620bc5648ca317ad0216564808501920f3401f898f14ca096c26d8225149a1bd45618a1f19c62b1454681d1051203f44bd86210eee1dcc61e42959caa31845f8856b1e2239646cb82a484b70324532802f194e2b0c526884883f736a471181fa83cf0aec00f4085959200fc12d8015010a089456185b3159200fc532898f15761964443408582da00fc532898f143e007c11283c301922ef4625877d15860ef43338b490dea338c1d28ac5151a03f40e881e715e2021212dcac90aee00fc5328225177a2b0c73986f9158a0dd461481d1012a0a24546822c846b20bc1ad42259bbe36dc5de8ca11589061e28f81868307366c567823903060f7a0fdce591b1614d40e341eb82ce24ac05183e7056d071e6cd8acf047213dc0c1c4bb0f66094a0b0ce0d1d2e30943058225119a2b2c11c84f70976094c75a82951b51055e0ab82f10f7903ee0ab87bc807f058401f80fb19222f24562416182c2007c5ad803e82c32b2401f8067158603ec00f8161002a29941728183007e0f9424f801f0c360d244d941839da62b120b0c06712922b0c00f84471f8e15dc53a8165030500fe07d803f1592075c562878c807f2b2401f4157958e014463b4109803e113c0af8bba809f16d44a4857308de360c14f8358808b1e7c28c873f0e5e2d9a01fc03f01f61e3201fcac9007e007c02280fb158a019c532898f12920d4411a8095052612a425a8f71003e0d0444b8323034e000c0a3804f0f3e08c40ab83f903d62bcc0848dc102da1df20abcb07055e284c3814045958e11ac169403f959200fc07d8ac5012a12d44c78a65046201141a080fb153e1a8c333879f0b6a019c532898f12922b144da815715721e2452287c106c9055e5628095096a0a24116823d12f60f346908f2500060abc0b08b230fd23262022ca65158a2b1c00a85b31f8e15dc3d3863705520a242a4822c807f03ec5628ac31bbe3f1c00a801f061e2d447628e5518c233ec142810f0e0e35cc0df8d4919d206e463a8509018208fc19780451c1e3d742f9819b14861d4c112801705ea0f3469985b500ce29944a48095096a1d1c3d98eb70682225c22983471026071c23e8e43054e026c7118d9709fa39640fd8acb14f2333c75a825304b613dc2648ed5183a141401f8f630f6a055c28d831082c30abc153838e808b03ec6ef8fc7002a005c2da8a9f00ce299400f844f129212d450f845b0682225c702806d1aae0c5c21a89f902c219d445c8045055e0a9c23a8f98861f2b0c07d8ac5061e12d41a58e04807f2b1c00f8ac3089e006c028832d007e10bc59741579e261ed40ab434b953e1f3c70f80ef0ada18e21a3c341158a0bd404a84b5003e1f84663861b175211747de430f851205941a341098b562a7c3ae810885db3ad412942a984a21bf2094c1290719065e5f8856b04c60c3a07dc34f15920bb44ad8341077e255c1a58a3f148e292c54d8a950c1203ec3cf85ef158a0d944da40fb81f60fe41fd8d7e81f7007c1a7834b15862d4456483c11492291c51c8a3f05da)))) (q (q (q (ReplayFast.packedGroup 6 0x2b244ac8bf703ea1d2a060c90b0cf502a65618ac700e602dc37987b90cce1c94541864b143e212c4948beb0d1e136402e86d30786280456488b10e9604cc5358ba308ae1d3c53f8e9915ae15bc3074091931e164c2af408d874e02a2039cac5012239ec5618ac500e62b2401880e280e702dc56186e701223a5437c8667158a07a405f8ac704a20aac4f98389159229ac033856f17c61d8c12580c1068212d4046807281832b1c50f880b0d72239c29785d6811b2b1c50f8539079e0c140464091958a02fc37c8091018209b456482f3185e2afc1a1885b0159033620d80cb939626fa060c091158a2b0c564803101c502465628ddf15922b1c5d180b7158a02fc56186e705120f0c04a80fd01221b9c3338ac9158e2e8c50f8a6b0df21efc5a280ab126e328c5f1856f0ace17f43b183050ea10246729809081732b9456487f914d62f047a5856f105a046c63240a997562bd2046c7e9126a0b843e187368107020c0f7808c814739545f8856b18423c4472c81c505c5027e02b87d681372b143dc864b151637ec3a0899517363bcc4db40938da21d32046ce551c862b245f8856b048a3d8a044c813202d02163d982528107390c06b8c251c862b245f8856b0d3a1d9a037cfb70669017e56488ad205217ec18140539c9a0dec2bf404f84ce0594679403f866e1f5a01dc3e51b55004e01d8ac7003e2b241e08ac9007e014c00987050f721e34027803b03ce2b1a027cac30f3e0b9c26d8ca08027014c564803b158e0f3400f8ac5012a004c02f8949115a00c43cf86670b6a2a7c55c875d1d1607643e187c1131e299402786a31df63ff44bd822d011201bc11b846d08c614fc4f082db05d20c843f48fb880bf00ec707801f158e0cbc630810f03362b140298013006235cc5218aaf19f60a1438381bf007e2b2403186670f3e39dc4aa8d491c86395402f8d330e8e2f9c73483b30446020c5698ce7078e2184762820b1a7236a47ae85351c46071c72c81631101017e0298ac90106050a009c03b158e2b2401f8085153e2b1402f88ad1df602545be8053131e299444381d9158604d400f844705ea004c4c5808d12562e3430984750365023604a8b7d0026262c772843308862e7c26984070bc60db4579857b125d021601d8ac71586079c029405f80be2b0c0298fc7010700ec0f38ac680bf2b14029803b00622b1a029cac900be1e34029406d9c86065c5644053959200fc02f88ad129229944c7801f00762b1404a80830b6a221c37a8a9f0e1a07645468a7d00a608c43cf86670d46013c3f48ffd1d16032c5f78cfd0f8608f432687f100de086c2368b1d155a2ca41c786930cc5014e72a803b1c1e007c563832f18c2043c0cd80831ae6290c5578e4319f60a1438381bf158a00fc02f8fc70e8e35246998be71cd20ecc1118eb715862b246748509013613f4532898f115a1bd453b8a7d151a221c0ec870f0e1a2a7c2da809512921ecc5be806d1d8a2b2c11c80530f9e1fe472883611d1a17ec23a893f11720ca45c686df1c261aec772843b0f5e0e1c7ae87891c4619cc5cc8e590f4603bc06689d7158a2b1c1e689f9136611b404f822f046e0c92041c03f00be020c4c78ac914ca08c445682250f3e199c0fc4083958a377c561406f958a025456383cd02ad017e564803f14ca263c3d98eb718c233ec142810f1c8600ec56383cd003e0cbc7078e551cee01bc541864b00be01bc3258a83159229944c7803b158e0f3400f87e71dd62ef44218db70ed22b0c3b98231141e173417e830d03f219dc2ce83f51cdd017e6b98ce3133e1c143dc8b49152a2a6c42188b51166136c1ce84611732030c62f8ac319d21e6c3cb844f0a1234cc02f89850e2e3b140df8aaf01061c444668acb047213dc25d8253010a00fc01d8ac7079a338c00f844f00be3b143d98eb71c1e0cbc630810f19f60a1438b8aaf1caa1c444668acb047226140df83a50742263c17a80531b522fc41d98335023212ac17e8b7d19be167418a89f8810b3ad412e86ee81073994733881b121e235448c8913142e3f6a037ce7701060214562806f1d6e395401d8e0f003e2b1c1978c61021e066c6b98a43155e390c67d82850e0e06fc3a38d491a662f9c73483b30446233401f8ac900c631d41ea86670f3e263c532823112aa1ecc28f8e4f12b2283c44e88c508763d747118e590ad636a42e0823900a607e40f085b1194501be01f83d500762b1c5648063012a29944c783cd0aee1be45a583750dea0304546821116fa1f0c19381d300dd021656287470076383c00f8ac7065e3184087819b010635cc5218aaf19f60a1438381bf1a9239dc564803f0f663adc7218e55158633a403685091d8a021456484cb0f220d6a042cd3317ce39a41d9809b044613f46d48acb1d6a09d4029ceb70f66014a041cac5012a2b2401f8a65131e00ec56383cd003e1f9c77580c905122ef41d08bab05ea07444d58d4d0dea09846e0826b151a0cc407d405f80762b1c16c841d1029014e00f844f00762b1c01f84f70976094c75a8ec518f220540b3805e80772b2401f803b153e310455d870d0e1e2c3a01dc0b900a600ec56487010f3e0f0c01f87051086007c22f8ca100e22a6c54a820f1dda3d241d88513018625840a58b611ffa232c67e403b959202e401d801f1586014c38288431d0e3bb418382ac80e3) (ReplayFast.packedGroup 6 0x50c0b680151dd624c456482cf078a059456186750026007c03b8ac30f3e218203bcb231502263c5328dc31dfe0af41ec81cb14223f5443d87d71bba01dc0a3407b8376022a013c6cd07b2131c267854d02f201743eb802700f614fa0a3c2db00f633aa028c54b00a20412097cf45158904a65418d86824329946518db281631c1454188ad153e023a03ecac904d2263c09080b114ca05cc0ed83b704d22a7c3bd8f4504be2b141468a4d108604cc03e4121933e216c5624109941e29c459440fb99c20e1a037c0ed19f6255403740eb941e36bc4de40e992c22b243fc88c281c738346fc8aaf01d5031e33380c68087010c561827301c63762063c67519c90106561844f00820602061c90b121a360204fc09f01b102e66fc8e0d1caa390c4708223119a2b2c11c84f70976094c75a8da917e2054404140b79f6e027e80c8c7480b3390c05980d718ba37e201fce551b162c0c131850a80130d0400f8009028606b45618667002600fc56186670f3e3a5400983ef131e007c2328b5b1faa2b240338a650e7e100477f895b12923bb201fc015179a2b4c5078ac9114a2994594812701160baa004c143131e00fc00a801f013e2f341e2844f08a602e40848ac900b2050c5e68ac914ca019c00f844f002a004c54f878d1292384456280b70cea199c6f98435001231c406340b7828600541e28bcd15921e3456280fb00262a7c708870f0e1a252405b80670212007c05c84531d2a030c23a80c7198e117407480011f4e143c2948bb70722364c1d08af10a4211ec67186b281d3007c41c89b281872b2400982070f9a1e5c3d2876109ca285c10040599dda0e4c02c8d6712c20e846f98c43198e10cc27a845d08ce04840a18af103ae29940338003003e030c13b879f00120acc63882130fbe11ec79986b281873a540a18651040e1f0c23a821308f6126c3598ad501d209c40bd409f8682050c4c7803f002a004c564806714ca370c04f80c31dda04bc4b0854082431ee45f540c7878a03ec084801f0172114c1fc847d13162ea41d0801f0a421f6c578845d13f1030e0a18ac914ca019c4c7803f002a004c5618667078a3bb41c98961018e030c77f81270fae072c7ea409f82862b24532898f00262a0401f8015153e022c2228b2302361c343878b6f0c82202c04f801316462dbc4048b9915861e7c0944109803e02e4084411d9592252456287b90c96004c54585890286005400f808b1646051c227809f132a26443ac8c43198e04845cd86c7100628f436682d5055a1c5425c88eb1405027e59183c5023a278c18d81e3013e310a0a3c08b16462b2400988a112922b14545858915861e7c333870102522cc45328aad0d9a3bfa045cac9002622844a481f303ea022a08ecb23003e004c08d8b6f07b22e2c0e582db18860c7c1fc853f1dc627e2084c01f1cfe3ba203bc0131592287c5c58553101625242d9808b0f9a27b476487f7104e15b432388551d3d00fe00f8013159204744c7807702ba042426f864d0412051c1fc8489007e1e347d841479936007a03bcac9023a263c53280671d2a004c540801f15861e7c0178251028e2d6c118814b00ee090c5b3873f0116256c1a08eec82970d04564811d15863a54017825114ca051c0098ac503ae019c5408eed12c201141278c8d0c9a39f201fc483007d047600f8ac7023a0f14017881f0316341c56183f907f605747bf898b070e0d346c98ee315f20bea0a3c0130d5e345202cc3f907f601620a1cb910025016600f8d6700b239fc772412f803e2d4405c844f00262e2c0e58c43086a0fe473f8d6682532b0c009811b16de1b3440488ee8237159400941198f860a2464940af815e2b14564878c815f02bc3338ac30cea3fb408c8601015e199c5618c3f1b3a0f3400b86710ce619d404a84b515920ce43fc8a750cde23745cc87a316620b6c37b8cf506d63e0c3b680ad0fae0df4001812882332b1c0578ac9157619bc5cc40af953e02bc0398e9516f103ee14b84ae815f1f0c3df80fb1722005c25a8095079a02bc7dd81ed00a2333419380a7096a0c9c1a0808881ff0ecc7668f1e81f703ec5638a1f10562b244a287f914ea0f0c25a87bf0f8602cc44b834118a2161a07dc7bf0f86138402e839e81c72c640c040b987f61f8205bca9d05fd020e6128e55010502be02b80af180d02a645d8d13152d02461328f1680e7024456483bf00e602fc3798a83131e314c53587ad14aa0d041074091816e0f0c054816501c611245f080730122192c05f826d0f721bcc61384ef1402079456480b90c29038e04880a902ca27bc31a8ac9168e29d43fc8995023e378a05bc073016e2b1c42580a902ca1ee40488a1f0a721d7c51184c081731e0433886730aa102460398a830de602a4048844902ca02fc26e82151592136c6d04091958e02dc03980b912ba287c32580a902ca02fc3dc86f31506299c4c7820310860b6c1e18155012213c456480e30ff220941cc8c511aa6156c41f8b87123a24b2048c0731b1e3cbc04840b9878603ec05f80b9072d03f602e8539181502e656480a918f6059456380bf18f2136c50880b881f702a463d8ac90ff22b1c41587cf128a15d42ad85db109d03ae6128ac711ea1c444708bf103f502a65638073017e02dc56180a90c96212c1a08f2f078613c43dc8667058224a46ca805d1402)) (q (ReplayFast.packedGroup 6 0x2b146488341000e2b0c387804b1709013654f845f1591012e1d3805e809317dc32c4047867e0ad2019c08d1e8900a65328882802f059c0264007800e2b240588ac514ca00ca006c17f02e235aa003c34101d2003456480b30092005c04b8ff9170a001c0258ac50052186c5c68a691f6a36ec02387e48097003454f8049002e1ee43828a83199629943e78125088a09045cc8176809322b4564402b958e118c0244017802e2a7c015804b158a1c145418a57115a2b22025c02b002e2b24019c3c301d22bac0258a9f115a06745b8811b0ff21c3c3868273012a02cc2fd8d1100662e8c4cd8cdb158e296c05680ef151a04b41b58d1b042e0e2c74680e705f100ce45683c301d22bac0258a9f033a2dc408d87f91a221c3c3868273012a19646898b9907620e1c096821700d620bc019406b8f6a353c77d85151d1a14341be8f51158d012e54f8ac9115a2dc402384750ff22b6a023c00101d209cc54f870d0e1e2f9432c8d131732011c5878032808f22b407483c3008e22b419f82cb128a17ec6ea84c31a3a32e44748afc808f0e34601838319ad00ce70f8079158d00ae5328ac8802f005c325834101d22b245c28017001a1c1401588ad000e186c3f28fb480571c14541873a802f005c014cac500520d0425a802b01d20d0405982ef158a025425a81d715d60bd461f87d7092e110c359402b958e25d429c882b143e3f4c2684029896a03a405781d706822bac13983c3012a00a403c8c3f024e2df41c38813025a1ed47044029959222b407480af03ae0d0456487f914ca01ac5c2894f01660bbc139873301021f7c01480e9015e075c13984b506822b243fc8b85129e299404087df05323cbc563882b012a0f0c059801107f200ac20c80a9122e03f401985d4805302a404a83c301660d0457584b504e6225c4098c0902160e0c1c6804b008e0a0c14b803d070e1f4c0c64017958a12d4074834115d6059c5c687d7159222b4532814707863cbc00b8095112e381466b8917158e2464078803300f600a20a3c0e915920d040548b848257059c05e8c46824f03a45648d31015303a4003894f153e228474d8a65124a23fc663846d024e2b1c12887ff0c5202a2093c0e9000e2a7c74a8e11131e11543878659198e2e640e585f4824b265c7ac411b83b2075c5b8411395762a7c3578fa681d3004c00481951591033e0af82670c0d0026006800881872b1c47a8e0d1bf2395474b87c50465029e4528013017e136a050c8a5002602fc26d407f814e030c03f83450786217203fc9551586044c0618ac902ca360405380bf1a1a01fc09b817d026a29946c8864f12b6026a03fc9551586044c34a80a1014e1dec03f826900e6033c56287b901d229a4106824d192503a6061800d014e01cc4aa8ac302261a540678ac5150603a456480a1017e1dec0b28c01183229544ca864f023e256c46d88d70bb60bda089c9551586377c56280a10eee1dec541864b0e79030e0508a9e8133030c04c89110dbd03a60538d8f01422a7a053c0131832343c6868ae70ac5028656480a1002600346a740a1801a2554561816501423d143828ac481432554561816501422a0c7a28ac481432b2440b898e81371fdc18989b88133030c16e408b8c9e3a047a0407b941e026200ac143002901de4c388468077283c4a287f9014200ec498829880d7001c253402794221162006c3411f3e01dc03d8027158600340098ac91142283c5618667001a2b240648f210026049c5324027801a009c0098ac90256077c00f80c91bbe01ac0458741158a16243e183d280f72b240ad831880ef0034564802700262b1c4b685b506e62a7a006cac9001900ee5078de30b2a18cc199400d801a01dc50787f914ca019c01d807b0a3a20ec14c8b2880f701ec7978341019200ec033800d14ca1fe403b8a0f0612199c0ef826901362b1c1e28bed01d2261c688805f0f9e000c36881ff1272091c4c78de30a9a297464387c30f722a342c78d77014e2082074ca650ff20f145f689871d7a0bdc3e7409b82262b9432f407b83e600345328077141e07dc0f787028077019c0068a651e5e01dc50783410076263c074403b941e00ec77640779586377c56283c306822174564878c808b192c39e400d8682077c1f28c91158a1c1454180c906121ee46068f2f078612c4325873d001a0d046488ac517da2a7c22f8ac8801b2b1c278800d008a156c18e83c900ee1644652400d8c9601cc0068ac91586256433382c11b2a2fda03bca1f0cce2ed43568750808b2b1431f875b0e8500ee28f8422805711b421840278682009c004815b1586283c00f80770076002456480c91e42009c0ad8ac30056004c4528a65049e2ca2015cac3005e2b0c1288e950089009e013809b1799009e0048143002a3bac03d89310192364c5648f2100ee007c013802b06163c1c08d402781162b0c0048143002a3bac03d8ac90026009c42a886910ce2ba4333885e804f199c0048143002a3bac03d89311272004c00f83c51dd62b240648f2114ca28a46e18eff0ee636dc01382bc8137050c00a80770e6a0024009801f1bbe1d045628589151607f404d411d95861e7c430411b80261cd421a81cb1dfe28d408d408b8012050c00a8eeb0026007c0928ddf158a257408e40778012050c0b9817502da0d3400a8eeb00f600240b98175069a) (ReplayFast.packedGroup 6 0x19e0048066808b0024022416b8012060a094c009025101f6004807c8243002409040e38012038a05cc009017104460048110811f002404741178012045a0b1c00919a50586004819482bb0024148415b801210820acc00914990526004814882af00242264155801231020a9c0090435054600486f4829f00245b8414b80122c6a0a3c0091851050e0048ca0824f002461e4125801221ba08ec0090fd5046e0048a548073002452c40358012296a00fc0350072007a087c221159103066998ac51a921d1c06040ad821e02b463040418dc61b4456182730081046633e81dc822b39545648e431ec61c42042c411044501ae0c781a10b862ee202dc58d0b5e0214035405380a62b22025c7bf0cce29c4002804500960b1c07e86d50d16016c32880010155015e02b8afe82272a7c62e409f8cce33ec13f8415013d04366f280991579042e1808e21046501be4aa806e821339547898bf080cf299403341059a660332080c2231c420c02050ceb71b5213f47628eb70f66028207ec5390f7e153207ac92b18f103c64a884c281a32f5c56481430166136a067ccfb04fe081463a405f9586339c333805e819b2b146a4840c8193293c7db40c197ce39a47d58d7300fe3d9a016c795085200b43c440b7958609cc0968d1e815f33a423c40a195960bb4035407780ee007a006c153029e003204dc6f9015e0bca035c06b001208e204bc94504f501460288ac8812327440664013922e004a043c09b159101d60e8809080e70d0456480b3008901ae03584f680e301cc0a1406b89760022033c70f116a2dc202fc42d016d016e5c6845080a30014031404d800a018a01bc67f0d9500ce1d380370063134c1cd4005806602840028009131e117c61e8ac500622b1c5c0804c806700140048045131e299422f8231158a0144004800518821c3c22f8ac5008a00cc02f4051817e325432784570ff2199c67e80a7187a1fac492877314fa040469e404d8ef23afa022c195002500763808070800b2a7c00289610ede1e043bb8075043e193a00ac1f303ee05aa002c7810eee007456380870f021ddc3b78b7f014e03a400280c9002a0074563878313e607dc3f9887f10020f0c0228ac7143e150c0098c950e921662022c04502da032464a85a1012e2fcc0d5865c808b09f40094015809a32542d08c9304de0e3c3f482c90d2e227c444844a800b007456380a701d2287c54f87810eee1dbc54a8a9b002a131c10f804503ea1fcc40083c31856016c00285390a9a175c4b58cb30cf5001654f876f0f021ddc10f839709e200145bf806a808b1ddc00e8ac7143e1e042638b7f0f0627cc0538ba3071e019c1e180a70eee00745638a1f0f02131c1c78a9f0ede005410f878313e62dfc02883930eee00745638a1f0f02131c1c78a9f0ede005410f8b7f146238a41a18193008901d603a801e810f287c703852f1d062b140e880cf023901d603a8a9f1b1d01d6064804c80d709a40398ce31c520d0c0c98ac519262e9402e810515fe043406882550492249a033c2c714dd0146150828f126e324c08c805d073d007654f87810eee03240178ca700d6019c02883c51dd63a8c00e8961010e07bc0f981f700ea03a2043ca9f00d600bc75189611dd6032465387810eee2dfc04386d101d203045188a37175600c431387311fd5030654f80c9194e01ac7518961010e1b4407483c5152a2a6c060877716fe0a3c0188c9281830e3c3f98e8f0e36030203ac75100e901160228ac481d3263c5328a0f1d3608c43814087805e019c02880c9194e1e043bb8b7f001203a454f8eeb078a01ac3c08777010d03a661487f91a7a33f2043c54d00ba2eac50087311c162b12033c06700d501d606483d9098e1b34320846d0e621534364825700ba03d425f8075010d01ae064804d96fe013400f4067953e03241d883cb001201f2028c02f001201440188ac50e520dbc54187050a4a15740098a9f185e2eac31387310229014606487bf0cce00bc538800907aa0654651801300a22a7c6178b37130e01aa028c98f0012299437a8a7714fa0324017821b0fe233f459189e91392270c347855700750136004898f16d2065462e80128097199c3df85391432287c24786c3067a07341638457168a2e8c49b8659194602ac6aa8b170d121a1c1c7855b0fe6200442389511e760ea201dcac9077e0e5c6538ae50531007600e801b01660142004c009068200ec56283c3009a217201dc009016600ec27d403f9b16247c01f403b959203a46488341000e2b0c0048b85153e117c53280670682263c1d3894f11b6012c01d8f0311a21c3c50784570006147467e8445108e27ac4e189c914fa0c8c347849281d3001c5618a9f001222ec07483a7129e236c7818ac911a211545078e11091a1962074c0e9158e0024078847f1a6103c60748ac700120d045758c81190a186a074c1131591039e3e0857880df34dc67d8d7300de0cd463a87bf016d02c629b83fd0d0e1532057c0af028502a650785cc80d73a6c08440498b6a001c561804d158a01ac387870d106602a405983c30c3201743368048811b07045758941011902a67488ac880d72a7c0358c41159102363d481c100f6134c15a869e80f702cc2a58aee80d7263c56480071586013456285b5153e01ac53281d7096a2e9c306844515023a445b2406b809a))) (q (q (ReplayFast.packedGroup 6 0xf8c0278785037e007c72180d700a6096461f809a80c7009404f80ad1585017e0228df91746044c0a9404180ae0114031801f00ea01c401d802519f634cc1f18ac914ca390c00480891ae6263c0278785037e01040a88a8d00be0cfc26981d5019a01a406b8df900a202da034c0571caa04245f88237027208ac732405f804a2b2404483bf041e019c1024041804a2b2404482c7105e328a00fc0d300ae011403a8aeb077e009404480710a7200bc5648a650f7e007c022807500e234cc56483b1010230fc02f401f803e011403a8e55004a002404480710a7233ec699800b07c6390c56487bf1ae6017c0348785037e140c03180cd0ea6045438882231e26035c0988df90082031c2a6401f8142020416c84bd1b7219cc2de898f003e287c0a886bf00a214341a2864d1bfe32f406280df0085018e56487f900e2002404480250f7e33ec04f8ce90b5201cc23c80e10ce60734651806280d30224012806880bf009467d83e3001235cc5618ce700be2554333809f00de086438b81bf0ea6009404485391586199c3df8a191caa390c56481150e2206ec0f88093121e206c512879501ed0206069802f14ca022401280a1131e007c1638ca302a101d60b08ac880e300ec5648ca7004a33ec699800b001235cc1f18ac9009e1e140df850306ee383c532898f02c2054453e801f008a001c004803b15921fe462e8e431ae600946fc806b013e02bc031406b81a6009467d8d3307c61e140df8e971caa352401780cd17ce0ecc042806a80c72b24532802519f60d84086401f80ae01140178aeb077e263c5328089004a1efc23189cb13aa276426286bf0c4219d456187f9137226fc5088459086e007c6dc404f8e0a03bc0a1403b81660112004cac9131e001c02b804500e20744031804f051602fc0b2844300ea022c11d8269005e29943fc8c53077e025c0408217026e1f7c02e80a7003e01f455f803b004a173405488fb010e03ac49680f500121b6c0e484050536073a004c00907fd018e0028ac2805f011402b8063158600bc575894101f5018e0448ac9000a018a012c007008a009461741038e1e16e2070c4790df6379403f865080e7001c1db80728113011402b800702061f0c144808902da0f5408d4089958602cc1e282b900ae011405981111592299408182730ff204840e9812d011211d4070840b03650226022805718da2bdc1e280790fb2085c1c6821d059a02241b5834506fa2af2090c007008a30fc039411b8b622b24651811a8223015c08182890f862b2453288a50ff225640d984c300c204845cc88f10221048602285dd0b92194208dc045159229942e485cf1e45045e4178659022d040e003804500ae02cc04a810301ba3a8a083cac9000e01143828a83028e0d141e1885c81f7001c0228c2f12562f6a077cc530089039e02b80450f522b0c44f847281b7015c00381c100e5034e0038e768177011405d89f48197032c05040a7808a01f4269408382e605d4039c8050089015e5648ac50e0a015c541814680af015c0538ac880d7020c050405d985e011202bcac500d61c145418ac900ae01cc02e406b808a01ac563882d158a001c3828a83159229943fc895900c22b8c08d834507862172035cac500d61c145418045000e02cc1d3811307360d14047406b81622b1c4178ac50e0a2a0c03581b502422b22058c5d1159229943fc806080d7011456287b90e0a2a0c5878b990c8a18a439e806b12ca177c2e5865080d701142e785e10f1d01a63828a83028e0b1c099405d808a001c6174057994e051a026c08f1332012602280b30816328c4168286805b01147a68007800e2a7c0aa8ac8801b064c0224007801a001c5618a0f0e1e1c342fd8667153e263c0248d130cb2145c56488ad1a3a25143fc812502b60014728835710a60cac0164049800e2b0c3f78b091592003454f8125138e33f2006c007001900be61f8044801b0114006802f0cb202c45638ac3159200142da80b307ee0174603816c805f2b0c56480050cce2a7c034400d95862b240028667153e01a402281d9009229f45198a8d009a02c456380e7079a00bc6718ac9153e22b44cd815b034206d45618667000a01ac56285b5128a115c3f685fb0b4e03bc13c800d127e274c4eb836b05ea1a3c746832907ba0e02024c045009a02c456383cd19c6266c000804915862b240028667153e22b40358ac50b6a06dc57580b302da1f0c083805701b6034c07d40e793362b2440485a6809b2b0c0268ac881632b242da8163008a039c3238a9f1586199c5648005115a01ac56280b1073e01740028ba307720532073c045005e287c56186671b4e2a7c5648005115a01ac56280b101ce16d41cf805d1056057454f8ac3159222b42da8a5f02b6053c4cd8bac82bb115c022802f0d1e199c6d388ad153e14ec36986c500ba0e7a058ca9f1586199c5648005115a01ac56285b502ba20d4058415d953e2b0c3338ac9000a22b40358ac50b6a3eb40ae865881372b0c4aa8d331ae6017c21d404981362b22017c00715860124563802f15910126024804482c72a7c161415d915a266c5c040b18f860a4c058878880d71c140ae806b1996058a022c045159103fe15f823f01fe014a0b6c79f0cce1942087c5f3021d012e004804a81e31e1405a87e300c631d204cc09901e21b7a00ec0090039) (ReplayFast.packedGroup 6 0x14c4033814b1a92007c06784950092038a008c057008a0004575847307ce011a000c013008a002400880591586112409a82730002019401e8675103203f2009c01100b22b0c09a803500022b240048003008a14e45618015143e019c1638b9918ca02ac1c480fd067a0b7c28085d5008606f443e4011808a005c007800301a22b24069800900ae01645618e4319d223d40008cfb07c600545758c750786025401b80d91f6e006c6b9814b018205a46a483b3020200440b08ac880233954016806d01ca36a472c8535007e05ac762801d0022004a02cc03500020152014cac91506009445a802880ab0024022804b1592115c3338015005a0f540338c65071214dc4f980f3050e02cc2058951029e04743b88b54806b00245d18ac8803b011402b8ac3028211ca000c00900aa000400e81d916fe1c1432c8059168a018a00ec045000e015419f885d00aa0cfc1f3806900aa0b5c7628b1300ba0074541803480d30ac420b8b0680c7011402b804b00f60a4c04a813a80bf00244c78b6700c62d144d7805e80c70024564804b168a0a745fd405f9392379a01acac900ae005c00c80090006034c0228d490a7a32540158d73037e140c0b08e5507ce2cac44f803511ea390c071401d8096001c02280091592015c4c7833f07ce000457587a9034e09e40a888b501ce036c583885d16ce10fc20b840f07762d1457882b1194600741aa835f0d620274326828104510176003804500aa0cfc1f38b0710ba105c1ae4059808a034402b8ac31d52251a02ac051008a015c564869f0f522bac239806700aa002456483b11746196202ac157009d01460068ac8809f2d9c564804b131e019c1d8815700520e24358862d13922fea025ca651591012600b801900ae2f9c7348ddf1ae5007e6b9801f037d00de00380450092015a00fc01719f611e405a8785130a09fc2f48c7501921bec0d4400580122b240028ba3002a007c01b404981063d1201ac0171ae600d406640378cce31aa01acac319ce34da013c00f0012000c0698f5d05a203fc6d4811900b500965418705011d007e00487bf0a72040c5a283890012287c3338647006e153a00dc01900ae011400b87e3016a03b44c281bf160a35cc03f8c95024615f200acac9001b00640078045000e015c00b80030012034c575802711ea041c6a4853d1bf200bc05a878515522abc01287bf0a721fe45328b7f01660f0c7148e43001a35cc0df88e1020200540048025174601041db801b116a2c3a00dc019001e001c0688057008a005c00180d30012009c01280350082074c0968ea502c239543d98ec5016638a45758b8d04e6041c01780b50f0a00346b981bf1c8623d46a4853d1bf22aa45578b7f15362a540a38a8d14ee3dc404c8cfb1bca2f9c06680b901c63adc788844907d2012c05289ce802b2b0c6738667168a283c69b80cd01ca014c50f898f1746160400a80ab0712012458b81470ab6032c03b801f0a3a006a020c057008a00240038ba3016638a457583870762222416380b1071100d602b8007001201140598e2915d62e341e18a6509b6193c04b8c7911ae176c713402f801200d423c402b802e00aa012c019001e001c00b800300ae0024022802f1bbe35cc0838c750fc602d43c28025004e23d46a4853d1bf22aa455780b30ff229945758e291c862e34470810109e62564674806101da03340728053008231e426d8e270bb606ca020c0d3008a00240508ba31b4a11ca01dc00918ea03b401ac4f319d100be004802709e62b0a015c78501e202bc05a4027808a001c7a64025808a06fc6b98165025d007e0038057008a02cc7148aeb0f521a7c3d080550c9e03541a9401b8012283c29c8a1f058a15344c78681067500663a38056802f0344699400f80063832004cac70007001c0228009000600bc6178ac9068a003c05e864f002e256c0748ac2801f001c02280d3005600ec6b9801f185e2dfc0178ac914ca0d14721800902c2013c0a38e55006a00f43fc892b012201040078045005e263c5328009003600640018e651cce1d9c6778511004e374a007c00f000e0114020802519f600ac01d8363159230bc02787d51ae606fc28184d30de202dc6fc400f8e2202845f88051001e0412028c007008a00ac6b9803b004a33ec564804f0faa06fc02c404180ae001c022802f003e2b2401a87f9185e0d145bf8147131e002403c80250f7e199c0548cfd0d0a34f201ac057008a002403c8051158500ae0038045185e002405d80a6803f001c004801f0176029c02e401f80562b244c7801e805701140598ac9008a015c069800900f200943df80350206390c6b9803b19f6241c6998985037e1c5c3a28003005e0efc02780cd0ea600ac02b80450012009433380790f7e14e45a289368057383c0158cd50766263c7278767021605842d180a0806b263c3fc8a6502520104452803511e22af2020c04500ae35cc01d802519f6241c6998985037e1c5c066875300122b0c00b8e4300f20efc04a801300ce01040228007074e02dc01840419bf201ac1028e0e80770024662802519f6027c0578de48013003c004401f8df2022426684cb0291003e0228ac918a62f5a004c04500ae2b240048d731a662bac020800f0022013c03180cd008a00245648a65007601c402083b1131e009404482c71946017c6b98cfb1a66)) (q (ReplayFast.packedGroup 5 0x4401d80211caa018c0198e4300a2015c571804b1a92005c001800f0145000e0018027005e396400580d104c62b22005c05900b500260068012800f00340098ac2800b001c0028ac2800f263c0048029004a002400c80071c86388a003c0011d6e002400c8025001a33ec005804f0f0a00d46b981bf00be043c01985f3002a014c017803100b600e4021801d000e0ec40b38023114603e4113801f1e26016472c8e5500360154020402382560112003c3c3003a00ac65880070036008c478803e8053003467d804f0f0a00d46b981bf009200b46fc4009802a2a0c382804b005200dc004804d159100de2668035158500660068019006e2b0c01a8d73005a37e402e80170042014400480cf159100de01b800d1ae6027c00b802d1bf20172001c00301c900c606980a0800f001c0188044802f005c06640638006030a025c04b0251002e00b800a80c3000c00b816880bf000c0d7405d801e309202cc0d31b15015e00188e080ab070c004405180960182027c01707c501260078e96808f1fe45644043897a015a020c04b02a500fe0258150807b005c4c2403b905e002201cc14100ad00d66ef80568067034c466402f81a636a2015c05715d60112012c8f50011008e46d804480432564564401f827a015a00ec09500ad006e4528ac880331fe4564400d802e006402b804515920024001816115d61ecc00f8d490a7a32546b9802b037e06bc00d800117460034387870d0cb231941d88db9004200345bf801c804314545648ec51d6e008c280803a801b2b24006804501660082011c0170006034c6a48be70171008656484db024d007e0258ac9003626540068128803b01140038ac900ae22dc01280331df63dc200dcac900ae012c0228007003602cc45b80330226056477d8f708037015c0228ac9003602cc00e840b01ba2bba00dc0571592006c561813f00810076004804b01a6015c5648003001e005c022801b1586057c47a8df9192a35cc01780b50a6213fc557800102c2263c0ac8e5502a200ac0df80c3003a028400f89f113de05146768bf11c86238200fcac90096000400d8ac302be263c3fc811f137d0076564804b131e1fe40008465139627f44df401b959213cc004401180122b240e1811680030024022805715922bac008800112820ec45d180510cb2019c0274001808a015c0048ac90096004400080230036263c023808d0d3e01441d880671746196402f803880370044009c00915922e8c02a401180ae01140008f1100422b0c6748e430022011402b800115d60f84023801c80233b14008807d0f5202dc00a80171592002400180d31ae6058472a8479016a) (ReplayFast.packedGroup 1 0x2d001a33ec0028c75001233a47db80d9009e001c01a8d7300c200f40df8047002a000475b8df9004a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804a000002000080080002000000004000800089004000020000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804a000002000080080002000000004000800089004000020000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804a000002000080080002000000004000800089004000020000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 74, 84, 87, 91, 107, 122, 157, 175, 187, 205, 229, 231, 234, 243] 0x804a000002000080080002000000004000800089004000020000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j13.mp hpred)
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
    exact (j8.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
