import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ca33462845)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1be35c4f897)) (.fork (leaf 0x1622bc54831) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe21bc3384f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x12222408809)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1a224446889) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xc4581300)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1da3446688d)) (.fork (leaf 0x1d21e434867) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x2023e4748b9)) (.fork (leaf 0x15629451883) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1e63ac728e3)) (.fork (leaf 0x11e23445883) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x11a804)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ba3646a855)) (.fork (leaf 0xf21d439835) (leaf 0x106e06262))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1622b41882d)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1da3945686d)) (.fork (leaf 0x1422644b889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x10aa13) (leaf 0x123816)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d236464889)) (.fork (leaf 0xee1bc33827) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1c23746a89d)) (.fork (leaf 0x1021fc3783f) (leaf 0x11762726c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1be35c678c7)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1a233464851)) (.fork (leaf 0x10c16f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d62bc5582b) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16a2744c895) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xcbd9031e)) (leaf 0x1f62fc5d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1de37c688cf)) (.fork (leaf 0xe21b43582d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x10b13f) (leaf 0x5602c)) (.fork (leaf 0x1ca2b452825) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13e2444788b) (leaf 0x126645274))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xbcd722e2)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be3646b857)) (.fork (leaf 0xee1cc33857) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x20238440861)) (.fork (leaf 0x1de2fc5782f) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f63d4798d3)) (.fork (leaf 0x17627c4d88b) (leaf 0x1428d4))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xdb5af24a)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(prev h 3 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 12 3 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a232463889)) (.fork (leaf 0xde1a433827) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17e27c4d88f) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b235c4c859)) (.fork (leaf 0xf61ac2d83b) (leaf 0x114621440))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1e22c456891) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1a233c66891)) (.fork (leaf 0xde1ac2782f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xde13c1780f)) (.fork (leaf 0x1762b45588b) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f63ac658ab)) (.fork (leaf 0x16626c49883) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xc7d8830e)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d61bc35863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e63ac71863)) (.fork (leaf 0x19a2744688b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb7d68236)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfa1d432835) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xba15426845)) (.fork (leaf 0x1622bc5388f) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1de33c5786f)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe619431843) (leaf 0x124818)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 2 2 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1298a2))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1822844f891) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x18624c41803) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1ea3cc728e3)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x103e00260))) (.fork (.fork (leaf 0xb212422809) (leaf 0xda19416825)) (.fork (leaf 0x1622b44682d) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ae27c4c897) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x122814)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1de33c6584f)) (.fork (leaf 0xe21b42682d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2402803004003004)) (.fork (leaf 0x1722a453889) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f23a4728a9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xc0d7a2f2)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ae34c63857)) (.fork (leaf 0x1ee1dc33837) (leaf 0x134838))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ba2f45089d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xdd5b3364)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ae33c638c3)) (.fork (leaf 0xd219c31847) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1be2844f897) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1da394568a5)) (.fork (leaf 0x1e22c4568a9) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xde1ac3382f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1d62bc568ab) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1de3ac5586b)) (.fork (leaf 0x340580a012223846010) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xc658523e)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1da3746684d)) (.fork (leaf 0x1d61bc3686b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1662ac51883) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1e6394718c3)) (.fork (leaf 0x15626c45883) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb5d64234)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea3746a855)) (.fork (leaf 0xea1cc2a835) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1622bc558a7) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1b22644a889) (leaf 0x13be70280))) (.fork (.fork (leaf 0xce19431823) (leaf 0xd55a3246)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 1 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x19e3346584b)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1c22844f89d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1fa3746689d)) (.fork (leaf 0x12622c41803) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1b235c6a8d3)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021c436869) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xf616c1d81b)) (.fork (leaf 0x17a2c4568a5) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1aa2744a815) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xcdd94242)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1a233c4784f)) (.fork (leaf 0xfa1b43584d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x6d05a)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e23a4728c9)) (.fork (leaf 0x19e2bc4888f) (leaf 0x128649276))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x11d88a)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3646b857)) (.fork (leaf 0xfe1dc33837) (leaf 0x10de14266))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x2023c440871)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f63dc79873)) (.fork (leaf 0x17a2744d895) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xdc5b1360)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(prev h 12 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b232462889)) (.fork (leaf 0xde19c31847) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b235464859)) (.fork (leaf 0x1021f43683d) (leaf 0x115623444))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x16e2d4598a3) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1a233c64851)) (.fork (leaf 0x1de1bc3382f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xbe15c0f817)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13a2644a893) (leaf 0x133e604be))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xc9d8c240)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1be344678c7)) (.fork (leaf 0x1d61ac2582b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ea39462865)) (.fork (leaf 0x19a2b44888d) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xb9d6c236)) (leaf 0x1ee2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ea1d432835) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xde19c27847)) (.fork (leaf 0x15e2ac5382f) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x2023c4748b1)) (.fork (leaf 0x13e2744d81b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xd8daa248)) (leaf 0x2023045e8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 11 5 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1ba344668c5)) (.fork (leaf 0xd219c32829) (leaf 0xeadce252))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x14227448821) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be33c4f85f)) (.fork (leaf 0x19224444809) (leaf 0x138840))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xb1d5c2b6)) (leaf 0x16a2cc52895)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ba35469855)) (.fork (leaf 0x1e61cc31853) (leaf 0x105603262))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xde19c17827)) (.fork (leaf 0x1da2b44682d) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1408d0))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xd1d9c244)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x19e31c4784f)) (.fork (leaf 0xfa1b42682d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x11620c05803)) (.fork (leaf 0x1d22a452889) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1da3ac7186b)) (.fork (leaf 0x16224447889) (leaf 0x12c651278))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xc2d7e23c)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee35c63897)) (.fork (leaf 0x1021e43a869) (leaf 0x110619430))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1e22c4578ad) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e638c698b3)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdf5b736c)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 0 4 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ae324638c3)) (.fork (leaf 0xde1a433863) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14227c4d897) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1e22c457891) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfe1bc35867) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xca13422843) (leaf 0x15222414809)) (.fork (leaf 0x1762bc568ab) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1a228448889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x11f80e)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1da3346288d)) (.fork (leaf 0x1d21a433829) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x15629c51883) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d6394718a3)) (.fork (leaf 0x15623445883) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb4d62234)) (leaf 0x1ea2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b235462855)) (.fork (leaf 0xea1cc32855) (leaf 0x10760740c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x720dc1a833)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1e23bc758af)) (.fork (leaf 0x1b22644b889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xd45a1246)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1d633c668cb)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14227c4e891) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ba3546689d)) (.fork (leaf 0x2022043e879) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1da3ac668cb)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1e234466891)) (.fork (leaf 0x1021c437869) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13666527e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x121892)) (leaf 0x1f62ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1de3446788f)) (.fork (leaf 0xda1ac3284d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x5b036)) (.fork (leaf 0x16e2a4538a3) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15e27c4888f) (leaf 0x13b846))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xbdd742e6)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1b235c63897)) (.fork (leaf 0xee1cc2b837) (leaf 0x10d613266))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xde1ac33863)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1422744d895) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xdbdb035e)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 12 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d232463889)) (.fork (leaf 0xd219c23827) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c23646a859)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1e22c456831) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1c2344678c9)) (.fork (leaf 0xfe1bc3382f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x13a2540e815)) (.fork (leaf 0x1d62b45588b) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1a62cc49883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x120810)) (leaf 0x1f22e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61bc3584b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x15a2744888d) (leaf 0x13a844))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xb8d6a236)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xea1942a835) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xea1942a845)) (.fork (leaf 0x17e2c45782f) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2023c4768d1)) (.fork (leaf 0x13e2744d88b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xd7da8248)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 2 4 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x19a32c6288d)) (.fork (leaf 0xf21a433865) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1c22844e899) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13224444809) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xb0d5a2b2)) (leaf 0x17a2d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1e61d439833) (leaf 0x131832))) (.fork (.fork (leaf 0xd214424809) (leaf 0xea1941a825)) (.fork (leaf 0x17a2b45282d) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16e27c4b893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xd0d9a244)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1be33c6384f)) (.fork (leaf 0xfa1b43282d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622a452889) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1d239464869)) (.fork (leaf 0x12223c46889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x11e80c)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x106a0b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1da3345688d)) (.fork (leaf 0x1822c4578ad) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xdedb624c)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 0 2 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1151c7)) (.fork (leaf 0xee1bc34867) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1b235c64859)) (.fork (leaf 0xf61cc3583b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1822c456891) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c2344678cd)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xca15424845) (leaf 0xda1341680d)) (.fork (leaf 0x1762b4558a3) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1d638c6586b)) (.fork (leaf 0x16625c49883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xc758723e)) (leaf 0x1f22e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d61b43584b) (leaf 0x12b826))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f63cc758bb)) (.fork (leaf 0x15a2a4528a3) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e63ac718c3)) (.fork (leaf 0x13a2444688b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb6d66234)) (leaf 0x17e2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ea35462855)) (.fork (leaf 0xf21d42a835) (leaf 0x10960b414))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622bc5582f) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1de3ac678af)) (.fork (leaf 0x1b22844c889) (leaf 0x141852))) (.fork (.fork (leaf 0xd619431843) (leaf 0xd5da4346)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 1 7 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d63346588b)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1822844f899) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x18622c41803) (leaf 0x1378be))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ee3cc6b8d3)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021c434831) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xa212423809) (leaf 0x14227c1081f)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ae2644b893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xced96242)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1be33c6584f)) (.fork (leaf 0xda1ac2682d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2102202402803004)) (.fork (leaf 0x15229c52889) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1e23a472869)) (.fork (leaf 0x19e27c4788b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xbfd782ee)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be35c69857)) (.fork (leaf 0xee19c2b837) (leaf 0x10e615266))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x2023f44087d)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x17a2844e895) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xdcdb2362)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b234464889)) (.fork (leaf 0xee19c31827) (leaf 0x1288a0))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f23646a859)) (.fork (leaf 0x1021fc3b83f) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1da394668c5)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1c2344668c9)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xee15c1b817)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1aa2744a893) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xcad8e240)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1a233c6388f)) (.fork (leaf 0xe21b435865) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x10813f) (leaf 0x7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x15a2744680d) (leaf 0x125643484))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xbbd702de)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21dc33837) (leaf 0x1338b6))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1762744d88b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xd9dac248)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 11 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1da374688cd)) (.fork (leaf 0xe21a433829) (leaf 0x12a824))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1c22844e821) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023846c8d1)) (.fork (leaf 0x19226444809) (leaf 0x11de34270))) (.fork (.fork (leaf 0xba15422815) (leaf 0xb2d5e2ba)) (leaf 0x17a2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1aa34c62855)) (.fork (leaf 0x1e61cc29833) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x620bc1682b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16e27c4b817) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xd259d338)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21bc35867) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x14620c11803)) (.fork (leaf 0x1d22c454889) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f63b47586b)) (.fork (leaf 0x14224446889) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xc357f2fc)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021e434839) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ba3544e895)) (.fork (leaf 0x1822c4578a9) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e634c59873)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x145683286))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xdfdb836e)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x19e324638c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1ec3585b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822c457891) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21bc3382f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1322240c809)) (.fork (leaf 0x15e2b4558a3) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x1f63bc758cb)) (.fork (leaf 0x16228448889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xc4d82302)) (leaf 0x1f22e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ba3346284d)) (.fork (leaf 0x1d21a433849) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16629451883) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1d6394718c3)) (.fork (leaf 0x13623445883) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xb4561234)) (leaf 0x1722d452835)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b235462895)) (.fork (leaf 0xfa1d439835) (leaf 0x107607262))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1622bc1882f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1722644b889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x123896)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x19e334658c3)) (.fork (leaf 0xde19c23827) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x14227c4e899) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1c23746689d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11762744c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1a233c668cb)) (.fork (leaf 0x1e62d4598a3) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1c234466891)) (.fork (leaf 0x1021c43786d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1aa2744c895) (leaf 0x13f84e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x121812)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1be3446784f)) (.fork (leaf 0xfa1b435865) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x10ca17) (leaf 0x5702e)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19e2444788b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xbd5732e4)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xee1cc33837) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xd219c32863)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1f63d4798b3)) (.fork (leaf 0x17627c4d81b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xdbdb024a)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(filled h 22 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(prev h 3 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 12 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b232463889)) (.fork (leaf 0xee1a433847) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c23646a899)) (.fork (leaf 0x1f61ec3583b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1622b448831) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1a233c66851)) (.fork (leaf 0xfe1bc3384f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xba1540e815)) (.fork (leaf 0x1d62ec568ab) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1a626c49883) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xc8589310)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1da39471865)) (.fork (leaf 0x19a2b44688b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xb8569236)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1d42a835) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xda19426845)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023c4778d1)) (.fork (leaf 0x13e2744d893) (leaf 0x13de74282))) (.fork (.fork (leaf 0xe619431823) (leaf 0x124898)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 2 3 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ba334658c5)) (.fork (leaf 0xe21a433865) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1c22844f891) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1be35c6789f)) (.fork (leaf 0x18628c41803) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1f63cc758e3)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61d439863) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xd212422809) (leaf 0x15a29416825)) (.fork (leaf 0x1da2c45682d) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13866927e))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x122894)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x19e32c4784f)) (.fork (leaf 0xfa1b43284d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x640a813024043084)) (.fork (leaf 0x1d22a453889) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f23a472869)) (.fork (leaf 0x19e27c4780f) (leaf 0x13c848))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xc157b2f4)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1622bc568a9) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f63cc698b3)) (.fork (leaf 0x17a2744a88d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xea19422825) (leaf 0x12681c)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xd219c31827) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1be2844f88f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c23646b899)) (.fork (leaf 0xf61cc3585b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1622b454831) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1a233c668c9)) (.fork (leaf 0x1de1bc35867) (leaf 0x12f82e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x13a2340e80d)) (.fork (leaf 0x15e2b45582b) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1f63ac7186b)) (.fork (leaf 0x16625449883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xc6d8623e)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d61b435863) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1e6394718a3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb6565234)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ea35462895)) (.fork (leaf 0xf21d432835) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1722d41c835)) (.fork (leaf 0x17e2c4578ab) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1722844c889) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xd5da4246)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 1 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1d6334658c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x14227c4e821) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ba3344e85d)) (.fork (leaf 0x14622c41803) (leaf 0x13783e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ea3cc6a8d3)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021c436831) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1422741081d)) (.fork (leaf 0x1622b45282d) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1e23b4758ad)) (.fork (leaf 0x13e2644b893) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xce595242)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1b43582d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x72064)) (.fork (leaf 0x16e2bc53827) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1e23a4728a9)) (.fork (leaf 0x15e27c4788b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xbf57723a)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b235c4b857)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10de14426))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x2023e440879)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xdcdb224a)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 12 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d232462889)) (.fork (leaf 0xde19c31827) (leaf 0x128820))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f23646a899)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13683c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ba354668c5)) (.fork (leaf 0x16e2d459893) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1bc2782f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762bc5588b) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16a2744a893) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xca58d240)) (leaf 0x17a2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1de344678c7)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12c828))) (.fork (.fork (leaf 0x10613f) (leaf 0x85)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19a2b44e88d) (leaf 0x125643274))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xba56d236)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21dc33857) (leaf 0x133836))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xee19c2b847)) (.fork (leaf 0x17e2bc5582f) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1762744d893) (leaf 0x13f677282))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xd95ab248)) (leaf 0x2023045c8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 11 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1a23346284d)) (.fork (leaf 0x1d21a433865) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1822844e821) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x116a2b)) (.fork (leaf 0x15226444809) (leaf 0x1388c0))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xb255d2b8)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1aa34c62895)) (.fork (leaf 0x1e61cc31833) (leaf 0x105e04262))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xee19c1b827)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xd1d9c336)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de33c4784f)) (.fork (leaf 0x1da1b42682d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x12620c09803)) (.fork (leaf 0x1722c454889) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1a224447889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xc357f23c)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee35c63857)) (.fork (leaf 0x1021e434859) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x17a2d44e895)) (.fork (leaf 0x1622bc56831) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e638c69873)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xdfdb824c)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ae33c648c7)) (.fork (leaf 0xee1a433863) (leaf 0x12781e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17e2844f897) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1622bc48831) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xde1ac3384f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x19222424809)) (.fork (leaf 0x15e2b45588b) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1a22c448889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x11f88e)) (leaf 0x1f22e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x19a3144684d)) (.fork (leaf 0xf21a432849) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x16629c51883) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1d639471863)) (.fork (leaf 0x15623c45883) (leaf 0x139842))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb5563234)) (leaf 0x17a2d452835)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ba35462855)) (.fork (leaf 0xea1cc32835) (leaf 0x1328b4))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1e23bc678af)) (.fork (leaf 0x1422644a889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xce19431843) (leaf 0xd4da2246)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 1 4 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x19e3346588b)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1822844f89d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1fa3746a89d)) (.fork (leaf 0x20220438861) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1de3ac678cb)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1a233448851)) (.fork (leaf 0x1021c437831) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1622b45582d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xcd593242)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1de3446784f)) (.fork (leaf 0xda1ac3282d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x6a054)) (.fork (leaf 0x16e2bc548a7) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19e27c4888f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x11d80a)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b235c63857)) (.fork (leaf 0xfe1dc33857) (leaf 0x10d613424))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1d239434865)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1f63dc798d3)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xdc5b124a)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 12 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a232462889)) (.fork (leaf 0xee1bc33863) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x104a07) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e2344678c9)) (.fork (leaf 0xde19c2782f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xce12423843) (leaf 0xea1541a815)) (.fork (leaf 0x1762bc558a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1d632c5586b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x120890)) (leaf 0x17a2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d61bc3582b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023fc60881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d2394628a5)) (.fork (leaf 0x19a2744888d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xb956b236)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ea1d432855) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbe15c27847)) (.fork (leaf 0x15e2ac5388f) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2023c4748d1)) (.fork (leaf 0x17627c4e89b) (leaf 0x13e675282))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xd85a9248)) (leaf 0x2023045e8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 2 5 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 11 4 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1ba3346584d)) (.fork (leaf 0xd219c32849) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1161f7)) (.fork (leaf 0x1422744c821) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fe37c6789f)) (.fork (leaf 0x15224444809) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xb155b2b4)) (leaf 0x17a2d459835)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b2354698c5)) (.fork (leaf 0x1e61dc39833) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7e0dc17827)) (.fork (leaf 0x1da2b45282d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ae27c4b893) (leaf 0x140850))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xd159b244)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1de33c6388f)) (.fork (leaf 0xda1942682d) (leaf 0x12e82c))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722a452889) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1d239454869)) (.fork (leaf 0x14224447889) (leaf 0x12be50278))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x11e88c)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be35c63857)) (.fork (leaf 0x1021e43b839) (leaf 0x110619268))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1622bc56891) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f63cc59873)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x144681286))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xdf5b724c)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x19231c62889)) (.fork (leaf 0xde1a433847) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f23d4798d5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1f23646b899)) (.fork (leaf 0xf61cc2d83b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1622bc568ab)) (.fork (leaf 0x1822c456831) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e2344678cd)) (.fork (leaf 0xfe1bc3582f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1d638c5586b)) (.fork (leaf 0x1a625c49883) (leaf 0x13e84c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xc758730c)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61b43582b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f63cc7587b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e63ac718a3)) (.fork (leaf 0x15a2744688b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11b806)) (leaf 0x1ee2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1aa3144a855)) (.fork (leaf 0xfa1d432855) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x20230440841)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1b22e44c889) (leaf 0x1418d2))) (.fork (.fork (leaf 0xd619431823) (leaf 0xd65a5348)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d633c658c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x129822))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1c22844f899) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1c237c6789f)) (.fork (leaf 0x14624c41803) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1da3ac728e3)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1e635469893)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xd212423809) (leaf 0x7a0d416825)) (.fork (leaf 0x17a2c45682d) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16e27c4c897) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xcf597242)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1de33c6588f)) (.fork (leaf 0xe21b43282d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x610a212422843084)) (.fork (leaf 0x1622a453889) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f23a4728c9)) (.fork (leaf 0x19e2bc4788b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc05792f0)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ae34c63897)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10e615428))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x2023fc4087f)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x17a2844e88d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xdd5b324a)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d234464889)) (.fork (leaf 0xce18c23827) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b23544c859)) (.fork (leaf 0x1021fc3785f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1762d459893) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1e2344668c9)) (.fork (leaf 0x108a0f) (leaf 0x130830))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xba16c0e81b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xcb58f240)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a233c6384f)) (.fork (leaf 0xe21b43584d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x10a13f) (leaf 0x87)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19a2744680d) (leaf 0x125e44274))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xbc5712e0)) (leaf 0x1ee2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b235c69857)) (.fork (leaf 0xfe1dc39857) (leaf 0x10c611266))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xb215c2a853)) (.fork (leaf 0x15e29c4782f) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x17627c4d893) (leaf 0x142854))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x12589a)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d21c434867) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x2023e4748d9)) (.fork (leaf 0x14e29451883) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1922a444809) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xb355f2bc)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba3646a895)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x106605262))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xda1ac1682b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1da394668ad)) (.fork (leaf 0x13225c4a889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xd2d9e33a)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe21bc3582f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x18620c21803)) (.fork (leaf 0x1d22e454889) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1da3ac5586b)) (.fork (leaf 0x16224446889) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xc3d802fe)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021e42c839) (leaf 0x11161b268))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x145683504))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe05b924c)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc3219ac5eb0be2186a198ca4914a90cbe44789bb109d0cb630a8b030c2d0cae3e585d70c290ca65168a7686471cbc3968196863b1a244d2431581da1af2186c8b1032d0c2e532876b16321d8a182c88d111e29da181c5f9160617da180c6bd161e1aea17fca27145629da17ec87f164621f217cc7fd143225720a3c14714cd0bde2158adb08590bd6412899c81a7034c3308a6a85e71ebc34982ec85e3208c177c7f110990bb62ad89b70d790bae0d382d7100e2212026ca6b07f21004026843703490ba60718489029d0b965328a2f0ec10b8e0dc87230ca6192a170c0e308490b7e0dc86530d1e192a16ec37906ea069216bc8911116069a166c55911222142160c3c5097d0aee48082ba857f0cac1968182828f051c46b82bb920a069a15bcacb0e910ad653281fb157607da0a3ca6711a6051c46b42b386360c5c0c142b185fa0c0c0d242af9e263c8a11ec23d1aa50ab611e8d50855708f46a7429b847a353214cc23d1a9507760ee8c6685270774632427d83ba318a13cc1dd18c109de0ee8c5e83d307a462c427583d2315a139c1e918a909c60f48c5284df07a462841ed83da30ea136c1ed187109ae0f68c3684d307b461a426783da30ca132c00b1855098e10b8bda84c3085c5ec425f842e2f5a12ec21717a9096e0488bb883eb07d45d4425983ea2e9a104c209173508761048b9883cb2e2c10e81e516f9093610e8b7884970c8c0c142438de6196436142418c6218cc53b423d9a8e00046a442398ede1dc43b98775034e08a645188a514ed088e4a6894f032d082e3618af10d8107be5d88bb300c716a40318a6680eb16f403a8a6483db30bc0dc8c3083d3313462780e483c330f45598c3e83bf31a4635811a83bb316c0de8c5c8157307460d8aab17e502560558c068017002c60b8c0703b6002c0f58217182e02545e58bdb17d6002c10b8091182e025460c8bff18022fcc5f38bd904462f220edcaa717bd02566038bc115362f0a005c229012a085c5ee81eb179e082c5df81f5175e077c0ee81e103d207b40ed800b1e423c7c59f400b80162d320edc1db16b507b60f68b6483d307a45b941e183c22e0a0eec1dd1725077e0f78ba0812b085c0f5809103ea08245f78bf117be2f6c5e58bcd17862eec5d48b9b047207940ef8b7b16fa2ddc5b5809516d108e65c5860f170d08a610b81eb0122300c6028bf304422fac5ed8bcd04472ee45d88a95176508865f98aa117bd087610e8b6703522da210ec1df16d5085e5e881bb17a507ae048820b1779024610b821d03d607940ef8b8d171e2e1c5bd8b7d16ee2dac0488b68843b08245ce421783ea2eaa105c20b041207bc5cf420b83ea2eb2104cb9500062e5a0facba303562e920f7c1dd03d62e420eec1e103ba2e020f0c1e903c22dc20f4c1ed03d22d8a0f6c1ed03de3c7c78e8b3c83df002c5a541ed83b62d620f5c1dd03ca2dfa0eec1e103ba2dba0f0c1e903c22d820f4c1e903d63c7478d8b3a83d7002c5a441e983b62d5a0f2c1dd03be2db20eec1e103ba2d7a0f0c1e103ca3c6c78c8b3883cb002c5a341e183b62d520efc1dd16ba077c0f08f171e2a2cd20f0c00b1685077e0ed8b5083bb07740ef8f191e2e2cda0efc00b168907765a981db94ba2d3a005ca59168100260048aef001507660048aed0015072e0048aeb001507260048ae9001506fe0048ae10015001e0048acf001500160028a87000d06f60028a85000d06ee0028a83000d000e0028a81000d00060008a7f000506e60008a7d000506ae0008a7b000506a60008a790005069e52f8a5b14e5069652e8a5914e1065e52d8a5f14dd060e52c8a5d14d906060058a57001105fe520800a82fb28fc005417b9472002a0bcc9d9001505de4eb800a82eb24f4005414d903e001a0a4c81b000d051e40c8006828b205c0034143902a001a0a0c811000d04f6407800682771f9400141398fb6002a09bc7d9001504d63eb800a826719fc00341298cfa001a091c67b000d044633c8006821f19dc00341058cea001a07dc673000d03e6338800681ef19bc00340f58cda001a079c649000503c6322800281df190400140ed8c7e000a075c5cb000d03a62e3800681cf170c00340db8b82001a068c5bf000d03062c980028177164400140b98b1e000a05bc587000d02d62c280068167160c00340a98b02001a053c57f000d026e2bc8006812f152400140958a86000a048c54100050236003853f0009022e003853d00090226003853b0009021e00385390009021600385370009020e0038535000902060018533000101fe0018531000101f6001852f000101ee001852d000101e6001852b000101de0018529000101be27e800880d313dc004406789560022032c4a90011017e15b800480b70abc002405984f2000202bc27300010156137800080a709ac004405181f20012027c0f70009013607a8004809703c4002404981da001201fc0b7000100f605a80008077023400240398112001201bc087000900d604280048067020c002403181020012017c07f000900ae03d80048053015c000402780aa0012012c0530009008e027800480430134002401f8052000200ec0270001006e0028021000d0066002801d000d005e002801b000d00560028019000d004e00080150005004600080130005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x37405e44a39c12382c251853a85eb26dc17a4481800213d223fc1b90792031405e40c984020324240847e8b7b06a425d43ff83720ffa0fbca6501ae07da198c1b90226037c05e400980120cc2225c5db089516e60d583a88a3728bc51882e114c9140e1b58adb06d907662fd8afd0c0103f61d381d908d2140c28d40cb837a10e406c815b019603f22d5c7d50012273c49b8a54811f06ec04745a98ed229922d2c76514c9167e3b38a64800f001c3ef4347868e299a2cbc0010fd107260e489da8b2b257c53545938396290a2c8c1d90a350e6e1cd8a688b1f06ec2e8458d91aa299a13dc00104f5162e46b8a668b13000c2c44587837e24fa1fcc3f914d516160dc80bc868b0d1453343498692299a1a5c34b14cd0d3e1a78a66869b0d345334583837a1a0215cc00505710fde1fb8a6a87f70fec53545818372192a0f9c1f314c907e60fc8a648aff2584535457d92c629aa2bdc96514d515760ec8a508a47002452a430b92b629aa135c1ab0b2d097e0048522841329943b8830a83b71be44dd86c0812709ac0498c25183618ac60e40938aba097c60381db04be301c2ae809304122fe45f0825d09f607bc12c821d0a5209345ba8a8b16ed076e5f98bf703b60822049c09317bd10f6704843d1c1515e627680e303d515de08a80dd029d15d664f86fb19410be617c8a6a8adf0f3c0c1456393422c944cc45298a522e2212fc25f181d0d4e1a98ee68ac30d4c772455d84be30420f7c1ef176913ee27d8bc485970b1c16589cd13311536532807304aa07c22a5c1d3156a075a2a4c7fd11b5151e678877719e5151670489071c15150e678877d19e51506696824f1a5514fe67f8d0119e233cc6728acd19b914f66db88931b7114ee48a8a768a731d84532453781c610b215fc2bf097d14d64d884d08a67299c18783a1069d13a616b84e9034d14c650b8a1114ed14be535828f09aa0fe2296c90311fe29da295c4ed03e1126e53281ff03f10ec6534839d07620e6a1c6c10d046a08ba184ca650b760b92132c4910206116a130c82d0aa6213212dc68f0d2a065a127c24f0fa62992110c5bb0c29085e1c6890714cd07b635186a5032d07ae24b849a83d306a42a541e18d3e1a640cb41dd904a26bc42a409586ee0dcc53a40919b6e0c246dc400b83c214ac0ee81e903ea312c0f6826104b6002c04881eb042e30ac60d8c2d044202545ef8c1d0bca2eca04acbb9179a02545ef8c1d0c0a2f0a04acbdb17922f645f68bff012a304a12dc25b17ce09940558bfa84c30994055826117fe30540058c2c8a57077c63a41e19912321c2958c7703c114ae0fa8c4704ea0a4c136c1df18e507d6136852b04be30540fa8261180114ae614825f181e301c6138c1d155a306a12fc1f517fa2fec110820983ca2f8a0fac1e504b62fa20f2c25f0a5614b40fa82090a520792296c1ef176d14ae27d8bc68a532e142b98b868a4f34e40038d3a8a4b35cc0028d748a4336044148d828a3f390c49c8e448a3b3ae44dc8eba86a70d4c7718a1d1dc10d4e1a98a6a8a333c0c0ec8f0484c73c2c0048f0c84c3096c5f6826309f607ac5e5425b84c214640f7825a8a3313ec5e445179ace0aa46b241f183e2299227fc0d902b6055227eccf1042633ca27dcbc100ea2f0a27cca6706220a0c1a744f794361c7450344f5853e0b4413d44e98fee2152272c7730ee20b5a142c00105860a1226fc14d034d13764e189ab133d0a16142827a89a32684593899a899716843a444bd928226c44cf44bb8baa153c2a5414394d61fec4b28143029a21fa25bc5d30baa065a257c825095b26bc4cf44ab94ca16bc30b80eb0ecd12a674c843f1d35129e5358961163e258a252c8d114cd0126532804900da0692251ce091c160fcc48e8a66894327fc5958a0684970c7c12541fb83f6299224fc99b1626268a24eca1d14d5126e1538424891b250c4a2819681b7186406d848b8c4a069a0c4c1870312060a242c45f08d229d2240ca9703a911fe10080c903ad11f607081f088f720bc418819688e310dc21c81a488b311842358a7488af228445381a681b7186406d861488ab234c533445392ba29aa0fbc20103f101260f881f70092114610181a4889f246448f81a6889b0a7421b8429885e2ae4214444b8b3a17e2224c7110e1a29da223c70f0e2a29da1a9cee11dc60d4c5108a66887b244448681a687831f2c1e0442389aa0d1a210cab702a5107e3c18a76883b0b5c428441b9056213220ccca51975105e678820719e5104e49b8a76882316bc3b3440f95f2187a206c8db14cd0ca6514832888030c14427431581e20c521ffc6550c950fbe44e83ee87fb3b340e48ece87e738241bd8e0a87df18a449f43e7945228b418243df9bb637c21e9c689139a20941bf43d19ca206fc72943cb939a26921dfceed077d0f063d785d7149a1a4c19b87a686830d0477b43bf86823bd21c1c38314cd0eee30d8af70c390ece3d783ba85230a441d943bd90de219442743bb8d2604121d9c80114d5041635f81050d790eae49c857106590ea62e98596870b04a408886ba87070d2c56a834c86ff267c599899c86fb1bd437c8a7686b73a6421d8e9a86a73b8426b8ee286a32134591884a8687243c53b43419de2072c779433f81ea03dc35d433d936e2094349899c867315c419543378e661cc40cb430d9166)) (q (ReplayFast.packedGroup 6 0x1da63268580861328bc2dd830901f2167a3b3ca051666280a3adc76f0eb51d960d384e90fee2bd44294763927215c444041dd8ffa07723b0c581032d1d7e15184288c9f065c32785808ebb1234257475b8eea29da3acce011c2d1d5616b81a7100e221a3a9c7f910a1029e35e80a70d851d4612d899a8e9f2c1c35f42f582360bd210bc21703491d1676184991d891d0e31e851f0682173c13683bf052510ce2198a748e7f1dcc0d3473b8ee6163a39bc25314e91c9e3938b210e6d1ce62ac87348e6f15a44e688828e6b26dc394c84f16362142393c569139a220238fc7730b3d1c5e16b81a70ff20772241c433090610b22d9c7730b66167a374c9330b7615c430a40b58aae213c37480b515f617fa383c453022215ea381c559109e02dc35f4701826603ec2d446ff8c3e2c0430c46fd935e1ff4054c84d0152215237dc5570c4a17fa378c6230b62186a377ca670ffa289422a46ed8ab626fc42646eb8b6e09aa342c9250ab6169c3db85f889b31ebc342449d89b212722a6ca6509da038c2a646e9816a02a42fd46e78c4616842fe46e594d6197c4e0857c8343270c4d389a2833f06840cf866c8dc319744bb830a8db7270c4d489a28d0b1a143d346d994ce0a341ba834e8daf047c090824a8cc30b5c3bf86608d9b15440f446cb94ca080406b81fa8d9301d403986148d731fbc40185968d1b1a4434681968d6f154c0f446b387920f1c0c146b181861abe06f85848d5b030c07f858481d71a744e6899881cf039c075861a8d57168c31185fc8d5329ac2bd857d0ff219740d341498afa052422946978fe6165a34ac7ab02d71a4c3d3416582ca05ac16e41898306062405e468b94362802343ca97069907ee53281f9153a07ea210c42102a1135e26484d7140115be1e6856e8a5f29ac0678477051e14bc57183f68d030a0c13d467f854609ea33ec28704f519ee0ad815f05b919e606e85848cef0f741ed81828ceb056c0af81a48ce71a4c4db84d08ce3210c424845289af287426b8a6a8a6b1a4c29a466f94322504500466d85b20b6c0c1466b9292252c0cb4661860a1de416b464b9292192640485968c8f385c70c83f31bfa377c6f4464589da038421246439cea3a2214dce651c720a6a320ce0f1c4518fe6f28dfe8bcb37946fc45cb9b7a374a2e4c2591b4d171e6c98da68a4f364c6d645218a4e14822e2ccf71a15170e67b8d108b830fbc67045bf999633822a0cccb19cd09de13b8cba83bf077c64b453b98fa325a294c1df1921149663e8c908a2f145c2e58dfa8a2f145c2e48de68a2f0a642e38dd4853309c42a08dbe84e309642928da884b3145c12c82710532357228bc5171b29096628e82590b8a348a28ec5190b86343228cc3fd0b8233e21fec3ef0b7e338a1f7c3ef0a7633321f7c2770a5232f213bc26f04ee329a137c1df04de324a0efc26703be31fa0dfc923037e0fba1d4c8b30b3606ac39285b7075107960f285e4843b0794605821d0a3a308a133c1e504ce1464606435387fa0d4a2e6c5cd06a517461fe85d08c7b17342e8463b9d2a3aa231cce971d4d18de74a8ea68c6739b474146319cda3a02310ce2f0559184e7028e1c8c1f381c70d460d9c0a386a305cddb1be518266d98dc88c0f36d46e446059b6a372a2fac27d1b3d08f668b823c8be7346411e45ef99de340a2f6cced1a0517ae6778d048bd3330c66b400b801632ca2f3c00b19611796605826683cb17940f28be48bcb2f845fc42639df6098a149cef904c509d677d8efe84db3be477f40938126326a126c0931931002e049800b193907d61268c8081271794136829304ea024c0fa8c488bcb093464245db849a320a131cefd04c50d06777834086a73b7c1a945d19dba0d4a2b0cedb0ac1173e76c856087fb3adc1fe45cd9d6a0ff227dceb309f5147e75884fa89eb3ab427a42ad9c820ab2155ce3f05550f4671e83d10a3e392a1e8c3d11cb1172e6f185c99ba2171e6dd85419b4a149628b8d9084fb358c13e42799ac209e2139cd5f04e514866ad82708a2f0a6429085251ab2145c6b445258a4a35da290c5211b0908f6694823c84d3349c134425d9a4a0972293cd2104b10a662e282990a4e347c2a08d2e8a4f149c69e45c59a12170e67a85c199be16fe664853b997214a66518277991e09be0ef8c7a84cf308410e41df8a3a077c13b826f1882307c13341df83be31b228ecc090a332f845fa41ef96ee07ba157cb7503dd098e15782630a323c22131c2631e210abe157851d0a323c1a28ec2631e1d0ff61fe8ecb0a3a3b021fec3fd1da913ee27d8ec90a3a3afa27dc3fd1da513d627a8ec70a3a3af227ac3fd1da10ab6156851f1c9d0ab61e88e5c85570aac28f8e4c85570f4472d429b8536147c724429b87a2395a13ec27d0536145c6b8429b8a4a35fa13ec5211b1909e613c827d0a2e35ba13ec5251af909e62908d8a84e709cc13c85171ad909e62928d7a84e714846c4427184e209cc28b8d6a84e714946bc42718a42361a11ec23d04e2150469b42718a4e3512134c2ad04d2150469a42698a4e350a12ec2ab04ba1504699425d8a4e350212cc29b04b2150469842598a4e34fa126c24d04fa024c6228272849b077c638421d843a09e41388269188508760ef8c6e83df097427d81ef04b2087412685288977096c23d81970ada12ea05ec1b9022a) (q (ReplayFast.packedGroup 6 0x384c1e8c8c91c4e0f424aec96d1d35256e64f84471941254e64f8173194100e601b803b03a500ce019803903a525262fe8af10bfd1f6e37b87da928f04a40d3486590ca147a49fc48d0fea165a320cdb715ba36e214dc641053522062b88880927b167c58685a48217041c08581829277197c4d88452926f073c01a81d49253299466d854719ca33ea430c55b10c12476244842b15b61aba48dc0a10cd911461008450922f0c64212c4c9097d016e212805b0859118e6788cf30a861e1c53b445d88c6117229fcd010a7e336c6724915880e10241b2491387ae19fa488c4e50f0a069a23eca6509da11f2487c8c71cf92436248814e920f168c0d348ff89121092357c48908590dae08a86ae8617034c185436986d62b5c1b448f7851a0692475c7c90a7123964728a6a91cf20dc00181a491cb1654584857a91c7000c1c081a491c3037c21248db936e269246cc9af10390096012802102a5235e51788c314c92356030834a91a714f46e048d189c613cc5034687924a24ac533830f073513e618882830d0e13e2245c6230915212630c8aff0c391a0618882a30d01210e02f81a4902717642fe46b7898e1b12348c5e10d2215b435b434594ce0d1456f83468e8b06f40d347438cd61a5a310c923125229da2edc2911092165a2c6ca67102616322e6c7450e85157e3a285cc8a43210c310429b8abe210c14d44f58e8a13d21e8c84307a10abe15785da84b310d429041ef855e10d40f782591b5909ce21a82728a330abc0f785191a2109e621a82788beb10d42fa424d855e09320fac2af03e9077e0f782af03bd024e157809284e30abc21a81ef04e117260f782af086a17222e0c2af03de17021fec2af03de0ff228bc1ef086a0abc28b429983de0abc21a82991ba514a60f782af0a51147615781ef0a39232e0f782af0a32342a13bc2af03de09da137c2af03de09ba133c2af03de099a055c2af03de02aa1f7c2af03de0fbc67345e9801617a231ec7450c790d4e3a283528ba31d142e844fb8e8a13ea28fc7450a3d18ce2af86328c63157c31842ab90860aaa156c8431c620ab2464c55f1cd1231e2af8e6a8fff24a42ae42918ffe0a4453348c381c2161245fc7ad113522e653581a508e20a341fd41178226045c0c148b581c607e2453caa9045d2296533819711321fc422a41218baa1a7c366411f823e04840c148a38e421c745328249155208ba450c41719fd226e3e5869d0f4d162e2c68b1b0b15226645688af032d225e24480df029d2256533830f05ba0e0a444ccf1042233ca164c2c30592060a442c72b145e27fa075ca4d01d50d561aa835703e118ae60e862b183521fe2ec8bde90ef299c6f083f3043921c653284ed01c607ca437c66b032e1fd44b3486d8cd620fc0cb486b8232092411748659d4a3a1474648618f6e1af242fce99106e3a6a42ec1ef055e09bc20c82770aea323242dc2491097038c0aa470f993e1c3a420c3410b9e0efc42048499046209c0cb4751936e1d42423c3b5061e0d92422c9af134520fe5358a190bcf1fd4229400b855e179c3b7883f00151dbe3cc8c768abf397c4a88e60855f30f40698c3e83df07bc2af82ae886b10d43b78a66908738d44958e3290833c04131483f83ea024a41ec10d1077121c22d4839813229a241bc97712ea069a41ac1190236266a370c6e114d520ce24c848913452086535865d0fe6114a40fc2a7076a0dba2d9c5b314c90a9613d87e7054a273443e409b813602cc30b481d94d6069c35487f9029a215240dca2f0ecd206651784ef06dd1bee31285570df62bec2fd471f94ca16bc38f48178c4e18a453b48158c4616bc30f481395fa1032408c1a70ace036a407c6230b5e186a406c48908b516e62da85b8901729ac3c689af0dfa1f7a402c7b70ab60c0a3b1c3b5139a1d8a401c995131e27fa180c9bf0cbe0c02400c9b9109d1fbe2ad89b704b604123f6c2870fcd198e4e6857110f90516427814510990116022849701c6045c0a742438d12090a327c19703c2198c32747e9850e29ac4a0865d0fc51f9e150827a8fcb26bc53547e394d60a244d784528fc316ec196462f88e20bda316c62f0c5a29da3a9c2d70ea6069a028c425085a0a7402881a48ecb0b5c3b247df85ae069c3fc88548fbb16ec3b64307860e0692362c4e3097d090e379865904862bd4362445d88ba29d2004ca2b00111f6e37981a68fb30d6c75147d785920b0c0cd47d58b5e0cb23e9ce8d1d3d1f1664f817119411efe06c843905ed1396678878119e5133e2ba8c8d0a4911ce2398411899e164210ecde91bfa384a0f2ca6505ae139420840ab83ca02ac10e47b185920b0c3bc47a9993e1c2c650479b9d3225dc74d4799993e058c65043879c120e1c705472791221c9a327c2230c9d1e5e32c870b0d851e5673c8e8c8e9f1d3c360479389de13843b34791998e333a3c4c78914c91ce644887388ed3096c3b4477f929a1dfa3c2ccf10f0a33ca227ce09089e382a07cc59f01f214e2004c9c900111e3e4db899a8f1b29ac4a087fd135e1c1a3c5c2a308491e2633382088eff1fc42cb477d85aa0b3c0c1419b8332066c0c14779831a063c0c1477791022c8444147758ace22021e9c9b707a51d0e742835b0c6e3a4475187428edf35541488d56886b35543ff8d56886710d4219476b94d625044d7865d05f1) (ReplayFast.packedGroup 6 0x1462305c9f10c150f7e4f883de83bf21fc0ef43f990fe29e41fc45c190fe29e42e043fd90fe29e41fe451793e229e443f86330a2d14a643f85288a3b21fc53c851c919721fc53c88ca84ef21fc53c827684df21fc13740ab90fe02aa20cca7908310fbe53c887f07dd17a653c85e8801729e40058cc319b10d0629f8340877f14fc1df4a9f93e2375a54dca7919812a6653c8cbe952f27c46ec48f794d223dc53a83af07352a5624e84c714010f2e34e89af149a250441283ca8ddf24943774a9385ae1dda547c9330ada21f239fc7710e7d2a3606285848cc724cc33142998bae24cc378881084e329e44f8887f04e2172c2fe8298908314fc2e88840951725444064a89882e336a543c8e7037620da542c09914d12a0e67e8cc70b7d008601082fa9503239c21348ff89da23fa53fc657118d29f653c887f0a5210643b78276841b083453a45c38b8609724a3c9af1282266a0fdca6501c607ea06ac941108902fe06a80bf0b09190606789468bfb19046d1453f9dd213bc775416799d614fa0b2c16502ce0252108c5fd15e61802035c07500d6187a107c211041e069253dc0c50cf129e665a8193196d22865328cdd19d22282539ce8d1c260d9a538c90f1d2129be2e38a6d8b8a09621d6c23b0759298e2f2829a94c311440d2806103ad297e1b68a9d06dd297606380bc94b724ac1cd4a5990fe301c315826e84cf21fc13346c399a233943614a57917e36ba52aca67124a169c2524a53905620b40cb4a5180c6073a2bdca6b135e15ea133c62b04cd293e5348aa90735238633b82a711c1273e33b833092331a8c2c048f7873e273a3a2c38112321d123c9c4ed0f260c8c532404d94d60694146804c857323dc16e82b90349292e1bc806b0a050ae623882b8948f097467d8d0e809f013c0d2436787a239e21b2c36515be0d9a51fca3f13fd00b60168182948721dc1e84a41830a229a01bc347006e0d3a2f9c0e108fd0976319825c84b318cc12c42698c6609a22e4c6330be508f6319823c84e318cc13843f98c66172214cc63305310fde53584d5019e0fdc57183f8947f2c5c5044a3d941a205a510c47d033229923a2c74503490a5614a827a898702742ec84c287d70a441f5857b093a288251dc5951473052409981a68863038c2184a3786de00c41b24a3589c213bc5034a33924a156c2fc4a1f943e22ac5014965819e08d43bc805d039d1e9e2eb87ad0f4d25164a289648f2333fc29f85470f2128c616b84e90ab21ca2511c4c709c20c84510c191097d251e26a81ce91cf110c22281a48ad715ac3b046e9993e1c4c65046c3882e33ea2c8c44511cd029e05389470d85130e3e786e8860f130c2c840919b6e36e40488306828f051c5334a1d800a069a473c44311cd274e3de8907849e08ba0a3c907028d2406533890113a5285603c807d0d06195433480f2940b252c1ff48ff81c623fa4fec7230e4a065a22bcdb708ae36e24fdc32513fd27e624e84c5140d27de124811905d117fe2ff8af10d5518ce68e87bd1a35024e319809313ea3252049c093195927d664f8ca1191a2b0a4f8cdcf064a37323b0c5dd0d9903ce3358760817702ec0798196896312742588a0687b3061c1ec88c289af135c26a89ef928229aa4afc29704f5177e27182e08b2b29ac2ca8b1d0af905862ef85e1032d023e0b0815d14e900e62ce826a806706942288061006600e44af808e93db268c588899883d707ac24b82a715c6109a4e5ca69061e0ed453482bd139527a612782490b3d05ae52687c90bae05aa4efca4d03da1f244edc5d70f4d27667098e150a8a37d42f2431d939a0c721a1c90b0685275e37989d58cb61b0a192c32514d1274e3fd858c8b7b01ec2de49d1891621224e7c3a714e9272e1d0839a938f1fcc37647ed91321fb22ffc5a30c4617fa4e2c3d707b2225a4c6c9330fc105be0ea8a9703ad059e0b3816f05b916f612d85bc92db33c41078cf2869b299c1a68a97069d24fe551822e8bdf286431845eb8bde17ac6788cf319d233745668cda918f29ac50d845281d317ec07485f88c63280458c8a08886b031c19842ad855a10d2139c2ad0c61097612e8272849b09346564633812632ba21ac8c70c6509f64638e7e84f309e421a827d1b4124c613c8d9c917f09e46cd42ab9c5a0aaa44bc0a112d921be50c886e90db12344c647ed80fe24fa2edc081129a176a3a1c07f0e851f9e4368a6a8fcb175c45f44f1859e0c5c3f64333945e299427888b480af045444b405580ae0154199836e86130c2453247e3878e1fb23bfc82b0efd0a261418289050e1f9442a47c1850e1f8a372c5d70f82189c30c46b188ca1b92325c8b10c951a0607f86b08b170f1c151867c8a6f138c29b42d185a21f9a090c82d02410b1616283d70d0112061e68311050e12021b5c3d906d511ce2c58a66801324c400443ad875a11ca142c3c7063e0a8c142470f8e1e328229dc2af0a752706187881e937b26dc0a2484d8ffa26bc42649bb813a29a24daca2f140926ae1eb83d903051f1e2ab885289b31f1c39584d88fcf0f5c3f349a19c560aaa4c6c19703c219a438c8964931726dc4c3c55b109925fe4a08a19141125ee4558a1f12f31c7440d496d8146060a4b2c6570b0104862b5812092c70674362493b927629aa4b0c7fd0dd91486290863092bf00ac01781d29193)))) (q (q (ReplayFast.packedGroup 6 0x1c457e4159820619d40ac4b0b8f521ba40d34737848a1cda4b0c92512c10d9e27d8e1306ce0472053c0a70af925163d78944960b13b45854a5d830e297230bc61d160a185a585c2a70861276e492855b06a1252e3d789da85f329ac4df865512960be212ac25514c926d639589b496130464288845a960f05a40d24b0194d6114e4d8894108a51f4e220843f14e90ac60d282b100860bea08ece8506b61f4a08ac11d02291b7607286dd029d06560ca8680899f133c57fc76f133925764ae8e98808f15cc023861495fb299427180e303e122d653284e31169133e29d899d099e1dfa110c7c9044100462708010822b04540c14af599f609a2570c7730995273e45f89ce81e7199432880f29537155c31285fa953316ec2cf4a559652295243cc87910ea274254bcdc50c150c1e5f98c07060e18ac5414845904a2112541ca6d0a8e13f2539c4fd0b82151c53648578b5e163a3fbc7fd10ad0a7e167829e8b8f368c29e85c6812302440dd84568b1b24942a8835089d3209427441478b1a051a256ca53095916363fb858c8807119c06784d5080509d648880031549098e13a82628ad30b5c2b442ab9c260aaa511c48b042128561248a4091bb24c46d745698ad2220a1ecc5a3120a2372084c10907b10db603a836c852710cc201426d84da0a4a22ac59d08a924a64948abe8c93250c3244a09815614924e7cdaf077f371443b43539cf63a34752851f06a609b41df829292cb29b429348e18ae21f3c4c648a982022bd227ace7b1d1a3a9428f835304ea098c1dfc3bf09ea3a7c750835b114739bc321485d9b1e16e2413ccc7199e1504570458b9012162a3f6ce031c2d16e6293853d15b113f666383fd14da2a24465420d99e233cc27e820c8b2329cc74f41a39d32164474d40118022003c470407f80fe01dc2dc4013834600444e7400d802600344b2468780f602043f6416b8f5e05aa2fac68714d1175641385d510b91726040872d142910d61e4818d086909e62e48278847b08f413c4341847a17d213ac34104e909b61a0826c8c172a5c305489b952e37ba43bca971bd909361268a9a8127024c54d42699a2a09a23bfccab15311d0e526889a8c9f27f4327471b9412299a324c8a90c911a6e1e28a228ad71a6c2b545bd80ee16f21b8c37909da0c3c1da806d054e0dc22edc07f0bb513e627c8a668e3301ec3a146ef8326228a23cc3c30206119c406423f88f208fa34cc7190d311b0e2cd871a8d231bbc53344f1878e13c2319c8270d21162e456877e86230c442c545198a322a0a2e2c63310ed02ee3618a82812f025c05d42598b8a096257bc0d315ed23ae53285bb11d5232e465825895f307c401781f8936733ec2e1451993661b0a12ec51904b92bde53589af0ffa114a520c23514812bd611a8191045d2a8e2d8858e81b7122c55180da95d710642a045c58b82105c2e2448d933226bc35186a514a612324d9caeb19f5126e24d86308f7329144d987b90ffd0eae3e783aa908b25044224af1875e29d253dc0ff14f5214e3fb888b10a52bbe4f4822e95db205c1084aeb8a8e3372572cae504b1087610e83d095d309f47484ae7813a29a2572caa70b892a7e2b3884891a7234c54f4a238a1e288a571cdab15b12b86541841719f52b56526849912822094422448d891a2b521b7c30f012a0dba56fc3dd07b6225a24dc94d06462ab4111424794ca091c24d4add9a2609a2473c18d0ef2092c33f480f8146092c56e45019d32239c74d440f901e122c207423f8a020e9c11f499d99522a624ccc99d165e266256ec0a1112e0b2433f45ef928217ba56dc06d03f92b666e08a9e86d300bc01d836895af37a46fe44e9924a13a256ac99f162a268a569cac503e52b4620c8cd0954f10642df47459c12382c1c3874494df16bc553456189ea0efe2b083be8b9729bc2e5491f9b3236aa3a2c91f0e892b3e1878a4e959b01d430f4acb9b822a7c6f44a09943228222bdc7fd0af52b26552800512212a0e6688cdb125233945414ac39432282a55fcd0f04b9210e1b78a3710850c1e5f98c070c56170214fc29f04f508fe11f83068a3b147412c44e985ae13a2543c557109d276674c8a871d351bce379865b0d8118ce6f58dfd13b218cc709416182c2065c2b681e895731ff44d78ab8957b29ac3fe89af144a114a55cc65d12cd171e2e385ca956f088c25045b9864616e22c2c0c70b092ad6507876691370cdc44d4ab38aaa18940ec4ab1955e065a46dc82511b505ae395816a955f06a425d41058ab626dc08249d78d1226c44eb4231848a08c4117494589160762252c7fd09491a6634c866912891fd649c83b9101d19263fa8648908313ec42046ef8b4e1bba4d2c0a30ef124d60c2886a870338241c08e0a91c726bc41289a48a4724d42914811924a0b5c0ee480f901e2042227ce091c160e1c471844e955b16742dc4a098ffa11521ecc0c307b113ce27984e314112aae3e58298954f022c044848b0c3e2be44074aa599e2083c6794aa39602187a550c0c30b0913a6394855709d129e60dd81a6914b249445249f18002225a443c5b508f50a9649982a487f30fe42e5487f91062be4443423384660914117485d8ada1b3238dc71b0b7118ce1f98dde8b9f173c1df45cd94f221fc42e453f8a7e17322e5c9f10b9507be53c887f0c6607ba28cc87f14f2) (q (ReplayFast.packedGroup 6 0x3aac192815b02be2994084823503a1032e7558a6b08ce04241fb8287112d00de53383a5125607b441289b70f5e156c0a281050e06069c2eb80e8804b22cc458800914ca038c0b8832511563aac012848903aa00dc0128633061a1954179403781963aac1e18a6709aa26dc0f6882514ce0bcc3d7855b0fde034c35f847502d222e40dd80ef006d032e12480ca83ab00945358633061a195417940cb82320552012c2351d56002453288ab14ce079c26a80cf03c6033c233810301c6122401280cb03a9079e53588b3116207b4526894111c612640048a6501c63aac08188ab064a2cb4124814f0ae62c6406b810914d2299c3b083370c020742065c201019500960af8025027d078e10181e683ab0f0c0d28471051a100a0e8c185138a246c44b895f006507367058387042d05c645888b302e2065c0d484ba83971f1427e41719156299c5348eab064a06e444b8283058e0e8452783590699050624581a70b62187209ac1190a222714406412b832e294c25b8551028a122c2fd400991e20022092c13d02822142079c91b0142028c44b856f0cf903c6329886081df0a4420e40e78bba1b342a883bc819b22cc45880f30619019e1e1851105a620f2025c9cd15250026547830d037229a4755891b001229a404e88e0801322ac533832514d23aac41c8a8f061a06e4459822311620c8c596809d138a225c00482230646012c3328768809724e45338eab14d227140dc8897091202742dd80a50232019c53483931d5627140dc8897013a0294066800514d20e4c49c8eab0912271458489b9013a16ec05285110232093c1298215043609144f482e50fc2186c07280f101da15cc0a988c701ce299c2668213071e0754025817081cf0ebc22c848508ba2c8419a82ec819b3aac2448b090232033407780ed01ce0c4453340e794d60ffa066c08b000a021c49c85bb1d5612241d780cd127226e407280f1029e05542b9861d11aa0edc073838f0cea05c40b4820a81cf3aac242845d08b22c842f882ec819b16044cb8989076a1d52033c48b0c3618741278573029e134c12d8a050b0229ac06984d5050e0fec33e4009949e0e8c495839d0742002404e85bb0372225c75589c5014a028c08c848904460c8c0338eab0a2211e4535895f09122c244dc811904460c8c33280f30ca20b944cb898903da03340958163024a19d411781e3011202143b88781147612740f340cd823212240a8885b0ae61694099857f05220b44499887c80cf019c755851108f224ac4af8489161226e4095815f024a19d40dd80cd082a018410781cd067618041688993130a160a066ceab0b76046406680ed0b4a1db43e48a14819b16ec4f4867503763aac2448b090256144408c80cd01ca053c2b980e70eae2632073c59f0f9208bc16b88e7104a0a22066c9e91d5604642d289191481019e42d80671d56144423c8a6b074224ac4e28489161226e404e80a5023224cc357862301ce2c9430e406793d22c9a004c25b165e156c4af8eab09122c244dc85bb023203340e880e50e960c5409a84510ab626e418a87bb01da3aac08c8067165623541298a7503960024200445182a615cc4c641d187fe0c4453540cd92be3aac08c848913d22ca459585a50b020b7c1ff89f701a629ac011818508a2135414380cd03a222e2597c6650ed1074603081d09657156c755848901ca03b458c820b0e2605a40d281bb034e20940a24b2990b62c9e2d685a4964b093c2b981508d5f0b5c4128a870e2d160e16b887e882b29ac32b8a1b0df628ea0f3c0610399078e2d2858303ce078c4bb86ae87f710541fd495f84fe257a591caf310a123560ae816d0415231e430847914d61fe44634171834a19d40b8820a871f299c266838f11a92c8653586230c4a1c5a23ac15f08e91d8641681ed0ec12c7e310884e951f15b441685bc951320c454747ff8ffe2a22172c24f04920b9258dc5a10b1d132653384c906320d1a58cc1550046053a057c06106f20d2a056c8eb015a02bc072814e936b29ac32f8a1b029122164da8b3111092c5e50d8a02962b197c50d857c808f299424b80e3029e010c023845100ea0ad23c7c6930f1d180624e84c9140d03260c28235019107660ec86010bf6018c4958346946f061408980c70cf1127e4d7849e8aeb26742ba45558aaa1b0435e87bb0891044609481110415142e2858a6893df0ba40aa802300a1097612e8abe913b38541e845f78cbe231a06bc15b01ae055220cc1030922106211cc5f7113a08e2267c2af191a32542674791999e2284675879082c311ec0b0457b876a0a9c51b45198af629aa1f7c84308e227bc51a425d84ce0abc64a899d19a20fbc28c825c882724bc20943d785460f5c47f4b138ab626fc3634b1182aa016c33a4b07924a0f62544c8170bf51f1e44887c691973374465444b924a112a451c77b0cc1171e6c785c68b5b03940aa426b8b5a09aa3e2cc9f19421f1458348278e5627fa2e1c0d305e511d60b886be8833057c0218420882311d4208425d84ce0abc64a899d0a4a10644138cc707fa097454485c2907b119c41e489f89f604744518ea08bef1d6c44f8238887324942ad85f6819b033421c83fa8cd72864335452b94ca038c29546dd8ab61afa335c66b14011006412840089a7093c36e40fd89a603f2587c33714010a7e18f829e961b) (ReplayFast.packedGroup 6 0x29a40b8816b14ca1ebc2f18ab30d2629341158227043e01dc0718a37112e000419b8039129e128427781f9040604244db824d034e0014027848909a100e644c8197025600e203bca69014601e403b807b097505c60b58a69044e033c1988897149a29941eb82a302e20cf214ac55110990a061408294899f22ac5268337161e088c2db8038899b169c40940c7818e230a25acc8d17e618ac53e44b391b229aa258cb1d109d127e5868a64822b07b44cd406d81c612241eb806d022a27ba242c93304410b0627082c088eb0a8c0b8445d80e214aa228ca69014b02640528684889b037c17b443d849214aa173c2e7026910e6219809914d110ce34287b70b4e2c0c21c43018ab60c020abc1551522055a216c7a914f21f12200c941080110ae34487db0e9d108621e80030399107602780d90349029e535865f13620f3412d80a6883322ac33544019436078a16dc2db05b210043364415938627243ad440181be1002201c2c716110e4e4df83928803060c2b78a8c87f722443ba43f7878618ba1e6ca6b0cbe26c40a443bd8f4a1e8c0f143bb893a2864362831914cd0ece56981f0872717dc5354391893221f21c7c3d107e6384a19dc0f50afd0cd64a084f685d728bc17042e5905e1922170c8ab12822b0a16fc0e501c614e2152c9250ab626fc3fb428d8d1a1af2145ca4d04461e3a13fc50704fd0a26244884a85072c8c42a427f876e097a13bc2a70c8909ae081880c84bb105c3c28a64849b175c2d189250c46156c3d7860283eb093464f809303ea31dc5608ca0828f299c4928146842f1cac4ef421583161ada109c07d165d083e13b825c840302142b441f3944a2ae2064c721019103be3d780ee809b020402640af815e299a0f4cb1514d506060c088a283cf125c58241e3940e2cb450041db927a29920ecc3cf14b9004e50b87b8801f003c00941cd839a38220eac575099d0746578836e837f005c00a87c48037006c00c87c48377040442d419f94ce0a2c1ba834c82e3126427682e082c313b4226415d85ba297a0adc9b70d120dfa0acc941093d04de2cc826a81fb08dc07e412f8c462522095c0750a55039e0de843c81af284c51e404f82aa2c6402740d18f761572012c62301a21872004c009004a29a44558a67064a048418681b91d5620942b883c301ae225a06dc9cd11b5002607388b1116600940f08a6b001226dc2ad86f314d22cb404e8121014a0c3432a820b05da076c09b87bb025e27945068a050d9e1b4c36885230256036a097c009136e22c4459802503c229ac32a820b0ab61bcc4a0814909161f6c2d88933077504ae53b80f1921224b40df40e7916222cc01281e114d600244db855b0de6250453489f313c2027409080a5061a1954502814904161b3c36880da81af3aac16c82870549032652687e480773a7c76b8840806310bc55d842a801300c40048825004a29a42b889330cc623bc04e832c801300c40048a6514d222c4459802503c222ac5338b2d064a048418682230372038c755849105a609240818a15030a225c11a8a4d066e27144af87a70c020324019801500860562018c02514d23aac081800914ca1f2c50a40258012299445988b11d5600c40788103004a088c7558761049200ea012c12f061a06e44588031066e04ac4db8eab004a002453280f10832040c526849114d222ac53388b3165a0c94124883901ae178c1138219112e1ebc2ad815b0ca6039a0adc6010066001413f848b03b104be3198030825726dc75580250012299407888b3116200c40f6849114d20b4c095882d0aa617840f4857302061084097816314d2092458485770f5e1b1c32d8a6b079a225a095c0f1116622c401881ed14d23aac012830d066e19343b480f700ce29ac3d78b12821326dc2ad83b281e305c44db88b3116200c4755802514d20b4c4558a67064a144441c87af0ab60ecc07882f31d560b4c0dc8655112e1f8c53540f182560ed452d40319d56002453288b3116200c40cb8a530b7a15cc4fb40ef8f7a24d2018c3251156299c53480250012299445988b10061039e026825b0ab61edc16f86c701ca058c0aa404d84b626dc078403183723aac08c851105a6285449a88970f7a096c4db855b0d7a19543f18a6a804b00245328a69116622c475580e3004a0464124803113ee15cc499809d142a3aac288882504b626dc2ad8935014a1ef43f786bf0e26013417540a991221622026c08b028100c6755811909120552012c171116222ac1928b2d1166002401280310f5626dc0f6855b0d7a194c0b0403b8ae60ba201bc7130d7d00c63908a4d14ca038c4128a691d56040c01b8489049200c45328eab02060ba42b98489149a038c533803b093a25042588a07096612d457c8b10807729ac4fc8761044500c60268941135e286c50388d10a160f543628537033e2c44018803b08f206ec1a5834912560a4405486e1103901365348a6702be3aac535846702b60f0c0268a6502ba13b41e1848914ce10b4018803b0706032c28384790722097a01dc035005607ca018c03b006207ca065c3a3073a10ca01bceab0206122442d4025916622c40f68a4d001229940b88a691156299c7558025006e040c065894111c6126442d88ab14ce2cb452688b114d200245328171116607b401280370196250449589af104a238c07383370c02))) (q (ReplayFast.packedGroup 6 0x14d41eb889680572994276847d005601d4195806c800b03e452680ad14ca00cc00c8a6b0456089c10f85e3126600bc3ce87a30e661cc414c847b000a201c02c8075008e00bc398873314d202b4532803d0456089c07080f4808f0ad4532820301c6043c0238391009d016619c810f065900be07c893314d200645358941149a02b453280e3007a08b41158227043e0314002814f018a001407c893314d20284051801914d6250452680ad14ca038c01e822b044e087c2f18219116622c459681ed00b201d419c81730f9a00bc58c849911c500be0938075000a24cc4a08a6501c605a424c89c3022a216c30e867501ae00bc45a81e282d325044714127936212ec29a89b5037219543368289112e082c0b4812682e722c445981ed149a252a0a7c14f00ea0ce40b98333005e013c244853482e727fc1dd8a0a80b322c445981ed1282293453280e3056a080c4a587cb00b1031653480f9003229ac4a08a4d015a29940718033007a08ac113821f15560a64245879f018a24cc4a08a4d01c601d430b811511c5031615a814f11560c945338203018a225c0ea895f00b3013c24c848900b1053e53280e315fa07c427789fe821f038c2b9811505d2266207cc09d14d1031645888b3037219e43d780c5061a034c0b940e19186038455080d305e503d644b800114a615ac0cb40c3829a0a0a056ca690bc60064535872b145e030c04e821f0456130c49980ad090a15cc3e485bb05be053c2448a4d108902b647580e50bc6126408a80ad0441030e534801914d608ac10f85e3013a130c242857301c60ba456a814e80f3034c06186bc806700cc53285bb0f9201e439580f880f300cc5178a64806700cc00c83cb14d500e62ad86ba806700f400c8a6b0456089c10f80331186043a019c01914d6250452680f50bc6089c116803d14d2027405181bd0456087c10c8897000200cc4a08a4d0f5a1c841d48a1b0802085c46888b503860afa019c03900f201f435187311232075407b80fb039e00cc5358941077615f44d8403383c6106424e8a670566257c019815f051214d201cc1bd007225045268485145e1cac2b682e109a60c3453384d712c6209a01cc039021d049e4a082e109a6299c4af86010065043e4a08a4d0a6a0a243858127039d03d62f18227007a29a405181bd003229ac115821f0432034c32e80f50ca2043c4618897007228bc39587c90fb900e60008a4d03ae1e8c35281ed00720c3429b8a6709ae29420ebca69149a07540eb848915a9075e4618941149a038c58c81d714ce22ac50c84f304d207c40fc8297005e013a134ca4d0a36177c4bf41d78566257c53041d590520b644a341cf93621a4c3d789d481bb166c52940c581ba1ab201ec03d013a29a201ec1d512a2293401e849d03c61ccc39883bd14d2006453589af14a627144cd403d94d2075452680c512a20064535822b044e087c2f18219104a00f40e7806303ae1e7c3d186a30d4a14dc1868197110a27fc34b89c514ca23d447c848d01c6045430a41d7803229ac4d7882514d229344a889c51335075653480a3014219da095c5a30255074e0e981d7093a2bda02cc79f0f42158a01eca690146028433b8a69013a00f444b800112a200642f189c514d6293449989af104a211436d84d113921e7c1de81ed01ae01620b9c9b10a9e0a32047c8d5011e29d40b9820a82c303940ab40c58e42031208ac57309321b8c0a741098cbe1b1a062c01914d2293405080a314d619dc20040598b6e186a00cc019078e0f2444b8a68803f016400f818281772494177407b8b42084203bc9bf0cbe218202bc703034d00ae2b9857100ad00665268a69003200ac35285d4805700ac06980cf05e500ae0ea8a67014201dc414822b044e178c10c802b00ee0284414822b044e0ea4299866d051500ae27b816100c6225c3368001136e0cdc2a98523022900663d78a69013200645338925044e028403b88290456178c05d810914d202642f182270032299c01580cf018a249410c89b70ab628cc4ed844b05e2018c45d8223066e01ea084c109136e156c0a2894483ab02642f18685013209a43d7822b044e178c10c8161112e000406281d5039e018c519426981a6033c17941d5893a131c267416191ae161406384a081770b24063816b14c901ee54a81ce805700645338a690149006653480990032089c2f182190f5e029427b806314650066113822d14d2027404c8077072a0e5c1cc80a11c3e08ac10f85e3003204843d7843513e21d0a00cc0191bc2157476b83f31bea2fcc13382af0126002c3158c0703be075466a85eb096a33440b3816b14ca33740fd852b09da15e40b080e3017601b46d1804f04d23aac29e8ad504f239c430483df0c1a148429f890f1342385c70088771b8a36bc45f8d8f059217cc03d4019802a00641bc88950056140a2aec4c50581031635285d480ef29a403b8a670456089c1888897018a01ea2a9c3a90a6e018c27b453791661baa299c0c500f5148e4a78223061a1baa283c49d098a078a27bc4d50c82170c0e7407b85e605ac069807a89a70c9c4fd40c5818a0cc2250c0e514ca1cac47543c1851e14ca19ec3b50be90936533830f0db105c62ad86bc8257188c4828aa280ef01dc34d8a6880f719e4532407794d205ac53280770456089c0638897000204841e04077950a) (q (ReplayFast.packedGroup 6 0x24ac1d08823138d01ce12a8072808b0abc64a85750a52133c2624011802229942bc8249033a0f6c022849f030515ae3d486e90ad511c66fa858883cf11c40f3451d980e14722c4c647053e3802253cdf50c26183470083f31bbe152a14fc4a1053e129a2c3c95d094a29da035ce991d3625743cd81a310be25d44b9881706f2159c3fa806b0a050fe66d1853d07f10efe6d188dd077d0c6628783188b0b1acc3c5444d879211322c1c419003229aa2c0cd991b56234a2bfc53d07f110de14e8437084d0f1e1e384748afb33cc1038cf088af020c0428456877f14f41df457798ee0cda2bacaff017915ae50e87c488b7363c42e8527094d0f4622d83d08ad329b42e345639d323a6c4ae885f12e618b22a9c9b10aa51576439887b134515662678ce48aa71eac3498108895b20dc35443c58b3612b218cc3c50631153e2b980e50dbe054a29ac92b069d07562b980e50dbe0752023c04714d114ce66e853514c9133e1cc876f15a1106e60380ab0c56296420d81510a661e6463b8399099d132e39f84ca8a672b4426744c599ca14ca132c2d304c90c6618c84c512c50ce60d3890b0671132e26581a68a9b248c446884e83931c240e4454b9b2e14fa2a0c62b073114d65688534877713b41dd42f38cbe0bca29fc49307c114ee32f817083ef197c589404989de07dc02444cd9046133229bca6519ba105c5724421884239e229acce50a67105c5234525998e134a134c0eb198e1e4202bc26900ad0e0e1c1892b130d148e33684788a37046440644cd8fe6192a258c9250e35129674c89731d35116e6fa85c488ab2a5c14f84a487c30efc258829f8bfa36aa13bc551099903ce53388af08a900c616984911611009e1538487078600c45348277004e0f8414f8896804f146c15384870786009c534851108b61b5c13b80f28a37299c24383c314d209dc44b8285053e0a444db89da804f0b4c5344021804e008228cc11910b6008c4fb4171937e05c21b6c9a5114d099e30f86ff06d901ce53280730a9a2b1443840bd84ce26743bf89f5030100de2ac803680f301e405e450d94da1f14553402f852200ba269caeb148e121420b84d288430f442108e1289ef301c315852889cb20a452743a5874a24ac40244d7954e1dbc216430182022852018c4870061048e32d81230d81054623e88a081b31edc180404182aa054406c804105b9134e66d8aa6899f299466e841719ca2bd2266c8a514cd02ae055899d0efe27d450444b5896a299a261c39915a21e6463b44b58ffa289452a8690842f17a410b4423801611f42f588a10845077e20d81de8963371c43b44a79b8e226a252cdc70c1512866e2889a837b24c40de4493926236c2246c8bf0379121667e8abe83eb07d466a40938126334a23ec09319a9002e049800a889717342a0442d8b9a16fa1ccc5cd19a1099e133853a855f099c15740ab815614ea16dc0890859074e2a581d280db01c4036410382060b6a0cdc10b03350e4e44b8a688673248c19c43138626299a145c68305150c2e0c8830a818f061c0634213872629aa040c081042508561e282148403020c10040ff81fe0e62170c8af05c102c612780750162187a026c07d009910b63ed86590d8d109628a8a68842f17ac10b442395ba08f210bc2170479107e4e684ae877b20c41de441b81560aba20cca4d128214d21dec56d0b790eee07181ea81d7299466d854701d50e6606f847e835329a40d4869b05f10e461488b00835322bc4568899035212ea19bc3fd066d0ce644686350b0d0cde54188ca86671ea437487648657299c187819e8627289425242c186420b02015ce991d3625d4221802a8617064c0c2881b14c9097e249825e85df29b40df86e915910736148828703990b863978aac85bf26fc3a9405d94ce017421142d99272293a15ac3d50a1a0ad215fc2d90621066e0cd85f303050ad60c88032853328bc19189fe852f189c3d984cc851b09b42898262851719a417142078f02081c5324033862600ca105c9b1041509a649280f4845b0e84534422b929a088c4a78aae844328bc54c421f82062a2c233894114d508665148ab4842f1e4456e41f99472129a0f6c9af0fe6106a0ebca65030a081c0fc41d5820624320e7ca6b124a1ff43558a9b0e0e069a0e6ca7f14d5039e07381cc832b0f740ca41bd8c0a181c2fe8dae8303099c2924173911e22340c0841f0cc105a62728785029d05764128754829f0b5c54387de824f1f1c44885570961045664a899c821f2c64028815481f30f144b140f58ab626f2008c497002103ae6748cfe81c325ac4b88a76818b26dc36e40ad9b4614f4571405992a200645358a69138a293429a402f805e29aa015c6e9085900a6187815c803b087c115802b00b205ac53282270a5600a400e854d00ea038c00c8a6b0bc6209452680d5128e04543cf861480bf0a9c24b881f084e017c027401d935600741744059805601641ee83db112e29a202cc059013a29a202cc059149a1a740158951003229ac113821f0bc61f2c07585710672134441788310dca186403a89ad134e0cdc31480ad065214aa056c5ab01ae281a02cc02b138a29a2023c2d3067900f65358a190a3100ce2708424805f034c1858b310afd00ae00c8a6b044e087c53480a1013a29344a0853502d600ac00c8a6b14d205ac5328941149a) (ReplayFast.packedGroup 6 0x29a421a842514ce135400685231d56363c6838799198e134c6cb8e1f1bc20d6c7388e850d9e187c6f486cd01590c666f08bf3055e331c33c8d8f1a0e0d04049862b0d82301c055879115ba12341ef8a6b14ce1094534835b1ce231dc2258d970a96387c3638eab06321b1c1e98c8d1d561b046f08bf3055e331c33c8d8f1a0e0d04049862b180e02ac3c88add091a0f7c225854b1c3e365c63b8a67084a29a4535835b1ce23a14367861f1bd202b442e84fd037e1ba45648a6d085a0eec66d431994ca337420b8319085a29b42dc8de91d0a187a2b9ce710ae629aa367c69b14d51b3627888968d8f29a4362ca6714d610d415f88968d83027453446bd8c56112a2c8c59114d91ade26285ce8d5b219c42746ab904a1ef411a80570fe218a2274c4e9136d1a9631280a88d47189454f44818902225a054c56701510e7604a839d06991a5e27e85c68d2b3a141b346938ab61cd21b3c42506cd080e27681850492038c1018ada8d1b0e84567444b998e31dc05e8ccf089609bc25cca471112331c2698a4704ba15aa126c4b9146e0c9c44b40af94ce0c3c26a80af049a06920ecc1d9112d02ee41580ba80af24942ad83030b3a168c12d80568d0b0a1c44b46839566069a030ca670d0601841bc830f07070a441c14057936e015a341ca6709aa01841bc830f0691015e08280568cfb027453446798126150202ec3a100b919ae1488063119e0d22062c6890f6a1bd4062427197e6301c13844f797e613da28ec62b14961472297ca6b09aa14ba334c3f30cc2299a286ccc7070e0e04330850c8ccb0b8455b46618afa25b422746538942192a328c2d7054919366fa8de91bfa232444e8387070217943e285128c9737d423885630b7d19262ec8140863726846fa8a630635191e06987e6863739ec2c184a7055a0c6a2f6ce85077e368c46e8e1f14d239c46c7849f0bda37a42a2860f0fda14844d0864394d61a6c2de42bb8576051a320ce790b060d4c294826d10ca061a31ec323103518e65548a688bdb387c5348a6b06b639c434d85ec8c6b3a142df4633813a29a2317c825101504765358e7106b60472316c7fd137e276a314c9b713b50076534830f003913d63ac89a1055a179414d8dfd119213d2138c62b04e1189e742863b1d1a3a9427582630c37227c0c344f59cf6160c742835309e916ae51685aa8b8739bc2df45b1998e00ac42f8aa704ba29b22ccce7b0b060c6a2bfc8c90afe2ba4737835b0b6d15fe73c858306a610842d845759bd2187a1c5c9a1055a186c1c582b484fb09f42e145139b4615fa1a9ce850c750ad673c85831d0a0ad431d8e8d0a523a942cc431b9d0a0d4a097c62304210096012812e80bb299c18d805c86cf387c2df42ab9b2e11c46fa8dfd07e60aac73884a704e629ac1ad8575056a144c7428a711d4613ac70f836704d915ce30788c90a4215ca01dcd971bea129c23883f3056a37f429089a10075187e1f985d08c372684156827d15d214a475185998b320a3230cca2f143d00ee53888c9007507d60fa88a080773a8c73c8e8d007516162c281828c2f3a341318ea50b3100ee2ba803a8c2b185413145f7936e266c51f868f0bed11e628884788b9f37d41f985ce8b7b3a142de4615830e39e428f8e8d1d4916f65358e7106b616f2201c9330805177646e85dc8c27368c6c78a57093e17b2305c25b09a1181e12d88da86cf0d9c0c3460583261c74295411d9cf23a8c08e84eb09f6061c14646038f6e0312300c30d11e22a222fec54f0eed17ee7518e7909d63a341368e9f09f6061a2fbc8b31162294c3a845ed9b2e129c23885be88a70a441478a6b0cbe286c22945cf8c1a173a1c4c7951d4905b664f8ca112a61f140b683888bd70ea411543538c760d4a003c7c3000d045608a80bc88eb11d41bf45e99d56147a2f3c7c30fa229da2f1ca6b1286179a2c8c62b09ad039e4ec80e70b2116b64f485ac8bc3209439c45df81f6169207bc0f70b49128629e84a08bbb14f454b438b86b639ba1c4c389071629d2210ce851d463a9474c8e9b0f363a3422284208b9f14842e740378f2e00da2e2c3f30c1e1fb413985c48b8714a42e145d18c1e1fb42df41158ede0452055c0ab0ede077a2dbc63b0b6d15ce73c827d0ae61f642d8c5290b61173e3ac85c48b9b368c29e8608806f00dc0d342f39b1e0bca2e2c637134214a453885c384c63a8c2cc45bf8a4226842dec63714e216de2948ea30b6309b42ccc51f030d16263218ea084fb09f431c458384fa3a4a2bac90f0c7115ce4878e928ac7380430945539c023862005c00b0bd9150600585ea8a533b5c31e44eb9dae17420c3ced70b9d01e60c38078895b12b453542db89de2a02046c08d05b501b654e806c84af13ac12b43c18782299a267c09d14d112c6055854083ef1edc0fb40db8d12036a233c4b114cd0ece1d98a6488970e6422540c78792031a1ccc0bd073109fe1e1848904fd09ae233866d04d5077e0ef899c893f363c24f446590ba37a2201c3fb0ea90bce6cb80ad1bd106660cc83c914f5007653482c7003906ee20182f30ab6160c2f1848908061c8452685530d2a058c36a81bb02d6299200ec3a105b200721f6c44d07da0cc2201c01914d509fe232840284af095c13f424192ba12941208562898b363c6d1853d139d127e6cb80ac85d315cc2b882e884ab))))) (q (q (q (ReplayFast.packedGroup 6 0x5244b4896f0cae0f145764591936e1edc38180f48b1715c40908825135e1f3c361886d0fe61c6414188590faa0b5a2b9c1e1083d0cfe53287710b7616944db833e81d329ac2ca89bf070902d607480b5034d104653582130fe607b2097c5a1025d030e53586a9034e1fe40614303935e053a07ac55b0f6e03d418143a3931619ac402423b874608ec20841a9835229a22a2ca6d0b8e0e3a2a1c3a9104a048433188090c9d14ee6f48de10c59022e041808a809724cc2b8804b0e4e022e045864880f7222c16b848b00f5053e49982d7029e0a0c57987f90ea6122c2b385d90c3914b623c80a102050b060268ab0801f034c00741a98d3629ac16081a90a1e00cc1ee83db112d06a653385a70351134e269807683db096c03b40818ab61edc29d81ed04b5018e031808089d31dcc58d4303834e168418144df89e203fc44b44d38ab620140f6859b04b5131e1ad8e6e894733c4679854302d21e1c310438f8c7e0e3a24dc3f30fd9123e1f9860e88cf24943fe89af0dfa137c14141a994ce06a4233429594a60a520afca6f1021054e0af804302a511be16983b104cb1164132439d88de0fc41ce8a7488eb18ac6038bf3199e02aa1c1c435112d0b06160850f14d10b0616082ff0706299c17c833288e70c8c186813687cf3a6474d84a512ba1e6c4ba85e7081d0e0e534803307b60f7444b437f9b1e112c6cb885d07a63234177434992c20be41708a5285df331c63b8cdb085a299417784fc858329a42878a69098e0b02199ca6712c21ff44928a1901e6294a18ccbf3180e13dc26b424d94ca105c66e8cc717e6301c216896511a503e6263850f049a03e217fca6b086a00345348285112d0bd621a889685e729ac1428435112d095e247825685e329c42fd42ab94ca09240c286ca84431d44459829880bb299c147805c840f36642c0865283d70d6c2b9414784ea144a068ca6707820d6434640ad998e299466e84170b2100665f986bc801b29ac00c800c80af0884532400d94d2015c1808a6b015a2994170800d03a62094314822b0fe21d4202bc63917e60abc66386791b1e341c1a0809318ee02f43c88add091a29ac00680ad199e03446ef83df14d21a6c41286ab0c521a4c1de87f100ae1eec3da811114ca337420b80e3126a13b46728a471d5607ac2f6411186460f9c33240d1924a29a434d8111104a1aac3148693077a26dc3f888bd119a015c24d80d10f6a051c5328305049206144e482f5114d02b653480ad14d6299c6f0800d17e60abc66386791b1e341c1a084350c5639c4049809d03a6301c055879115ba12341ef82ab1bc22fcc1578cc70cf2363c6838341012618ac53480ad013a301c055879115ba12341ef8ccf14d6074c1808a650f3200344708c8d09ee134c6f08d07198e1e4456e8d8f0a963aac5338a6b086a29a47428e1f14d60d6c738869b0d8e081a155c69b1d5629a41ad8e1f0d8e3a1435b420785e61712056c00d17e629ac534862b1ce202b47558e851c3e37841578cc70cf2363c6838341012631dc05e879115ba12341ef8a67086a0d6c34d86c7098a17146f4849f0896027460340ad8d8a29a2040c383069100365f982af198e19e46c78d07068229a43158a6b0126109400680ad060202745328cdb149229145998c070156333c3c88ce515ba12340e98219148e365c249845505c2209449280f50c520ef44db86930fe20c8c0cb8173040e02046ef8a31091623144678856843315f412e84e8840f3aac41289b70d26096c1bf88670bd9074e21a891b08f102b6006892517e60abc66386791b1e341c1a08a6914d60d6c738809318ee156c05e879115ba12340568df50d36074c5358a690d36156c0068925084a26dc41289db0e520bc442986ab1492291459983bd00ae24d43da8a65060a0b840b98323032e086404088b7117628c4245885683a73aac41286ab1492291431483bd136e02ec02b8693065e1ed42518305028e22bc45e825b1bbe0dfc1ef88671d0a1834262875906cd051e507869b086a1e4c0a38a6501c609240c281f1114e01c4051889702361acc23a414786460862088ca69086a0afc44b40ad8ab6003449288ab022200342a28bf3055e331c33c8d8f1a0e0d040498c77017a1e4456e848d124a1094535843514d218ac73880ad1d560f4c4128c8d1c3e176404e88970bfe301c27883330896368c24f84fd1b2e295c25085c708aa183c6f585210fda26843214111904a1aac5248a45166617844db858b00ae1a4c197854d0f6a14b417f8305141e051c239830b00c616740e9825b040e04442c940ad886a29a415f8896801b10945f982af198e19e46c78d07068229ac21a8a690c5639c40498a671bc213543608c0701561e4456e848d07be0c646fa869b07e61834056800d0a46387c75585210d8e13143ac89a10b7902b618c8df51bc22fcc1578cc70cf2363c6838341012618ac3608c0701561e4456e848d07be29ac21a8a690896365c2a580ad1bc20abc66386791b1e341c1a0809301561e4456e848d07be299c6cb849314d610d4240849f1bd20aaa056ca6707e61d64535869b1bc210941ad8eab1c3e26842b98dfd1bd202b427888968d8f13c444b43199bc22fcc1578cc70cf2363c6838341012618ac3608c0701561e4456e848d07be333c53483190f320c0453288e1191a13dc269854b14d6) (q (ReplayFast.packedGroup 6 0x209453589af00261c7450d8a7106a63a3475284eb04da061c27d8e9f1d323a6c25289750f6e156c32f81f70a9a112426541299bea290c228406b94de01aa04dca6b14362af432b82948113022470f8d8f1a0e2fcc1578c8d022a29a404e862b180e13dc26189291b2e11f40758add0082368c52b849f08e226847378df50a7a29942a38cdb00160d042468a970b8a0fcc306852108a2290c15a40899c3e363c6838bf3055e323408a8a6914d602743158c0709ee130c4948d9708fa03ac56e80411b46295c24f8471134239bc6fa853d14ca151c66d800b0682123454b81a90b8a0fcc3068521104a26bc009871d143616cc0448a4908a21782044ca6b0b6602cc4d78a650e3a286c26887b70ab6197c1e686a70d4a132a020ca6b14ca1c7450d89af1282010451785bb010a06a45358a691282299438e80411436078c28a809a810b299404280890ee2177c354404194d629a400f89410b8a26bc0b28a6514360c3c1da80410a220b4c2488031008e0ec42ec86fb09a608cc15383ef095a10bc26d84e708b1010653581a914d2250409485150a0a14240204129835229ac534801f128217141f98df517e6341c2d9809d0166301c31582af191a045427b84c3125203ec3ac8d8f14ca151c66d800b068211f40758add091a365c2498455091e3aac0948409067a0b3c340889682530a9c7558a69076a29ac4a085c5061e299438e8e1f1436341c19a8a35103215ec423837506f61f1403a89bb0251059608d810100ed04ce74c8501080e2be200fca691552007a020ca6514d60cd450d871d03c613bc31883250b8a26bc7558e1f14d2341c4e0857b076a0a9c24b816d06f605941b2807502520944268811b008104a66c78a650a8e2fcc1578cdb00160d04646811508fa03ac56e848d14d60cd47428a2d002639bc27b8ad11252365c249845501f6173c0d1824109d103ee1578c8d022a11f40758add1b1e152c6f08450803f03ec00f83a912a229a41808410803f007c4a88a6b143619742ca8129194229a407d809d12ee1e6c737817909da341c6c78bf3055e18ac60381df08fa15041a08e851c3e29a40d48c8d01c613dc568816715ba12340998da30a7a295c54b82090c262714755417994d603640bc42099a0e083c1808c7682670a9c24b842681f7007c4a881a914d6286c32e8595026603ec5348a650e3a08242f68a2f140623cc2d245ed803e254453489c50b6508265358a1b14ca254432e859501f61f3c10489c514d6286c20f89af0d3e20842da864e8b6737d46838d8f0afa2fcc1578cdb00160d040d48a6b143619742ca812919423a143cd8e6f1d561dac2e28de107e6387c5348d0717e60abc646811508fa03ac56e848d07be18342df87590a9624a4568809d09ed007e53489c5003d162e090886c816729ac50d84110f6e0f342cd85d31445012e412804a803f254400f8a6901660ea42088300878b29ac4d786e7153612cc0d38a530cae0522100c3c51536264425940b38352254400f8a6b143629944bc88b3082228bc38e89af14d2040404e85bb104a24cc0a7808b811616cc30885a10c4616cc4e98210813706a45328a6b143625e4459841114d2040404e85bb11621c744768a6b0f6e197c1e6825b03ee132c04d8235120d007e75580b3003e0f4a0bfc57114d6171450d87cf0b1605fc2ec881482ff15c441289cd14d626bc06182d7040218943b182a902760d9425b8acc82f329a41804153849207ea05bc5d90df502d62d086230e7500fe532871d0b42188c2d787730e3e163c1bd8818803f292453589af12a229a450d801f0602104403b87b70ab6197c1e681e90e4a166c4c886bb02f21d242ec817f0272188405a401f949229ac4d789511436299438e80b71a0e363c5f982af191a045423e8541068203ac56e848d0352299438e8a4912a217141f98df514d626bc0098e1f14d2286c737809d180e13dc31584c31252365c24984550c1a14842288de10a961d644d085ed14d20ed40d489510b8a0fcc6fa8d0717e60abc646811508fa03ac56e8d8f020202743158c0709ee130c49484511bc2152c3ac8541068212346cb849308aa1834532830f1cde0a9c24b840914b6028400f803f02a6102c74283668bdb127c41285e0816f104403b87b70ab6197c1e681e90b36264435d84cb0e9205e409c80b702fe2c7a2f0ca431cf2160c1a9852904da061c28f87b70ab6197c1e68ea30a9a132c25284490d49102e74c8e9b080e11144214409854e29a41da8e6f020206a42e2830f14d6176437d83ef10be1a521f7c71d0b42188c2d787730dce163c3de837b045e20644f440b39d5629ac059882502b102ce4a88a6b143602cc1f7830114d10fbe20887b7079a166c2ec8a22816729ac4d789510352286c53286310e3a02cc70f8e6f1bea06a44a885c507e611446f08d071b1e2fcc1578c8d022a11f42a0834101d62b7424683df0c1a14845328a6b066a3a14277871d14d20c3c50d87990202027427b8ad11252152c3ac85cf13423a6474d8a7108161114204840506a614a413181870a3e3a947468e791486127c1da857b02a60fba059c4110f6e156c32f83cd0b36030435d84cb0166084214ac9250c620b8414a88988b8b29ac50d8a670d22169c4928abd115e195c529827784ee21322c9c76314b50f1653589af153620740d386a91306) (ReplayFast.packedGroup 6 0x301a01ace710866299c1f98df51b1e2fcc1578c8d022a11f42a083410a7a368c3048de107be1834290862b1d5606040d484c302ce2b742628759134216f2011ca6704ae0464124806d13ee122407184ed0512008c3df83f7123a07f402980cb006a2252081c0c70776007a045c24914d2038c24b808b06e20f240898b1903cd03ee1808a68818f37d46838d8f17e60abc646811508fa15041a080391ce2387c534801f035203ac56e848d0062368c29e8a57152e031c63b818101f60274603862b0866130c5338de112520fcc2a5849f094e1d645218521134239e42c1808081f732345f980c718ee060401c80311a0e0abc08a8e1f14d2007c0d48eab013a036629e8d8f17e60abc23e8541068203ac56e848d1b46295c54b8df5180e18ac21984c314ce378449483f30a96127c3ac8de9134237f40f540c7807200c470f8a69003e02740258eab0142040a040ce8506b618dc08e404b9b1e341c5f982af191a045431584f7180e130c4948d9708fa03ac56e8da314ae127c23889a11ce214f42a08341091a2a5c2538521035216f2018ca69003e06a40188a69003e137c5338432806301dc02584331d56299c2488481079e00c422683e3066101de04e8a68809731dc6838d8f17e60abc646811508fa15041a080eb15ba12346fa8e711c3e301c31584330732299c6f0892907e60f7c2a5860d0eb214844d085bc807300e403b8a69013a012c03b801f0072036425a8081020e022a040c1a900ee00e400f808101b212d42f9808a8097150c025408b94d213c444b40819436299434c897902420c3201cca6902ca022c12488a70f7a01dc0d480c7060210942888a1b03c61c943918a5301aa12644d7801302ca020432f85f7124600e45158a27088e216a063ca6902ca022c12488a70f7a01dc25a801f0bb20ea409780c701160eec00f40c7899a0b0411d8233061e209405080a309da038c2f9819b0d66120c2c2828706220f1c3af8495072a100c1f4843b012a07cc1a7408b80ee06a4532871d143628bc5018a6903c610942dd88b31162007c0f681d3104a07b44d780130e3a05942ad825b0a9a12bc11a841515dd01de5348aa900ee0364534801f03a60f4a03bc08b1256249400f8a6902ca01dc12480c7114d01de6fa808b124a299c1f98de11a0e363c5f982af1256133c3158c07015611f42a08341191a13dc261816715ba12341ef860d0352387c534801f14ca336c4948d970a961d644d082ad00ee0594119808b124a299c534801f047624ac11a822f04a602fa03bcc7700ee02bc2dc8a4302523aac023899501f504a6534892514ce0fcc6f08df51c3e166414d85e50b8e0cf41678435112d031e5338a69038a071c1a280c70d09044641289af0f521ba43a940fb8b8e179414d8e851cf62ba431340af94e606fc00d80ae817f299c26a80cf0142028c18780ff0d66225c143834d06ee0dcc1ce8292811729a404580bf0602036205fc08b14d205b420f80d914ca1f3c4d7801f0ae2176404e88150d5e1e242da81e100020e4c07f408b811629a418084d2811729a40b68d0717e60abc646811508fa29a404e862b180e13dc261816715ba24a46c78541068212346cb849308aa129c0d48a651bea007c1ad8e1f1d56134c07d808b07e61d644d082ad1d0a137c2db849f02522ba2045c825135e004c38e8a1b14ce1a442d387fd03ba0a5c17088ad017e163408886571492022a0b6c01f0a5a134a081c10308f102fe13b8a668117299c2d387fd06260a0c4b3817502fa08e40bb8a770f661d22043c0a30566225c00082d1039a065a020c941099a15ca00fca6b128229a400f8a1b0492059445387bd060202cc2ad865901d1007e53589410352007c532871d145e29ac50d8a03116622c4020858b14c9007e5348aa9008229a400f809d104a29ac53287cf12821a644d7871d1436048404d817f09de1c7c0f280c30506021c3f985d90b1616d4207401f94d202740208a6b14ca29a43e781210136250415383b50b8a0c3c50d801f008e176437d8825007e12ca00fca6b0082250400f86a1083d007e535804101b2299453487cf076a25042e282a7061e048404d803f135e007c50d808b14d626bc357409b94d625044d78a651436208432785b50f11022e412833d0bb20284061877d000618942b280bf05ba099a044ca6b104a0562020ca6b128206a4532804114d6059438e8a691436078c28a809d126629942dd871d145e29ac50d89af104a02140458302808329ac4a08a691552387c7378df5008214f46838d8f14ca151c5f982af19b6002c1a08c8d022a11f40758add091a368c52b8a97035217141f9860d0a4229a404e8c0709ee18ac26189291b2e127c23889a102f202247558e1f1b1e341c5f982af191a0454534809d0c56301c27b84c31252365c23e80eb15ba01046d18a57093e11c44d085c507e637d4737809b149226540948e791d0a05b204dc1a914d229ac04e80b301123aac0208d0717e60abc64681150c56301c27b84c31252127c2e2830f002614f46c78a650a8e336c005834108fa03ac56e848d1b46295c54b8e1f1cde0cd45168e85013637846f4838d0076093c2ec806a82f337d47378a6b0f361dac742863714860bc20b6c1a91cde14f46838d8f14ca151c5f982af19b6002c1a0811508fa03ac56e848d1b46295c54b860d0a42))) (q (ReplayFast.packedGroup 6 0x29a408088a7049e00845328e6f0cf20d0424683df1d561764742801f05fe26bc4128a670352341c00f82ff1c3e37846c784851b2e01ec2dd807680f715f43cd8a6d08ca187a03bca6f029d018600f82ff035200845348061003e0bfc50c87fd004222ac58389250c5d018650c88ab124a0c0407f8a6505c2206c396889714a600044268551064500862ec8a69003e0bfc01082d30a22019c0308a190f1a08d4534810d114e093c288893f0602057c532406194ce0c3c1d88060804329a404e802080c31444169810d138a20ec230846b046a229c15383b50462094c13284db06dd014e4d082ad009b2ba42db842504f9008600f804d019e0a9c53483b5046a0bfc080849701fe028c050889704961acc3be87bf050209ec1fa83f1126e069433a8021027d0136534830107a6007c663847519b63394532805314d22aa47378d071b1e2fcc15786790682024c0b38add091a18ac7558df50bb23a1470f823505fe06a46468101063208bc242824f1b2e124c22a84a70a4201845338de107e6152c3ac89a106ce29c474c8e9b0c7625d4221852904ea09b4536804c80c30bfc50c878d02bd014e5348301003e0bfc029882502b1014e00f8cc708ea336c6728a6514d22aa47378d071b1e2fcc15786790682024c0b38add091a18ac7558df50bb23a1470f823505fe06a46468101063208bc2428d9709261154253852100a6093c50c878d02bd014e5338de107e6152c3ac85cf13423a6474d8a7112ea110c31d82750a5229b4131804d90ba012e0c3851f14860e2201ec8ab14321ff431e882b006b250450c8b07007a1e342334031943222ac474840c804f15744c6402397e6296406c401f804600d44a7894d003e009c3db8243136e156c41289cd096e04bc03d804d0855009e013830114d1009e00f8023006a299438e8825139a2ccc00981210b561f3c111804b0d8616d433389eb0b3e079443f8881125e1d6c4d48283027a1cfc2ab87050d49007e011801f0062009c1e94031806a008c01887b70ab61a244db86bf14ca29a41da81210f9e10cc025822314ce1b4c2cd830f074a139452782d302b5012e532871d0242088c36185b513d614e2018ca69006a007c532871d004604843e7822303560b8436185b514ce27ac29c84f101ca042c23f8896804700d42f58035035225047388031104a25344a78b331a0e363c5f982af191a045423e85410682368c29e860912a2387c534801f0c5612dc025802301f6012a011cc770f6e26dc2198181025e299c6f083df004614447558053098a2b740b38ad100c215aa011cd071b1e2fcc1578c8d022a11f42a083411b4614f43048de107be299c0d484cf180e0e640b38add098a014c755802310d5012e0d48035129e253425b89411ce200c44128b331a0e363c5f982af191a045423e85410682368c29e86091c3e007c0758add14ae2a5c03b8a69155200d400f80ff128200c44a88e1f14d202740258eab04d6263c0d585d5044501de16087b70ab626dc219859b025e08445338de10c4a13140298eab131e260408281a700f60136092887e806302bc0d4801f14d200d401883a9129a2544532897b14ce13c402681a9003e29a40188a6512f6137c533404d936e096c43080d30662225a018c03514d225044a88579155200c201aca69155200d201bc8250752198c40482c0806b00d403b81a9006e027c026801f0866299c53482bf03b1027e06d8a490ab620944db854d018a1a2430186f90a62004c532871d06521d6c50181db017229943db8243139a20942b882c10f9e079409d888280ef007c534852d009b00d41e94029837e006c014403986b615d201bc035003e00dc01389cd104a056a01bc035006e00e4534830f14ca0a2c3db83b50d12090c1e982d3008e0e6c1d280dd0b2100e62198a66806f007c01a8a6900ce0f4a01aca69155232345f980cb18ee06044db87b7009a341c6c782af022a11f42a08341014a14f46d18609104a01dc1248035007239c470f8a6903520ea449983bd08660b041868a671bc2031c404859707be07d43f58add098a123c290803719ba18ac3db8bf3055e323408a8d070a6601145858c07013e04ba01bc49f1bd2126c4d085bd1d56046414485d905d204bc17e8989006d032e03b830114d102be00f84330116299a052c077003e0eea03bc035191a00e453481a914ca1c7430c8a671bc202bc0d4803514ca28bc38e8013014a01343db855b136e0ea42dd8a5300ee3aac0048119067e25e44018a3f14222184301859114921d0449189e90b4a111c0b040af815e031e026882514ce28bc1d485bb12660ef4160830d101225e418788fd0bb612741bd8535074502be70f8e711a0e363c5f982af022a11f42a0834101d62b7424683df098a123c2908a69003e06a404e8c0709ee18ac2618929093e37a424d89a10b7a074c75540778352299438e80350c32029464680391ce2007c1ad8e8517e631dc0c0804d1a0e363c157811508fa15041a080eb15ba12346f083df14ce299466d8e1f14d2007c0d48077180e18ac1d484c314a624a46cb854b0c3e37a442e8307015e1ea4374892b01e902960d48a650e3a00d430c8a6914ce137c00f403594d22aa401a40539d0a0d6c2e7403594d2007c063803510d6028c05080a50ade008a01ac1030072031c07d8c771c3e29a46838035013a) (q (ReplayFast.packedGroup 6 0x291c15780930f222b746c78d97092619e41a0848d08aa152c2478c8d1c3e0bfc1f98073180e18ac216824d14da37a424d89a1055a15fc31f85c704e2022c01585c2804b007c00c8a65082e341c6638bf3004231dc05e8ccf19ba339452382af01261e4456e8d8f1b2e124c33c8341091a115417f862d14ce37842a5848f03520f4c1248c8d104a25047558e1f14d226fc6fa830f07e61d640128425106a18ac07184ed00e607ec1268c07004e0da402f40279bd2290c01d40259a0e0bfc3168df514ca105c6638bf3017a333c66e8ce5148e363c15780930f222b746f0854b14ce0fcc3ac8d97092619e41a0848d08aa123c17f8e8500e6301c3158035049a39bc6f48a43077600ea00cca69013a007c17f804d003200f47374019803e00846838c7717e6301c00c8d8f055e331c04980bd0f222b7417f862d1bc2152c5338025093e37a424d8d97092619e41a0848d08aa123c70f89a1055a3a141f981a9004e13341de83230ab626fc412854d12822384646853d14d20134288862b145e29c431d8069001218f414c880314262834524895b00de0f5c030406f9b4631dc6638d8f19b60bbc2e3863f071e108473c84eb1d1a0a340c384fb1d3e16244ae829b08c6145a034c49b07e6123c2e8838b00561a5c1c7402594d2007c17f8027099a01342ec802480c7299c50c854880c3144407789c500f2225a026c01f0042341c63b8bf3180e00641578cc7012602f43c88add1b1e365c24986790682123422a802705fe06a4755894100d637842a5804d003e00846838c7717e6301c00c8d8f055e331c04980bd0f222b740d482ff004e01ac6f0854b1b2e124c33c8341091a1154030404d893e0f4c41284cd077a37a46468221084a29245228e8500370bfc026849b091e387c4d082ad0ab626fc412854d00d637842dd862b14d22fcc18783f30afe18fc2e384fd193e32840df801b0e1e00ac088895b0e2a0b7430f862306861e0c737858f09aa018a030ce85099a25041de8825044210941e98c8d126601347558e1f18ee01bc0348e6f077a1334499882500d63784026862b180e156c5f984b700c21a8c08882df07fa01ea037c3bd104a26fc2ad807d0caa1a3c3ae817110ce21ec42785d90be22122035c9bf0ab624944558a190ffa02ec130863c80d329a421a86c680c311cc0cb404d94ce0ccc455804b94321cb440d402794d20274013403d94d218b45338435057e225a013ca69007a007c17f862d14ce009c7378435057e225a013c01f05fe06a401080270c5a299c01e8df51c3e341c6038c7717e6006424f8a431b1e365c1578cc7012602f43c88add092611c433c8341091a11542538e85128226841568ae90c7629a41f9830f1bc218ac73c8e8d1d4a13ac146818709f63a7c2c4802b053617942e384fd191a036c3e785d914922914035403d803e00846838c0718ee2fcc00c8027093e0bfc3168de11bd237d470f8a431b1e365c1578cc7012602f43c88add09260a7c23886790682123422a84a70c5606a475583d3191a00ee4d082ad14ce0fcc6f08df51d0a01341ad802b1cde13f401a85c7084a13d2013cd07003e008453482ff03520ed43168a67061e009c28882d30736176412a80258042156c00f82ff137e144402383510522028405182d30c5a299c1878487138a0b4408f8183107606e44a0882509762004093832f0b6a21a4431832d004a212412787d10e2e035c453865b0f7a0fb4074402785fe18b470f83d3191a3aac6fa8a6707e6301c63b8bf30032363c1578cc7012602f43c88add1bc2152c3ac8d97092619e41a0848d08aa129c4d082ad0c560bfc74280271d0a3aac6fa835b077601341bf8a42804f39bc01a8425004e173c293802b09f900d64d082ad1bea16fc538802b0c7613f4294885d009609b2013ce851d56363c2538df51cde0d242908a671bc20fcc2a587590b9e268474c8e9b0f3629c422280910c762b642948a430c290086534801f046a0bfc0808301114e093c128803d004214f46838d8f17e60abc00f8cc70cf20d046d18609012608d45348101114e094423a816715ba295c54b830119b633941278a651d0a387c17f80350a22074c2ec80a3138a39bc53789af0d02209444b824b123619fc10f802705220a0c445889105ae24443838a471432284c24f8a670a7600ec52489dd13c605cc380833b0b5100d601a8c8d07a500d6010801f05fe06a429e8d071b1e2fcc1578cc70cf20d046d18609012608d45348101114e094423a816715ba295c54b862b0602336c3cc8e851c3e13dc18c85251b2e127c253847113420ab401a403d94ca13344c6856d06460c242dd882512660c0c2ec86f0806b387c23889a11d5637d411a8a690202229c128824f0602299468385d914de009c02683d1148608642b44027904a093c74c8e9b0f36068c42f846712ea111400a86250ace299c3fa82dd01620c3c2814021803e29a4013851105a604344e2883b046a028c03388a7090e008417f81a9060208c4129868114ca225c150803514ce0acc237813102de01a4037842e806b22ac3fe803d105a00d2013ca69013a29a40308a6709be29a4180802114ca238400f8a6505fe26bc4a0802114d208d408088a7049e01dc212802680ef01846f08d8f1a0e2fcc157801f198e024c23a816715ba336c672862b191a0c64242854b046a) (ReplayFast.packedGroup 6 0x12e418783f3098a127c253875914860c6c02980210b8e25740158a4900760c1c25183b90a3900566c78da314ae365c24f8471094e387c6fa8a671bc2290c1f9831b00a6171c01a8015007500966c78d0717e60abc6638093191a04543c88add0036368c52b8009001a061466d8ccf19ca29a404e84f70c56301c26b84851b2e127c238853d0cf20d042468a97094e387c4d082ad104a0bfc532818f031a06446fa8e85004a148c7378a710c7625845338de114860fcc73c8e8d1d4a13ac146818709f63a7c2c48e991d360a6c4ba84430bca09d42b440259d0a00340c281911a0e00246fa82ff17e60bbc31685c714ce378452183f30bca2ba414d802480370034112800d14d20ed40c6818f0efa387c19e809d0036003441282ff14d206340c7877d0031006e7558e851a0e2fcc1578cc70126323408a879115ba00340c28cdb199e33944128a6505fe26bc0b48a471b1e365c249800909ee18ac60384d714da16e423886790682123422a84a7032237d44128127135e125c153855b0c5a213c521889300a60bec02189d8803329a419e862d0dda299c148830f05a2225a004c00d044e0024006818514ca29a404e88e08013003417f801914d20274004401994ce22ac50c830a8013011c17f8019001a06445998a49148a363c6838bf3055e331c0498c8d022a1e4456e8da314ae19e41a0848d0a7a2a5c2128e1f14d2061466d8ccf19ca299460384f70c56135c242849f0942123c00d8d8f1a0e2fcc1578cc70126323408a879115ba011c6d18a570cf20d04246853d152e00340c28cdb199e339431584f7180e135c242849f0942123c532801903222ccc5248a4505fe13342128e1f14d228bc0c98eab001204644ca898509120c2c50c8a0d1bc237a424d89a1055a00f40e98e6f104a24cc1fd85d514ca16ec4d784cd145e156c2a68e8500be29c402684030c76065c3c283ff14da03942e3863f071e108473c84eb1d1a09b40c384fb1d3e039c2c38b190ef627a201ec5d514ca16ec41289af0ab6153401e804d032e0ffc076831504161ed422383050bf9006e00d8061104a26bc532800d032628645068de11bd2126c0288e6f12b20a0c4478173111a179c02b4051801a064c5068825135e29942ad854d1d0a16fc74d895d12aa179c028828280c30c2c45588b31bc237a424d80611cde0d6c0e98825135e133412d8e8509ba014c25185448037363c6838bf3055e331c0498c8d022a1e4456e80471b46295c006818519b6333c672862b09ee301c26b8485093e128400c81911492291433c8341091a14f454b842514ca31dc17785c71d0a37ac00d4061801a064c4598825135e1334532855b077a096c2a6830d1d0a19542df84a512ba161c2f387b500ae04e4589405182e6015a023c00d05fe011c53388ab14320c2a023cc8d001a064400c8d8f1a0e061466d8cc717e60abc08a8ccf19ca29a40c6818f013a18ac27b8c0709ae12146cb80930f222b7424986790682123422a804705fe29940c98a690efa109404e8933099a3aac6c78d97135e2ccc70f8d0700d60ef46f08e850a960144737807b00c222cc4f0830d04b61d7432a887b029217644e84061877a156c2668825135e013412d875d067a1ab2028c6c714d1011e0288019001a0bfc5348067132a063421285d5130a264c5998a49148a011c4f0830d0caa2c04148801f112d011e4d7855b0a9a29a404e85d5126613340c28a6503260c2c506805f009a065c1ff80470bb2086c093814503aa050202fca6506121f0c2f3830501c20722028cd8f1a0e00340c28cdb198e2fcc1578c8d022a333c6728a690032109404e862b09ee301c26b84851b2e024c3c88add09260bbc22d85b913260bfc4b08de11bd2126c33c8341091a11542478e1f132a124408c8b33149229142ad89af032206341de854d1d0a0144004830d0d9a195473782ed0b7e1ed42c34051935e156c2a683bd126613340c9818514ca28bc2dd803d0616283402681970caa0ffc105855501ca111c3a981570a9e093c255404d9266156c2e981370d460b7a01ec65b024603dc105401997e60abc66386791b1e341c1a08093191a04543c88add091a00340c9818514ca064417f82eb1bc20f7c5338019098a123c4128a2f128227fc45980091162078c50989af1c3e29a466d8ccf19ca027460384f70c56135c242849f1bd2126c2ad86070a9a3a144e189c908c61514010403593b2140422b88890b9500660068193030a29940c882ff14d202744a081e31426283400c893311c6270c4e4887b102e17644244019801a064c0c28a6503220bfc517894113fe22cc458825a801b00640dd800d05fe250400c8a4d0ce500864d08053055a0d6c7378034801b0064010800d037500ee0d180830b6100d673c858306a614a47428616804300641e58020804f299c4558a190575008600c802102d62992010c20309da038c24485190232216c53489c500a1007e18b82d0803329a400c8021003e2994124852b138a0d8c47f401f803e006453282ff0c5a299c53480210a220464051886b046208dc0508a6504ae092427689c5091207ec10281b106d6062448d82a3026a10c403281d0804b18ec73d8e8d1d4a13ac30d828c804329a45548025003e0064683802118ee0bfc3168a671bc206a41e98eab1d0a299420b8cc717e602f46678cdd19ca)))) (q (q (ReplayFast.packedGroup 6 0x299c21c402d850a10d444b4025800e11dc142828f12820e84345832508720d3433d8235019e10d402e802d027d008e4a08a1b140e25044d78a1b000e156c3db865f042607a434786710fe605ec25b87fe804325044d7800704fe008400382c708da04d2010c0b30ab61edc1c281e8803f29a4006caa91395001e0038227001900662da83aa8027290c0054007801a06440068225000d002e4d082ad0025001e00580070865002e0058a68802719042638052801719f400f8de114ce341c00c853d1b46001c5f982af180e18ac1d480211d56387c011801f00423aac683800d00260614005402398ee00dc06382c10bd602f46468a6519ba108c20d84cd0822011430484c51ce23a1424f83df0071002e7388e1f0032001c3158c071bc2299c29e8da31b1e2fcc1578a6519b6151c470800b191a0d0405584f70c1211f413484c307be2b7449484c5093e123c6f48521093626842de4013801a06140108007003e0ea4020800d0326100452484cd14ca28bc2dd8165128226bc41280130ab60ef412d854d032e267c26e81f705c61d6c24c81630b59008601081850019008600f800d0326001c00c8a65004220942dd89330802286c4ca898512f217541fd88df019a02d40ae402194d6074c063401f801a061404e801f18ee2fcc53383f31bea00646f08d07055e02f423e826915ba13143ac853d1b46363c66d800714ca151c00583410c120f7c3068c070962387c49489a1093e0ab4521802114d639c40118e791d56160c0404021904a26dc00387b70ab600340c984d30cbe250450d892b035e06b41a28291059a259c42883851116132a00fc00714ca007c00681930ab626dc01083d303a500863db8689011a29ac32f8941143604244da86f70995007e6838c8d003e3aac0108e1f013a006453383f31bea37845f982af022a11f41348add098a1d643cc853d1b46363c66d800714ca151c00583410c120f7c30684f715a224a41ad849f14863a14029402197e60abc64681150f32341c70f809d000e29ac50d865f16020a4453383f31bea00646f08bf3055e11f41348add098a1d644d0853d1b46363c66d8a650a8e002c1a0860907be18347378273136e0c3c00684f715a206bc0d68929068e127c49583a502f21684357401f94ce0fcc6fa80191bc2341c5f982af191a045423e826915ba13143ac8e1f134214f46d18d8f19b6001c532854700160d0430483df0c1a0ab40e98e1f17e60abc64681150f320c3c319800714d6197c50d8941136e05242ad8019104a15340098a650f6e341c006819309ee2b44494849f02f2122c26580a9024e1c34388892b0652281c4c283fb05b2063448d40198032001c22840198032089400640198032089c0064019801a06445348a67003200340c686c68033001c5358941143600642ad87b70cbe03a405940198bb229a4006801905aa0b3c3bc4019803e0034090818514d20cf400386fb14d60ed4533830f143600644a089af002600340c98a6501121a643e782a7149200fc04d82010186069c57d8a53029216d403f873d13ce076a00fca69001a007c16a82cf0ef1007e00f81850019007e00f85d914d2001c5358a1b128200340c989af14ca28bc2dd8085067a001c5358a1b075225041e287b6803f00340c28a69001a007c16a82cf0ef1007e70f8a6707e637d46f08d071b1e2fcc1578c8d022a11f42a0834104d22b7424683df0c1a001c534879900323aac04e833d09ee02dc56889290a96006c00f85a11009007e7378a6b10be18d200cc0190322003200cc01914d1006e6fa83f30eb1006600c8a67001a29ac0c6848080330b4c2888019043e001c4d7800d031a286c533819308f2006c16980190a22087c0068007135e06345338193080226541d485d5010d006e18783b50bea176444b839b016e007c3f487c100aa1d1c51a86e71326207200cc511000e0b4c19e84d2802b32343158318801314943cc844a800f001c113800c800f00541e982ff0c5a3a14006818519b6331c17f8a69002a006c00c809d180e2fcc31580ab199e33940c6818f0cda20944d78a65158e341c70f8a67061e001c244811907860c44584836d07ca052c17b40079cde001c24f8a470afa09740b482d70b25001e5f982af198e024c31580ab0f222b746f084c5001237d453383f30eb214f433c8d8f0682368c3048a57152e183c4d082ad14e218ec41282ff001a06444a089af030a29945218e791d1a3a942ad80db09d615345228a49051a061c27d8e9f1d323a6c252879b0482161c4ba837d0f6a001c352877b034d006e2128511104a056200cc01507a60034534818d031e1df417f88250031005629e8bf3055e331c33c8d8f1a0e0d040498c8d022a1e4456e848d0036368c52b8a97001a061466d8ccf19ca29940c88e1f14d200246fa82ff135e25044128015084a144442281a11d563a144e484a3148e365c24f84a708e200845218960802b3a140128eab104a0bfc29e8bf3055e331c33c8d8f1a0e0d040498c8d022a1e4456e848d0036368c52b8a97199e00340c28cdb032229a400480350f32027460384f70c56135c2928961002900d60128eab104a0bfc4d7853d17e60abc66386791b1e341c1a08093191a04543c88add091a006c6d18a57152e00340c28cdb199e339453281911c3e29a40048df518ee18b40c08a671bc2) (q (ReplayFast.packedGroup 6 0x16044d88a6d19e6097448881f90ff61954472847b029a0a9201ccd0717e60abc646811508fa0084663879115ba333c60384f70c56002400b8da311ba085c0de8041005a3aac0218e1f05fe37d474283bf0ac6011474c8e9b088600f42c08038808b341c5f982af191a045423e8021198e1e4456e8ccf180e13dc3158009042e06f400b80411bea158c6d188dd005a3aac0218e1f1d0a081c01d85bf19b61d641808203070231dc0e54017805a3aac70f80371a0e2fcc1578c8d022a11f40108cc70f222b7410b8ccf180e13dc3158009037a3a1400382a7092e0af41da89cb1bbe0f7c00b80070046010c01082ff0146176400383b5057a01141de82e113622504192824b037211ec3f381970cb61a1c35c8878808b0e6c4d88941125617fc01f882f115a1a1c41f86b910ea196c022401794ca337415580e304920c041dd8417040615e400a8c771cde0ac453680171b3204cc249853f008d011635181a6807f0b8401f402d8086122408c804505c2299412489c5005901160108007006e09fc16382ff008628644d883bd008a013e05189c5112e092c33f80010522013c25d404d858a225a022c1b90c8e0daa021ce1f006e341c5f982af191a045423e8021198e1e4456e8217199e301c27b862b001206f417f8df51d0a001c5338de107e60e844e583df077e18341958da3003600bc755800b14861604056803d0b7e39bc21a8285112d00f63158c071a0e32345f98e991d3600ac4ba833704ea31dc536830119b60052017ca67061e0e8408c827f058e0b1407e8231149e271409a8897075e0edc4d8845f01be0dac04a891d069a1f4c0174037991a13dc6838bf3055e045423e8021198e1e4456e8217199e001c0c28cdb19ca12e40de803707be377c4e58040806f00dc01e8a688083368c2ee403d831a001c1428896807737d42b185bf040e14343ac403794d2341c5f982af191a045423e8021198e1e4456e84f7199e061466d8ce50972301c315803d05de36642498c771cde299417f8df51d0a010450c82e11c3e013470f80410042001c3d88d0717e60abc646811508fa331c3c88add09ee333c0c28cdb19ca12e4603862b007a0bbc6cc849318ee39bc17f8df51d0a00341da8ddf00760f842b18043063e0e6c2ec839f074e24ac2ff80451d56011c01584a9034608341c381ef0eb2234c01b404d9b46160414f84710ac6014401080070f620bfc75583bd009a000418f8913032e0a440274051808e002c74c8e9b00560f442218975028d013e32a8b00809b063444b40479bea158c2df864b0eb2234c1c383810cd21f140f74045863e0b9c4894043831a225a020c021000e341c5f982af191a045423e8cc70f222b7427b8ccf030a336c67284b9180e18ac01e82ef1b32124c737818d1bea299c6f083f307c2183400d82731c3e272c4d08da3112e16041628a431d56190201eca69004239bc64684f717e60abc08a8cc7199e341c0c28cdb19ca12e401e80070f6211b409a403d9d5600f40c28a6505c2028c3bc8001007d00f670f8021000e1ec40c28cdb14ca323427b8d0717e60abc08a847d198e1e4456e82ff1bea3a145338de1007a0fcc3468da3077e183449c801b0bb21a8c00585bf148616c42c0403f85f212ea01eca6707420cac3d88101031a0a9c24b8897076a13e410d837909fe0ac2010c00700420bcc534403995ae00e2010c021087100e6103879b007100ee12984e704bd00e66cc858108e2081c0058e991d362324222844e806f0874005403594ca13b42d38a1b0f6e197c4d883bd030a054c15b87230e4a27f423d886f0fce0004343843b112e0aa41e4842880470a141c140218042387c5348b33143610946838bf3055e323408a847d0a8237d4742800714ce37841f989cb099e368c60384f70c56130c0b38add047a17341ef860d00463aac01a84ed01c609240c283bd006e1c74010842514362ccc53380231d5600d41f98df51bc2001c4e58d0717e60abc646811508fa150453483a1099e301c27b862b0986059c56e823d0b9a0f7c306830f1d0a1edc229865f069a0dd41bc87c504120efc00d8ae103460d9c7378285086a225a01bccdd02a607c40228071077e006c0058a430b0200dc4fe8001022e06dc453403789da092407181f100e22be40a98cdd0cbe001c53384530f6e286c59980231d5629a41d084cf0c56301c1878d07191a3a145f9834d056e0dd41aa85a10f8a293c0d1825905920d9c63b81991cdd00d6010842514362ccc53380231d560fcc6fa8de1000e272c6838bf3055e323408a847d0a8229a41d084cf180e13dc31584c302ce2b7411e85cd07be18346d1830f1c3e3a145328cdb1252151c1df801b0016290c2c08a6d08a60d341ba83790f8a170463b8101046a00d411888a70bb2093c1298a6f03460d9c73783ad017d00d60d781ad0689008e534800709120464162897d132a008c16389c5112e04d434680df08be11a435883af076e24742208957011e1cdc0aa402d89da038c101810e804b2b84053402394d209fc49d40218042064c38e8a6914ca092407184ed15f2054c3928825136e08ac419883510b6013c3778437025a1042010ca6900420bcc0034021806a29a44a0868b1436001c0168825004203544e489410db6251c0b28023004900b632f802d0f6e156c00384110ce2166c06085f8806b) (ReplayFast.packedGroup 6 0x2ccc517865f1436007457088b1004e029a00aca650026008417f801511560b840258028802b29a46838bf3180e18ac05582af08fa09a456e801f0a8209e42e6801314ca23840108009008237841df8cdb198e005417f802d002e001a016ceab0007003470f8a49148a299c00383a11bc2004c00f84251a0e3a14187819f000637a40138e6f0c3e176474c8e9b12ea1e6c2dd89330d460ce41f3402794ce10d426a805d05920342001c9331b461604536857d04ba2a9413a800301e205744e184628043004c4bd8013075228bc0038a670a5e250400e8325116229a41d083bd08a60d340cb81b901420b241ac8a4e803f007c010843305fd007e003801f14cd00862ec802114ca0eec0188013005a00345998a49148a22ac50c8901136224943fe82f90ab61e340318027039e03cc52987f712061ed41144031803e001a017ca19115624943fe878d07b22094328402d800e007c533402180260084016897b05fd00266638bf3055e323408a8ccf180e13dc004402d8026008450c8a2f11561d9c396872f00530b945584021800e007c533401d8e3a2c5a006ca69004200a400682ff1432004c45585ef0cde25044bf830b05ca299427982491362007453283011362092407181d7143222ac1858941000e1444244827f023203bc01682e913ae17644e689330256050c341401d89a2007408d80970b3a229c3de8a328053008400682ff002600a400f8006805b299428c824901c601244e2805a805322ac4bf89250ffa00c2010c433001b29a4006401d9362182a006ca67061e001c1d08013003a003417f80130b7628bc4a08a67061e24cc00383a1077a26c400b84d10d1e0c3414c88090bb623f41bd834c803b29940c2824902a614ac1ae807109f2045c45381b503660d2a00bc5110045003600983a914ce001c00b801d001a008200eca6b0059005e00e8a67002e00a4003402d94ce001c2f58689059613540684021939a10044a0872308f6180433188fb147d005e53280e3049213b400983a914ce001c2f583bd00420a1400b850703261c8c30281fb15f211ec03889ed022e126458c84370839008653280e309da29ac20089b103261c8c30284d103d22be4186847b06c6046c51f883316320b6a00bca650492299c1e0835906ba288400b868c803b004c38e800708020bca00bca6504921f5c22e82c88027004c00b83d2802729a40038511058e004c53281850032054c12b81ff040a271400dc51b11fe117c234835f11ed004e00b801300360bfc4d88007058e286417085c9077a09fc0cb87e70002034c051804f0ef20daa00dc4390027004c04e8a688027004c526801314ce005c00d8013002e175c26c401b94ca15c43e585d7000e006c00e80068037032434e89cd045a0bfc00c89990d9229a4414830f05b1006653281850879004e003801305e629a2009cd070c562fcc60380ab055e00640a88add08462994010842514ce0fcc6f08df51d0a001c5348e1f13960e846d185cd07be18340148eab0026001c53380190052005c5338007139a29a418783a114ca092407184ed0d12114c25e88290d1a0d341ab83b28027331c1018301065631dc22587c504de0efc29b801b0b02004a014ca6914ca0924244804d058e2714510868d06c2191200cc021084a005c53489cd14ce001c34485c9004612f4414847b00321a32011ca6914ce01340c6802e8043008400382f314d100860108017139a2112010ca69000e005c010800704fe29ac4d88941058e299c18783a10b921f3c2b882d9063a221c196402194ca09fc5358511030a00ba00bc01703760bfc0b5841914ca092407184ed07660164036401794d202745348aa914d2341c5f982af191a045423e8021198e1e4456e8217199e301c27b862b001206f417f8df51d0a387c021802d1d56005c6d1804111ba008c5328cdd05560c0420b8203002a31dc5368d990b020a7c238856300160f4401485131bbe06fc01587c5040e0a7441282a51cde224c15c40299bea37a43268dfd0cc22322011c007004602842ec804305c200b400b83bd00420bfc4d889411c3e00dc74280071cde00a42ec8d0717e60abc646811508fa331c3c88add199e301c27b862b0012085c0de80411b460bfc00383a11256377c2ff83bf007212944ae885f15661a8c3da87bb082500e62ec85ff1cde028c6838bf3055e323408a847d198e1e4456e8ccf180e13dc315800911ba0bfc4a08eab040e00ec01f8cdb105e22b435c8301161615da014c0391bbe0c3c023882905860b241cb81170372037c3f38899032e034c32d86870d720cc415480291d32102c2028915163201d4127840e805339bc01c8ddf00860b846838bf3055e323408a847d0042331c3c88add199e301c27b862b0012005c6d188dd042e06f402082ff005a25047558a191c3e3a141038045094200f418080290aed00f65f982af191a04546638ccf180e13dc315800905fe336c17780150d6a2acc01e40479a0e2fcc1578c8d022a11f40108cc70f222b746678c0709ee18ac0048217037a005c0208df51cde00e46ef83f30c1a0c3c02182e11b46237417f802d12823aac50c8e1f1d0a0b6402386a30942160401e801519b60c041018c7709fa15ac2d186230b5e17fc53788c10e9a163a023c30f00360b642df86a3094a257442f85ff14de248449385e6807b))) (q (ReplayFast.packedGroup 5 0xc00484191a0e0044536801680130004532800314d2002419082150026299c2718a191bbe2fcc1578ae70c56301c055847d1142337464684f7001e105c57a8cc7063226cc0718df51c3e002c1808195112e0f6c56a878a801739bc15780ab08fa22842a08279037a299420b8c8d19ba3a1463b84191a0e004415583bf0a7a002c56585211bfa154c4d08a710c7600340df86e900561d1400a40179b46247a006c5130bca2274006829b0f1a113a009c00314d2143c534800114ca000c271818b122e0f741ed889680130024533800114d2000c53280f9005d00265348003000229940ce850f09c6245c1ee8008801f02ac2ac400d8026005c006826d001e3a7c2638588802b0054464800d0f2a09b474f800e802f3a942f440159d4617a2009ce7b1d19003e7558560801b3aac2af400b87be158a004c00b14d100160a98a64800329a400180010d3629aa000c0010006143c0c8803307b60f7444b40018002299c1708a1b1282000c28781bb0e3a001c34d87b71362197c00485e300490006534800303220014000803307b60f7444b400180061a6c17f800714ce286417089b10142028c33b8001097606e432a8391101d002e0c8850f00660f6c44b40018002178c007889680130c840c884e1032a22a411f824504a62b7c25f80a1112e203c26082c90ebe23dc21f83ea800b000c2878a688007000c0028012800719f40018a6b14d200240034003800629a400480068007000c0178012801310d414288968007001c00182f314d1000e003801314d2009c6f08d0717e60abc603862b0156000c211801f02a22b742e683df14ce005420b8cdd14d20c0463b839919ca291c1df848f14b2003470f8b331b4610947428e6f0012331c26b8a6d0b0237a424d800b001a001c212802280173aac30f800b00560e3c2898c8d0d12107a004c00314ce005453480070742114c533818502a60c3c0e181c1068d000e009800d084a007c00a8a69003a37845f982af180e18ac055847d11c2323427b84c302ce15046838add04f217341ef8a670602005c00483bf198e31dc00383a104060cac3e283fd0005007600380231d55005e00983a9003900560098a65002a005c4bd82fe802f004c50c88ab077a0b9431e401597e6301c31580ab055e11f413485411a0e2b7413c801f0b9a37841ef8a67002a31dc0098a6511c2323466d8da3001a1094742800714d2387c0108cc705fe002417783bf0b02123c6f4849b00520054010800705fe29a400b8eaa8053002c1c780290c3e009c73740299d323a6c0158975088609d41fc4021802629a4532800707520bcc00ec0070f6e1c740098a69001a) (q (ReplayFast.packedGroup 2 0x6a002c0050d12000c53480090d3629aa004c0051282107a002c00314d2143c5348005000629ac0008a65042a0c9c17a400594d20004004800b14d2001c1d08003000229940ce8005038200d422984c88017299c01a4009800629a42878ae700023374646862b198e0c645f98c0709ee003c53284171366) (ReplayFast.packedGroup 1 0x404c8a68800329a400280030a16000c00283d50002299419089630982001c163818b09c60064071824704ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808400400a00000002000a000000000000080008000000820800008000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808400400a00000002000a000000000000080008000000820800008000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808400400a00000002000a000000000000080008000000820800008000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [27, 47, 53, 59, 87, 103, 157, 159, 173, 205, 207, 218, 230, 235, 243] 0x808400400a00000002000a000000000000080008000000820800008000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ false
    have hv : Q7.OrbitH7.ext p d 13 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 23 ≠ false
    have hv : Q7.OrbitH7.ext p d 23 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j5.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
