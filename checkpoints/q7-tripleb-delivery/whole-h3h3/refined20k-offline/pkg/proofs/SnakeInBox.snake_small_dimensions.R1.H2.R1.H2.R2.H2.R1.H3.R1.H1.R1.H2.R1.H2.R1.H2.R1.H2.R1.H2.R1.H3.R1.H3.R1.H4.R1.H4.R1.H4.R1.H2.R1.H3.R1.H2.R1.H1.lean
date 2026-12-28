import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x173ee02a0)) (leaf 0x1f62f45d83b)) (.fork (leaf 0xfa1742a81d) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1ea1d439835) (leaf 0xcd593242))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1622a452889) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ca334628c3)) (.fork (leaf 0xda1ac2582b) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1e636c698c3)) (.fork (leaf 0x15623c45883) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xea15429845) (leaf 0x10f1fb)) (.fork (leaf 0x1622b448831) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x18ff1862e)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe61ac31843) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1a233c668c9)) (.fork (leaf 0xf61cc3583b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1622bc5382f) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1d234464889)) (.fork (leaf 0xde1ac2782f) (leaf 0x11d80a))) (.fork (.fork (leaf 0x109145) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1c629451883) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f23646b899)) (.fork (leaf 0x16224447889) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x11620c05803)) (.fork (leaf 0x17e2dc598a7) (leaf 0x14b866)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 55 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 63 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1548f8)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1021842c851) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x19e32c4784f)) (.fork (leaf 0x1ee1dc39857) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17a2c4568ab) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1ce35c648c7)) (.fork (leaf 0xda1ac3284d) (leaf 0xb5563234))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1c22844f89d) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x15e2444788b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x2023c460881)) (.fork (leaf 0x1e62dc59893) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x202304588a1)) (.fork (leaf 0x1ca19422825) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1d239452865)) (.fork (leaf 0x17a2744a81d) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1a233448851)) (.fork (leaf 0x12622c41803) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x19a32c6284d)) (.fork (leaf 0x1e61cc31853) (leaf 0x11f88e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x114a27)) (.fork (leaf 0x1ca2b452825) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f636c698cb)) (.fork (leaf 0x1aa2644a893) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xea1541a815)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 59 [57, 43, 123] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1528f4)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xfe17c2b84f) (leaf 0xba15426845))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fa3746689d)) (.fork (leaf 0x1722644b889) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be3446784f)) (.fork (leaf 0xf21dc39837) (leaf 0xd159b244))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1e638c698b3)) (.fork (leaf 0x1762bc568ab) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ca35462845)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1de39c63867)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b235462855)) (.fork (leaf 0x19a2b44688b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x63e)) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1ca19431825) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ea394718c5)) (.fork (leaf 0x17a2744d81d) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c234467891)) (.fork (leaf 0x1021fc3783f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1de2fc578ab) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1b633c658c3)) (.fork (leaf 0x1021c436851) (leaf 0x11e88c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1be3746d8cb)) (.fork (leaf 0x340580a012223846010) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xba1340e80d)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(finish h)⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x15687c)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xd619431823) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1762744d88b) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1de33c4784f)) (.fork (leaf 0x1021e43a839) (leaf 0x124898))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x19231c62889)) (.fork (leaf 0xe21bc3584f) (leaf 0xb956b236))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1d239c64869)) (.fork (leaf 0x1822844e899) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x7506a)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1a632c61883)) (.fork (leaf 0x1ce19c23827) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1e6354698c3)) (.fork (leaf 0x19224444809) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1e22c4578ad) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1da3746684d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x120890))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1aa2d44e895) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1722dc54839) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x176ee65ca)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x10915d) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1c23746689d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1a233c6388f)) (.fork (leaf 0xfa1d42a835) (leaf 0xcf597242))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1d22c454889) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ca334648c5)) (.fork (leaf 0xf61bc3584b) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1aa34c62895)) (.fork (leaf 0x15a2444688b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x2023f47d8dd)) (.fork (leaf 0x16e2d459893) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x2b9)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x10a163) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1a233c66851)) (.fork (leaf 0x1021f43685d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1de2c45782f) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1b633c668cb)) (.fork (leaf 0xde19c2782f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1c62ac51883) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1b235464859)) (.fork (leaf 0x1a224446889) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x12222408809)) (.fork (leaf 0x16e2cc4b837) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 56 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(start h 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1558fa)) (leaf 0x1822f45689d)) (.fork (leaf 0xce19431843) (leaf 0x20238440861))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x19e31c4784f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1da2f4568ab) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ce35c678c7)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x11b806))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1d239c72869)) (.fork (leaf 0x14227c4c821) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1be35c63897)) (.fork (leaf 0x15e27c4788b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x87)) (.fork (leaf 0x16a2cc52895) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a631461883)) (.fork (leaf 0x1ce1dc33863) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea39452865)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b6354698c3)) (.fork (leaf 0x18624c41803) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1da3446688d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xc758730c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023c4768d1)) (.fork (leaf 0x16e2bc548a7) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1aa25449815) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xee15c1b817)) (.fork (leaf 0x1822e45b8a9) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1538f6)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xfe17c2781f) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1b22644a889) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x19e32c6388f)) (.fork (leaf 0xfe1dc39837) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1762b45588b) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ae324638c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ea3746a855)) (.fork (leaf 0x19a2b44e88d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023fc70881)) (.fork (leaf 0x1762dc59893) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1ca1b432845) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1422744681d) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c234466891)) (.fork (leaf 0x2022043f861) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x15e29c4782f) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1a23346584d)) (.fork (leaf 0x1e61dc3a873) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x109147) (leaf 0x1de39c5786f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f63746d8cb)) (.fork (leaf 0x1a625c49883) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xde13c1780f)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(pinD h 58 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x15787e)) (leaf 0x1822fc5b8af)) (.fork (leaf 0xd619c31843) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x2023846e8a1)) (.fork (leaf 0x17627c4d893) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1ec3583b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1a232462889)) (.fork (leaf 0xde1ac3384f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1c22844e891) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1c23646b8c9)) (.fork (leaf 0x10d18f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x2402803004003004)) (.fork (leaf 0x1722dc59837) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x19a324628c3)) (.fork (leaf 0xde1b435863) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1be2844f897) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1b635c69893)) (.fork (leaf 0x11e23445883) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1622b454831) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfa1d439835) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f63d479873)) (.fork (leaf 0x15229c52889) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1c23746d89d)) (.fork (leaf 0x16e2644b893) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822e45a899) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1518f2)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xfa1742681d) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a233c6584f)) (.fork (leaf 0xf21d42a835) (leaf 0xce595242))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1d22a452889) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ca31461845)) (.fork (leaf 0xde1ac3184b) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1d239c638a7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e636c69853)) (.fork (leaf 0x1962ac45883) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1141fb)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x2b5)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1c61cc35863) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ce39471863)) (.fork (leaf 0x1b627c4d81b) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e2344678cd)) (.fork (leaf 0x1f61ec3583b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1de2c45788f) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1de1bc3582f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1da3946686d)) (.fork (leaf 0x16629c51883) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1c23646a8c9)) (.fork (leaf 0x14224446889) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x14620c11803)) (.fork (leaf 0x16e2cc53897) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 56 1 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(start h 2 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x181efc2a8)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xd619c32863) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x13e2744d88b) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1be33c6384f)) (.fork (leaf 0xfe1dc2b837) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1da2c4568ab) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1da1b43584d) (leaf 0xb6565234))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1d239c728c9)) (.fork (leaf 0x1822844f899) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ee35c69897)) (.fork (leaf 0x19e27c4888f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x85)) (.fork (leaf 0x1e62ec59893) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x18e31461883)) (.fork (leaf 0x1ce1a433863) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea394628a5)) (.fork (leaf 0x1ba2744681d) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x18622c41803) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1a23346284d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023c4778d1)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f636c6589b)) (.fork (leaf 0x1aa2744a893) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xbe15c0f817)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 59 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17aeee2a4)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1be17c2b84f) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1422644a889) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de3446784f)) (.fork (leaf 0xf21dc2b837) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1e634c59873)) (.fork (leaf 0x15e2b45582b) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x10e1c5)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ba35462855)) (.fork (leaf 0x19a2744888d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023fc778bf)) (.fork (leaf 0x1e62d459893) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1ca1d436865) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1ba2844e895) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e2344668c9)) (.fork (leaf 0x2022043f87d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1de2bc5582f) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b633c6584b)) (.fork (leaf 0x1021c428831) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1de39c678af)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ba36c698cb)) (.fork (leaf 0x16625449883) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 57 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1887092ac)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xe619431823) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x2023846f8dd)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b232463889)) (.fork (leaf 0xe21bc3384f) (leaf 0xba56d236))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1d239464869)) (.fork (leaf 0x1422744c821) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1b235c6a899)) (.fork (leaf 0x19e27c4780f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x2102202402803004)) (.fork (leaf 0x1722dc598a7) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c634c61883)) (.fork (leaf 0xd219c32849) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1b635c698c3)) (.fork (leaf 0x19226444809) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1822c4568a9) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf21d439855) (leaf 0xca58d240))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1c23746d8d5)) (.fork (leaf 0x10e195) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x14227c1081f)) (.fork (leaf 0x1722dc4c839) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 61 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1776e75cc)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xc217c2b81f) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ba3546689d)) (.fork (leaf 0x13225c4a889) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1de37c688cf)) (.fork (leaf 0x1ea1d42a835) (leaf 0x122894))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1f63cc69873)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ca354668c5)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x10813f) (leaf 0x1ce38c638a7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea35469895)) (.fork (leaf 0x15a2744688b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xb215422815) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1762d4598a3) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2bd)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ca1d432863) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e639c718c3)) (.fork (leaf 0x17a2744d895) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1e2344678c9)) (.fork (leaf 0x1021fc3d85f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15e2ac5388f) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1b6334658c3)) (.fork (leaf 0x108a0f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1e23bc738cf)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1b23544c859)) (.fork (leaf 0x1a228448889) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x15222414809)) (.fork (leaf 0x16e29c4b837) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 56 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(start h 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1857032aa)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xe61ac32863) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1be35c6789f)) (.fork (leaf 0x1762744d893) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1de37c6784f)) (.fork (leaf 0x1021e43b839) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1622b45288d) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x10a16d) (leaf 0xb8569236))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1c22844f891) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ae31c4b857)) (.fork (leaf 0x13e23c4580f) (leaf 0x12b826))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x6604c)) (.fork (leaf 0x1ea2e45a835) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x19631c61883)) (.fork (leaf 0x1ce19c31827) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b635469893)) (.fork (leaf 0x13224444809) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1822c4578ad) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ba3346284d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xc8589310))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023c4688b1)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1aa2744c895) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1822e45b839) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 60 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17e6f52a6)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1021842e859) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1c237c6789f)) (.fork (leaf 0x1b22844c889) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1de33c6588f)) (.fork (leaf 0xee1cc33837) (leaf 0x123896))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1762bc5588b) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe21b43584d) (leaf 0xb4561234))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x14227c4e891) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1aa3144a855)) (.fork (leaf 0x19a2b44680d) (leaf 0x12a824))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023f470881)) (.fork (leaf 0x1762dc59833) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2023045c8b1)) (.fork (leaf 0x1ca1d432845) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea3a472865)) (.fork (leaf 0x17a2844e81d) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e234466891)) (.fork (leaf 0x2022043c841) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da334658c5)) (.fork (leaf 0x1e61dc39863) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1101ef)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x13a2644a893) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xba1540e815)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 58 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x18bf102ae)) (leaf 0x1822fc5789f)) (.fork (leaf 0xe619c31843) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x17627c4d88b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe1ec3983b) (leaf 0x12581a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d232462889)) (.fork (leaf 0xfe1bc3584f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15629451883) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23646b8c9)) (.fork (leaf 0x12223c46889) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ca324628c3)) (.fork (leaf 0xf61b435863) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1de3a4738a7)) (.fork (leaf 0x17e2844f88f) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1e635c698c3)) (.fork (leaf 0x15623445883) (leaf 0x1288a0))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x3f43f87e0fb1e43a85d07a)) (.fork (leaf 0x1822c456831) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xea1cc32835) (leaf 0x121812))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1722a453889) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x16e27c4c897) (leaf 0x1308b0))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17a2ec5983b) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 62 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(low h 125 [126, 127, 121, 117, 93, 61] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x151872)) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ba36c6689d)) (.fork (leaf 0x16e27c4b893) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1de344678cb)) (.fork (leaf 0xf21d432835) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1722a452889) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ca354628c3)) (.fork (leaf 0xf61bc35863) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1be2844f81f) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1e636c69893)) (.fork (leaf 0x19623c45883) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x110a1f)) (.fork (leaf 0x1e22c456831) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x2b3)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe61ac31823) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1ce394718a3)) (.fork (leaf 0x17627c4d81b) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c2344678cd)) (.fork (leaf 0x1f61ec3983b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1de2fc588af) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d236464889)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11d88a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1da394668ad)) (.fork (leaf 0x15629c51883) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1b235c4c859)) (.fork (leaf 0x1a224447889) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x12620c09803)) (.fork (leaf 0x17e2dc59837) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 56 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(start h 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1816fb2a8)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13e2744d893) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1be33c6388f)) (.fork (leaf 0xfe1dc33857) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1622b45588d) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfa1b43584d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1f23a4738e5)) (.fork (leaf 0x14227c4e821) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ee3646b857)) (.fork (leaf 0x15e27c4888f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x5)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x14622c41803) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1da344668c5)) (.fork (leaf 0x1e61cc31833) (leaf 0xc658523e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1161ef)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1b634c6589b)) (.fork (leaf 0x16a2744a893) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1722dc5a899) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 59 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17a6ed2a4)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xbe15c2781f) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1b22644b889) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1de3446788f)) (.fork (leaf 0xf21dc33857) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1e638c69873)) (.fork (leaf 0x15e2b45588b) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ea3646a895)) (.fork (leaf 0x15a2744888d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1e62d4598a3) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1ca1a432825) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ca38c628a5)) (.fork (leaf 0x17a2844e895) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1a233c48851)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12681c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1de2bc5588f) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b633c6588b)) (.fork (leaf 0x1021c436831) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fe3bc738af)) (.fork (leaf 0x16a2b4528a3) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1f637c6e8db)) (.fork (leaf 0x12e25449883) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x13a2340e80d)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 57 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1568fc)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xe619431843) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x116a2b)) (.fork (leaf 0x1b62744d88b) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021e42c839) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a232463889)) (.fork (leaf 0xe21bc3582f) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1d239c54869)) (.fork (leaf 0x1c22844e899) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15e27c4780f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x79072)) (.fork (leaf 0x17e2e45b8b3) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1c632c61883)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e635469893)) (.fork (leaf 0x15226444809) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1622bc56831) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ba3344684d)) (.fork (leaf 0xf21d439865) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1422741081d)) (.fork (leaf 0x1f22e45b899) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 91 [92, 89, 95] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1776e72a2)) (leaf 0x1762cc5583b)) (.fork (leaf 0xc217c2b84f) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16e27c4b817) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1a233c6384f)) (.fork (leaf 0xea1942a835) (leaf 0x122814))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1f63cc71873)) (.fork (leaf 0x1d22e454889) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ca354648c5)) (.fork (leaf 0xd618c2582b) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x10413f) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1be27c4781f) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1aa34c62855)) (.fork (leaf 0x19a2444688b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x2bb)) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1ca1a432863) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1e639471863)) (.fork (leaf 0x1422744d895) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1c2344678c9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17e2bc558a7) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x19e3346588b)) (.fork (leaf 0xfe1bc2782f) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1da3345686d)) (.fork (leaf 0x1c62cc51883) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x1f23646a899)) (.fork (leaf 0x16228448889) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1322240c809)) (.fork (leaf 0x17e2dc53837) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 56 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(start h 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x184f022aa)) (leaf 0x17a2d45689d)) (.fork (leaf 0xce19431823) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1be36c4f85f)) (.fork (leaf 0x13e2744d81b) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1de37c6788f)) (.fork (leaf 0x106a0b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x17a2c4568a5) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ce33c63847)) (.fork (leaf 0x10616d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1822844f891) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1be35c63857)) (.fork (leaf 0x19e27c4788b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x5702e)) (.fork (leaf 0x1ea2d459835) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c631461883)) (.fork (leaf 0x1ce19c31847) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ca31452865)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x18628c41803) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1622bc568a9) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1da3446684d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x16a2744c895) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1822e45b899) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 60 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x17def42a6)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x10aa13) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1722844c889) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x19e32c6384f)) (.fork (leaf 0xee1cc33857) (leaf 0x123816))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1762bc558a3) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ce324638c3)) (.fork (leaf 0xe21b435865) (leaf 0x11a804))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x14227c4e899) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ea35462895)) (.fork (leaf 0x15a2744680d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2023fc60881)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x2023045f8a1)) (.fork (leaf 0x1ca1b432825) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1ba2f45089d) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c234466851)) (.fork (leaf 0x2022043f841) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1de2bc4782f) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ba334658c5)) (.fork (leaf 0x1e61d439863) (leaf 0xc4581300))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1be36c698cb)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x7a0d40e815)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x14d8ea)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(inc h 58 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1578fe)) (leaf 0x1822fc5b89f)) (.fork (leaf 0xd619c31823) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x2023846c8a1)) (.fork (leaf 0x1b627c4d893) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfe1ec3986b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x13ee764ea))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b232462889)) (.fork (leaf 0xde1ac3382f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e23b4728ad)) (.fork (leaf 0x14227448821) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1c23646b899)) (.fork (leaf 0x11518f) (leaf 0x12c828))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x640a813024043084)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1aa324628c3)) (.fork (leaf 0xf61bc3686b) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x14227c4b81f) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1b635c69853)) (.fork (leaf 0x13623445883) (leaf 0x128820))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1822c456891) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xea1cc32855) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1622a453889) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1ae2644b893) (leaf 0x130830))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xde19c17827)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x176ee62a2)) (leaf 0x17e2ec5583b)) (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be344678c7)) (.fork (leaf 0xfa1d432855) (leaf 0xced96242))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1722c454889) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1aa334648c5)) (.fork (leaf 0xde1ac3182b) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1d239c63867)) (.fork (leaf 0x13e25c4781f) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x2023f47d8f5)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x2b7)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1e6394718c3)) (.fork (leaf 0x1b62ec4d893) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1a233c66891)) (.fork (leaf 0x104a07) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1622bc4782f) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x19e334658c3)) (.fork (leaf 0xfe1bc3384f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1da3945686d)) (.fork (leaf 0x1662ac51883) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1c23646a899)) (.fork (leaf 0x16224446889) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x18620c21803)) (.fork (leaf 0x16e2cc53837) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 56 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(start h 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x15587a)) (leaf 0x1822f45a89d)) (.fork (leaf 0xe619c32863) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x104139) (leaf 0x1be36c6789f)) (.fork (leaf 0x17627c4e89b) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de33c6388f)) (.fork (leaf 0xee19c2b837) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1f23d4798d5)) (.fork (leaf 0x17a2b4558a5) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xfa1b43284d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1d239c728a9)) (.fork (leaf 0x1c22844f899) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ae34c4b857)) (.fork (leaf 0x19e2bc4888f) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x7)) (.fork (leaf 0x1722d459835) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x19631461883)) (.fork (leaf 0x1ce1bc33863) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea39462865)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ae35469893)) (.fork (leaf 0x14624c41803) (leaf 0x12781e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2023e46c8b9)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1da374688cd)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xc758723e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1aa2d44a893) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x13e25c0f817)) (.fork (leaf 0x1722dc5a839) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x153876)) (leaf 0x1822f45d89d)) (.fork (leaf 0xfe17c2b81f) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1722644a889) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1a233c4784f)) (.fork (leaf 0xfe1dc39857) (leaf 0xd259d338))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1762b4558a3) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x19e324638c3)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ea3746a895)) (.fork (leaf 0x19a2b44888d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1762dc598a3) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xda19422825) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1da3a472865)) (.fork (leaf 0x1ba2844e88d) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1a233464851)) (.fork (leaf 0x2022043f879) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17e2bc5382f) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1da344668cb)) (.fork (leaf 0xee1d439863) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1a625449883) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x188f0a2ac)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe61ac33863) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x2023846e8d1)) (.fork (leaf 0x1b62744d81b) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1ec3986b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d232463889)) (.fork (leaf 0xfe1bc35867) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1d239454869)) (.fork (leaf 0x1822844e891) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1b235c6a859)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x610a212422843084)) (.fork (leaf 0x1722dc59897) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xd219c32829) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x14227c4d897) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1922a444809) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf21d439835) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1c23746d8cd)) (.fork (leaf 0x13e2644b893) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xea1941a825)) (.fork (leaf 0x1f22e45b839) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 61 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x152874)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xc217c2781f) (leaf 0x20230440841))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1422644b889) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be3446788f)) (.fork (leaf 0xf21dc39857) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1f63cc59873)) (.fork (leaf 0x15e2b4558a3) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ca33462845)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ea35469855)) (.fork (leaf 0x19a2744688b) (leaf 0x129822))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762d459893) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2bf)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xca18c22825) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ba2744d895) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1a233c64851)) (.fork (leaf 0x1021fc3b83f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15e2ac5382f) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1b63346588b)) (.fork (leaf 0x1021c436869) (leaf 0x11e80c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e23bc738af)) (.fork (leaf 0x15a2a4528a3) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1a22c448889) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x19222424809)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(start h 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x185703604)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xd619431843) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1b62744d893) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1be33c4784f)) (.fork (leaf 0x1021e43a859) (leaf 0x124818))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1da2f4588ad) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x10d1c7)) (.fork (leaf 0xe21bc35867) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23a4738a9)) (.fork (leaf 0x14227c48821) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ee35c4b857)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x6704e)) (.fork (leaf 0x1ea2d44a835) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a631c61883)) (.fork (leaf 0x1ce1dc33827) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b635469853)) (.fork (leaf 0x15224444809) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1622bc56891) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x19a3144684d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x120810))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1aa2d44c895) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(prev h 60 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x154878)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1021842e851) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1b22e44c889) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1de33c6584f)) (.fork (leaf 0xee1cc2b837) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1762bc5582b) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ce33c648c7)) (.fork (leaf 0xfa1b435865) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1822844f89d) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ea3544a855)) (.fork (leaf 0x13e2444788b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x2023f460881)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2023045c8a1)) (.fork (leaf 0x1ca1d432825) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1d2394628a5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e234466851)) (.fork (leaf 0x20220438861) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x19a32c6288d)) (.fork (leaf 0x1e61ec39833) (leaf 0x11f80e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1131ef)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x16a2644a893) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x13a2540e815)) (.fork (leaf 0x1822e45b8b5) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x18c7112ae)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe619c31823) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1e639c728e3)) (.fork (leaf 0x1b627c4d88b) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12589a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1622bc5388f) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b234464889)) (.fork (leaf 0xfe1bc3582f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16629451883) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1b235c64859)) (.fork (leaf 0x14224447889) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722dc53897) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1aa334628c3)) (.fork (leaf 0xda1ac3182b) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1de3a473867)) (.fork (leaf 0x1be2844f88f) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1e635c69893)) (.fork (leaf 0x19623445883) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x10ea1b)) (.fork (leaf 0x1e22c456891) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xea1cc2a835) (leaf 0x121892))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1d22a453889) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xde1ac1782b)) (.fork (leaf 0x17a2ec5583b) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x305c19d42eb975e2b6419d42e9867e2eba173ca030c6a19aa172c1d50f261b4c36642e38de6072a170c25f0362094a16fcbab0de21d7216ec1a304ad0b6e1f083dd03990b5e38782be85ab2b5456b82d383122eaa168cb6b165a2b245c742cf80122dc45688b4d172d0b2e49b8c7712750b265268a4f03950b164a38941039d0b0e21384f0858328545108bbe857f1bc452786cc857b2eac3b38c5f0ec10aee28f84e4856f0df41bd81c8856b24e45d742b186ee0dd40e442afa0824142119c2331d5d0ab61198eac855708cc75542a784663aa2152c2331d4d081e1038dc68547081c6e242a1840e370a14fc2071b810a761038dbe8427084c6dc429b842636da14cc2131b690a5e1098db2852b084c6d84217842e366a149c2171b310a4610b8d96851f085c6ca428d842e364a143c00b1b150a161138d388503089c69b427f844e34d213ac2271a6509be10a8d128437086c68142698436340210fc21f19e908a610f8cf284173394114820b19ad099e1148cd284c72ea4456425d974e0b5a0a4cba7029104c65d1813081432e9c050424793d231fc4f6424392ee287c4f342418c822ddc409423f8d561ab45df423b91122a94539423991122a9446242379d8e3b2411ac8ab05aa2eba119cea300023a92117c95912ba2efa116c1851755088e5d386f702910866685808b1a19085e6c781d51b21084e6d686f71b5d08266e48dcb02d305a438a8baa840f36ec0f18dbc840335f46bd8bf31aa5037e06f8d668017002c6bb8d670406002c11282271aee08046948d391a96002c11382151aee08046bc8d5f1ac2354c6a38d37045a3492101cd3d17e234fa100cd671a362f9c68e400b845e081c1138d3b044a34b41118d190436342410c82030412084c10b82010016413c8268c988017002c6534201840232d210bc217197d084e1098ccc8413082466e4203840633b210cc21919f5081e1138225042a086c10f8d4f1aa234fc69c8d291a56347468a8d0319ea08cc105820719aa335c6688cc501ae330a119cce50d0a3382117c227044a08546b18d651aa608ac6a58d391a5608b66898d0b17be3432115cd531a7a2fb469f4229845233040e88cc28453081c66242279a5e075c6984225842a088c68b4215844a089c10a820b040e339c6748ce119aa335c6688cc501aa330a113c21f19ed089610d8d048447088c10f821919f1088e10d8d06843f33bc0018cf0843733f40e98cfe8433080c10a8cea840708241018cda8413084c1048cca8427085c1098cbc842f085c10c904d2096325a10cc00b1949085e1008cb2842b080c1058cd8840708241018cc88413084c1048cba8427084c10a904b2092325210ac00b1945084e1008cb08417080c1038cc6840708241018cb8841308241059049208e324a105c00b194108261008cae840f080c65b8207041241148218c8e8413002c64e4207840232aa101c203040e411c8228c90840f002c64f4203995a08065d38ca880172e8c64d4009801230e400541ff801230dc00541f7801230d400541f1801230cc00541eb801230a400540078012303c0054005800a2f3c00341e3800a2f3400341d7800a2f2c0034003800a2f24003400180022f1c00141d580022f1400141d380022f0c00141d180022f0400141cf97522e945dd41cd974e2e8c5dc41cb974a2ea45db41c997462e9c5da41c7971a002a0dccb67001506ae5af800a832328ec00541879472002a0c1c8c3000d0606460800682ff22fc003417b917a001a0bcc8bb000d05d645c800682e322dc0034165916a001a0afc8b3000d0576458800682b721c4001415990de000a0abc86d00050556435800282a721a4001415190ca000a0a7c85f0015051e3858006828b1c2400341418e0e001a09fc705000d04f6381800682731c0400341378dfe001a097c6fd000d049637d800682471be400341218d96000a08fc6c900050476363800282371b0c00141198d82000a08bc6bf0005045630e80068223186c003410f8c32001a086c617000d042e30a80068213184400341078c1e001a082c60d000d040e2eb80028203175400140fb8ba6000a07ac5cf000d03be2e6800681db172c00340eb8b92001a074c5c7000d039e2e2800681cb170c00340e38b82001a070c5bf000d036e2de800681b3160400140d78af6000a06ac5790005034600385770009033e0038575000902c60038573000902be0038571000902b6003856f000902ae003856d000902a6001856b0001029e00185690001029600185670001027e00185650001025e00185630001024e0018561000102462a78008811f14b4004408389a2002203cc421001101d620e800880e70b94002407185c60012036c2dd000901ae16d800480d30a94000406785460002032c2a10001018e14d800080c30a44004405f851e002202ec15b0009016e0ab8004809b0544002404b81560012023c075000101160388000808701b4002404180ce001201fc065000900f603180048073017c002403380660002018c031000100be0178000805b00b4000402b80560002014c0290001009e0028027000d00960028025000d008e0028023000d00860028021000d007e002801f000d0076002801d000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x3de5d68ac3103e04e438b8125027e232447c8a270c4e182c1a6818f01ee0cb41a8891307ca03dc40f860b175607d40fe81fb031612ec1df83ab088a0f521f2c7d30fb60dbc290879d07b20eaa0c7cbab031e0b4c5fd84c502aa072c08189ee83f307e418e83e501ee09f451383e70d3618a434943e7975a280c5618a27065a0e9c1f38125175a2b0c50183e7027e04e45d68ac3069a18a4464866d078a1f6c080811d0396055425d843709190e9e1d38bac87cf2eb416288c911f10f96015802d06c50f6621b84e487ab309427643cf885a139a1e2cbad11f2250418d830082ab22940aa8a9887830dac5d643bf827e049454c43b597620ed40178019005201045d58a2707510ed61da8bb08777042c0ab41f9975609c40c781f904990ed6014802f008200645d58bad14060ea41d9c629119227bc1d8cc8706450ebe31a8b77119227aa1d4cbaf09820cea00cc2e5003215045d840a18c9a194c05083a88747052c1c88a9886970d2c812438f8696408a1c3caa315422efa172ca31082a2eba00ccbad158600620abc6290cd904f638786f105c903e65b88b9681472d345a18bbe80332ec400c838f01f2182c01d884d0752028c36d81788147000c01d80370c1603e41c7801901460ea409e814b039e042c314866c827b006430580f9027a00a4017804102ae0efc1c341578076006401b860b01f20e3c1d4838903a2000c015802d027a2ebc0518029005e01040ab83a3021618a433643a3839e0e441e083bf07620cf42618a99088a06c427243a189de301c272415782ae0e8c42283a08747182c07c83a90db605e20abc60b01f2028c09e8baf02ae0efc19e8387098618a437a817f0722073c085839e874321641b1439f81421a4a1c4c32d07520e221c8cbad02f6060447a43898e7e1d3439a430b8bc60c2a1c0c81f0e2221141b0824113020cfa0abc60b01462eb40a581cf02161774111836310b20ea40bc86d5039605440ab88f686c70944602824c8447207c313866c82972eb40ae815f11e904f642683888147193c32a83910143310434a401994562ec41d883c1027a006421b84e5180e13ba00cc003175a0ccc1d183b1027a00ec014802f00820efc5d583830056280c0168ac3069a22241c783c10702073c07c860b007e007c00e800f001a0d8c1d5831d04e209f4092813f01420cb405183510032052c111818b098a0e7c54c436380062eb419983a3076204f401d8029005e01041df8bab070600ac501802d15860d34444838f07820e040e780f90c1600fc00f801d001e00340c782d507420d8a1d5cbad103e212c092813f065a0d441cf8a99074f247448988f886c70c441b143a18dee182c40f813f073e2a641a8884106590e7e22284e5180e13ba1c0c5ed09fe0e8209ecbad15860e7c014802f00820efc5d58383175a280c1c780f90c1600fc01d802d00060074006827104fa028419680a306a200640a583810976062c37b8325021a0e9c09e814107521cc21c0cbab007e00ec0168029003e0744007822316a6062c26283810dda0c940a38a9487531934329869287032eb40018021021e0e042ee82c50472073a1c0cb5305922a4c379838103950e9e1a68bad1112073a1cfc029005e01041df8bab070600fc0168037005600ec07c838f0c16007c00e81d1001e00340c782d3097613141d38bad1406207c313866d02162b0c40f86f7175a280c001834d073e073c09f817f114a04e438b81cb02060d821d3c24d03f20d8e1b180a0874b2dcc5a68849172d0e86447839682731cd409c873286a30d445d6439f913e05ec0bfca95191a2a62087c10f02fd0e4e0a0813d0e610e4632786550d2505fe0bf81ce871f0e3c2a08bb0871f2eb401b803b005a00ac1b54389946216c41964387975e12e419e43858c46176a09fc145027e1cc21c1cbaf09820cf21c0c34d11022eb21b5ca03064e0c74186436989fe0c260d484ea82ff2eb4184817f11e90d9e31a88c90cda23e408582c486cb13fc275433596b60cd21b1c223014613340a543618c6a2ddc4f6435f8732304c1cd4309821e0c221accbab09820b4a1a8c909123223e21a7c1a909e10d365d688f718f623d21a5d01f03ee40821a4c8cd130221e443b4333866615045d84347952605c454d412582460494398434594060c8a1a1c8c906450cae2d8832a867f1e943d181ca86732d4c19ac6f50fa10cce01b808b175a00ec016802b14060c14186831c865f2eb44a28abd11f10cb63468c510d1d0cae42286270d1906ae19287d103562d3c5df43298f421e7c0e54327903e189c335431183760932173ca030622207c173418f831e2eaa181cbad11f20c0c0bc43258fb631bc3e943238c520c8651389ea863f2eb447b88f902ea0c6c3ed81171102072a18ec8330362093a17ac2f502f10c6e088813d039d0c663ae8c630ebd0c5e3d082c8862b250c4a28bbe86272d4c56a87d10f421e7c16481cb114a2a4a188c251061f20cc186c66b18a219a216ec83305b90c2e5d681790da61b640e581cf119a21e447b41798e66318c3984115975a045416281cf02f223d2184c179039d0c1e5d7893518f624ca182c81f05cd0c0e09e82c486032eb439888f902820b1217fc88d165e29ba17bcc5905eb2eb436a81cb118e220447b42f393061e8431785da85e32d4c3e842ef9302072a176cbaf05d2)) (q (ReplayFast.packedGroup 6 0xec02081f506162ebc17482ed06762b6411a80f90dd605fc09f8aab15922b2c5d8848f14962a4c17886290cd903e601780fd008200a408b830b05d20bb45d7833b15b200dc01d802b175a280c01681f500060e0c55e8ac915962ec424784bd14960c740e78235140603e450181f505e218a433640f9953a2ab41c4869f0d4203e45df438983ea18a43364383805a00ac0148037007600bc00180fd022e0c2c5d7804105da0cec0fa8bad14060ba411a8ad9063a073c1c886f502fd03e651480f8865b380470b42119c9a0844727431d87760c32185c037007600ac5d68a03005a07d456181790db6056a16fc70f05bd0bd6111827106c50bc634f86a1014509de37682f0822f00a4017804101fa2eac13b8a27022d09de1d48bb083ef17f43eb41ef8de60bd20aacc430d2d045e18d8bac81fb2eb401b80410076000c016802f005200ac0e881f715860b9c07e81790db62eb456182e702f2280c1d782e506d6213413b8baf0826305419e8629063a0e040e781b1022e180c36a81ca822f2eb4561817905ca18a41c0811708260e243e88521071e0eaa07ec02b005a00dc0fb802f008200ec01481d1175607bc1858383175a2eac1b58317175a2b0c50182e702720e4c092834901fa09f41b140fd975a2b0c1738125027e280c1a68881072604e407e860303960474135852106de06c41b240fd85ca0d343ed81b1023a040412681cb01fa05541d3832c87072ebc60a838317610ebe5d68ac305ce05e450183af05ce2eb45618276875f2ebc172836b109a147c2098c15067a18a418e81cf03520e3c1d5cbad158618a41c086d515b2072c07d838907460dbc5d8844509c90e061c08bac871f2ec421b84b90649045e080811703950e060a988cd13dd0de64548ad5060d0c5e18b8bb086cf18245ad81c486932eb4561834d10821c5c1a486031102072a1a4c36f0fb61f4c3ce852106c907163e987d504fa07141264317886e12ec192430b97560b9c5d68ac304ee2ebc60a8383176109de5d68a0302b72eb4464862911f219b434d82c482a72eb40a9815b11ed045608781150cd107de5d68041005e00a40e881f706160c5c42682e50dd21dac13b82e5063509de5d78c1504ee0cf4501862915b21d943878339039623344c089ee8673213430187a106710d1e3b5870f0d9e1cda18bc30b03ee0104001802f005207441728349175e104c60a833d0c522ec425c84c30dea2d4c18b85fd0c060d1c0e74317909a1a4c18b83390d360d9c194434785920d1a1b3c89b039d0d4637787d086930b9418d8bac86671774179432f94060eba185c02917562eb4020802f05ca09dc18d8bae85eb2d4c16482dd952e31dc54d427785ca305418d8383176109ae09283930fb1083e36a86cc83ef2eb401b80410076000c016802f005200ac0e881ef03ea0b745d782f505ca0cbc60a840b08220cf450186290cda2ec4085869f0d42130c258820f157a2b2405180f9177e07dc1b181a304d60ccc127420f975a280c04581f502f20c2c1b181a30dc209ac1278261177a083c13b81da81f3215c07c432b86562ec2199c26117790cbe015802d006e07d401d8bad14060c32195c48d1856124217ac1ef175a074417282f4864b12345d8431d820a042c34941f19ff207c47fd42dd975a0b9418d41f5903e20cc0fa82dc8637280c1d942f594060e020fec10502161a620facc09049d07be01f802d005200ac0f78bad03ea0b945d68a03076507d65018bab04e20b945d683110c4e063c28f836883df2ebc5d581ef17f2062c2608bb083df0d645d841ab885a13ba0c7c379023323244f740f79ec20f8c7b14019975a2b0c0178019008200a40c782e905da08d407b8baf0676182c0e882f501ee046401583330076000c01681d103ea00a400c802f0082063c07b82e9023200dc5d68a03066600ec00181d1103e1c44111884502f207f409c810b039e1b840d581a909fe076c0f7836f09d507d61b181f503ca093c419817903fa1b840ed84fe85eb0edc1e38ad9109a0c5c0d884ff09d50b9e40f831c84ef2eb4285850d147e1b6c0e78391111229da0d5c23503a2004412087a5067e0b241a4418f823200b40158037007603dc5d6818f01ee00ac2d8802d0c1606ac305809d144e0caa0d5c36317c609dc513832c831f2b0c3058bad1406063c1b1885111920c6c5d68a03119223e44a1832f031e0d8c428860b05ce20a44198831049e06cc0d586e9058a043417a87d685cf182c0c7836310a22eb450188c905ce1bd4192431b863a0b9c0d884ff06350c7e1b784e886371bd43e98b5d06070dbc27542f5968e2d3c18a42e7821a0c0a0fecbad140617ac185418f975a280c40f871102720d9a08cc02b005e00dc5d68019140603dc020803b000600b401481d105ce063c0fe885102322eb4561802d0056063c18e803700762eb450180f703a20bd208ccbaf05da0cec56c831d0cd619a4561860b0dea2eb450181790c5e04640e588cd063d046608b81190fb60e8c18d43178dea2d4c19c831715250c4e37a8312861f3cf47a642f58cd618bc17a41fd83ea0c3c12741fb9f3607ac7ce41f9a0360e3a0c7c03700760c145d640f797621504014802f008200645d583a9076a00dc01f803b005a00ac00181d10782182c0fc8bad1586280c40f82230216232447c83c5058a04e407b88050645) (ReplayFast.packedGroup 6 0xa3e0038e9e84eb0aac13a833d1d1d09d60038e9c84d30a9c134833d1d1909a60038e9a84cf099c15080bb1b4a0a62133c2091ba108a6114829f052e0a3c6d142298412373a10cc27506760864134822904ce0e220a1cfef05023fc2093c1d502c6050c093440f800223444528876874b074c2f085da80ef074c03e807686270004189430b8ede0c2a0d5c4fb0355083e0ea820e84fb074c04d807682b7074c13e414d95422a8c0ad814c81f318b407c437986f22eba16fc2df17550e160e9838485e7074c179400980120e92144c855051108e60028238857f075415f42d783aa0b5a0c4c0c303a602641b881af031110363368c490ce510264f48c5513e1101e1278bfd04a504f6527813c8167075c0594405800221da1ffc933175d0ff60ff854a859f289416742a980020aa21fdc8ff17590fe647e8bac85970b2c5d743f5927a2eba1f9c1d5024d0fc60f5842287df078c38643eb83a601da01ac1d1006901be001806e87d312545d843e7891e2ec21f2c49117610f8e0ea86cc87bf23d45d643db91ee2eb21e6c1ff171d0d061a08bae878f0cdc5d743af80122e5a148c1d30bb509fe0048552843f16745d640bb852202ec6c28d7b0d4635f2101cd3d0c8a34fa05dc3af04fe359c101827f1ace0ebc05d821f1ab2350413a833b043209a4114838904ce333c5e98cd08407354c6ab8203043d02ee69e80bb1a7d0f160d1827304b10f0617c82fb03910efe5d58163028608b2111c59904450eee4f38c7d13d90ede6fd87731bf90ed621881c887130e24671427f84fe35ba1a7c34f20290ece1a79012875f09fc6b842198432343a19dc33b1a3d0eae3af8baa874f23e45d641e183ba2fdc0f043a39c9a1f9c727435d838a27a219ece8910aa3a1a17ece5b1c9a303472742879e3a252478f428189862b5c5d7426f858a0bf40e7418d831a2eaa0e1c59111ed07060e181c1039108ae304868c823b2eac37a811c844f0cf45d7422583a2161a10bc6ed0fc21f5210ac96d12d2072a109c3df07b62ef2103cf1d06ba3c7a06fc9eb1902279a005c3a3074e081c109821b1b56085c140826f0016085411282271b1635ec6c68d3d0456037c69f8d7d0c96343206fcd131a56037c69f8d7d0cee347206fcd391a4a34dc6a68d5f01be35ca137c26f1a8e0a1c1008d5a85030a1c10082811abe35d40058d8c874f08246ea43a39bae379a149c2091ba5086e14983a304fe35d410d82811ac10e8e6c4827f1ade359c6c38d7d17ea35ea13fc21b1aba356c115821f8416350a10dc20b04de3522105c27f07460e9c10d821f0712082a1d3c2191a210e8e19d8d2087130e2466f85b519c10e265d7838919c216cc66f43899756338402c8cde800f3a540038e9687073b540028ed686ff3b8c0e28ee486d73e3c1728f9086cf3f945638fe6869f4044280900e869340c40ff9032850b40e4004903a850309bc6a6828506760894694426f85020d2410c826e86930cec69243478dea20fc3ec433b9a36182c68e43319e2e3ca47958f1d1e3e3c446108f068313020403b4185975a233c501858f11ed01365d58185009a062218ecbad0b32280c1a64313859a0be4154430b8b261cea17ec88711fd0bd63f187e105890bc62f587b085df17f434781110fad0b9e5398c7514e90b66348818f05ab1a740e7427d834e01da135c0bd017e072212ec443088207220fecbaf05ca0d020fac95712c2073a0e2cbb111aa0bf45d7418f8d22041c346418b89f610b4278415b8d6e1ae45df414d954e2a8c5508aa5039e1ac43598bbe82933f345548fce823f27bc62b89f0823b1d745d541179762125460f848e8203285c5128bbe81fb147c1a740f98bca19aa036c77f0ef62efa01fc77d0f062efa01dcbab175e0ea42608359066e0614036804d039900de4c182ee805f1e643cb802d919a072a00ccbb100321502014c981005100ae5d68153005323344f4401b8c5e260c4f44019975a00dc020803b000600b40178029005603f407c8ac305ce00640bc801b02f21b6c08b401b975e0ba4176833b15b208d436d8bad14060b9c0fa8ac3039e1bd41c883a3152a06c427f81fd05e10066017802d17560c5c5d5802f005203f4020830b175600ac017802d006e00ec5d68029003203f407c82e71586280c01f8021003e0744008800f144e045c092813f02022b5c16a8c7703160c945d88bf9029211140a68a9702b6006c5ae8b5b05b20f34464825d122a23e2080cbad15860b9c1b58117024a280c1a6888102720e4c5138bab02022eb45018a2705ea31440c7851f06d104061a4836702b618a4336810104fa312c33e82d3038a2d741e6833111560c1a080c393024a040409c811d023e09ac1df8b5d046a0f32185c3a917610bc65ae84ec83fb11145d841f58d3618a433641018396040407d87da82b70dfc3148118822f2eb4501815a81f300a407e802f006e2eb450180410076000c0e8800d022e213407c82ed158616c41a688891102289c31481fd039e0d1c36d81cb02f2180c0fa86530d3107f634d81fd0ce10bae16288f883eb180c17940f9822e03f4020802f005203e456a82ea81f3074407c8117005203f419c82c90dea2d4c4268041000600bc0078a93153608d40b882e9062622942fe81cb0652073c36782d682ff0cec5d740f9822e00ac01480fd005e00dc5d68a03005a))) (q (q (ReplayFast.packedGroup 6 0x16ac171452f8c76180c34b42b98a5e0ae40e643d785ca288c1eb455d90f2226c202417182e22a6a060c0c113d1035e31d863f0395035606b80d50d19038634980e10d19133e34e8595099e311c336455b839e169416c45598d3617f434943858c060e122abc82b0b320c322aac16704f20d8a2a9cac30dbe05e20bac3a702ea0f6a2a8ca1317590c6618c8baa87572eac3b586eb075505c60b88a9289e7143c27984f08a9f1a9c3528bbe84df2eb4162826e8a133cdc7a58f590a1115365d682c5039e22241fd454b96a614822a4c3530399151e24d8bbc8a1b09c4286453d8ed6073a29dc87b0809067e6fd819f1bf914de72687f11c9d14d61db8deb04d108a67a28f551ecd07de16282f503ed082e30187d08403082c10082288a673bec78845319bf61de46fe452f810a0f841af43ed9ec20fb47b1452d8fea073a295c267053514a67128e2c8a4f13f427845259c9a1fd4727412f8fae04bc3e841af835a06bc0e445239d62223c75945158d9e0f8a284c44f08ce114c7bd8455055614221fcc7df0a2909be0e7826f110e30fc1fc45218fc2126228cc3e3039514563f28bbe8a273d647b5451184f214360b3824c862309cc18840e98e6603a439c450988ba3ebc26f85039f7213e67e28fd289eb059c5d544df87120dac1a5842104ce07e414d44d98fc6073a26bc70f0e26072a26ace2d1c8112ee5d884bb09790de62d8837889a716440e54147975a16541d384af01de311c3384137828e04dc3ec44d1911a03ae1ed80eb07f5133e2ca869d0ce1133634d85ff0d25132e0d884c989fe139a25bc4b71761131e5d6859915860f6a262c6050521130e50685990be220ac33544bd9762059c19244b782ce130419244b58dea18245ad87d08963207c24a44af81de03ac33644ad8d3617ac337447d88e211f2253c819094b122440944a3910a103a073ca7508e2039c250c0ed0e6112760e584910449126637687d8892f182c04c868c892b1c4440942b985720f741ce446b858a1fbc23544938a3e0da2248c71d0e36072a247c83710920e1a246c18f0d2203bc238448b84e20962244c7190e2e072a243c5910449121608481110d25120e38b820e890317b434d866e88ff073c162889f07e911f653b8a7511121b740e7447b94ea05ec537447993ee28041c344779482290c0e5447591021012137c26f175911ce2fe87e3085f1f6c63087d68333290421741938326066416d4471954a2a9c0e7442f9106103a1dac42f07690aa627f81b709d5056e15982a8813702241ca407d813601f40ad446f948e29240e5446b862a1fa41624469940a2eb2233c0f71ed50b464ab8bac83ff28040ff882d05a10a9e7d58f87054d11967b28f74883f3d0c7ab441d9e863d4a20dcf211e69106677b8f0c867b3bdc78942a5854a0cf220bce531ccd10567298e6c87070a7471e437f9c5238f21b3ce291c850a5614a8e16852f376c6fa42699bb637ba11bc00707063c8a003c00706fe3c3a003c23704d20a5c0038eb8846f08dc77c426986ce09a420f8e7e86cf0d3c20e8e68869f0d2420d8e5486930a7420c8e3e853b0a7420b8e2a853b0a5420a8e18852b082414e8e028413082414a8df084130a341048ddc83df029404b81ee8667074c2fc833285472dfc44a41358a5604d2145c5470515082e10582a28453082c6b5822906ce360a146c20b051a0d246b641f183e20d3a211c1f108450e261c4842288c73f247ec44619f963f5a22ecfc91fad11667d88fbe88ab3ec47de44539efe0ab2227cf5f1ee111367af8f6e88973d747b744499e7a3d3a223cf3f1e99111678c8f2c887f3c6c796443d9e363cba21dc2a11e0508ce7398232887339d4119442b9c96397a214ce491cbd109e7258e608017002c70742a39ad60a32105c2a304163512151cd411ab10a1681482848537409c1424293a05240b2133d027205902ee05d8df6801702ec0058df88437099c6ef40bb884e0a4c151829b0176086c6d4442784ce3792212c2671bc10a168158284869740741a5434fa01a0d3a211d00b069d0ece80483b28843401c1d941f19fc607c21c4cfe103e10dae7ef838886773f7419d42ad9f1a0ab2155cf8b055507ee7c481fb06d63e520fdc1fb1f410e0e785837f846e3bd2150cec305410a7e75f829e85333aec14c433d9d6e0a5a11bc007067a0dfc75a82371d950dfe1c18ed8867b0dfc77342339d0a08ca147ce83051d09d67408274854b39f41344007883e0a940038e7b067a3a2a003c0071d31107e732841d9ca2106e71d84199c4e105e70a84159bfe0a766f6829584123762146cd81045108261b38209053a0a546d08d7f051908261048dcc86cf35a41a4cd411aa908666688218855f333c10c4285855e0a141a49036850b0a1481f42af855e0d9c1a4903486cf0a1481e41f183e23fdc1b38fec83e307c4800438987123fd41b38fea871307c47ff433b86763fcc1b38fe8867707c47fe42ad855a0dac7cc42ad83f63e92155c2ab06d63e5a155c1fb1f450a9e153836b1f250a9e0fd8f9e85430a8415382371da50a9e1c18ee085430dfc777429f853e0a8411b8ed085430e0c76f429f86fe3bb214cc299053e08dc767429f87063b7214cc37f1dd50a5e14b8299046e3b3214cc3831db50a5e1bf8ee8846708cc14b833d1d250a5e0038ea0851f0ab4147833d1d21) (ReplayFast.packedGroup 6 0xaac281842486633c5c19846738c4e206c4094099836e0df404c80768a53396c17e83a30a5119be28581d88ccf15e45f5850c8ccb37ec3c08dfc8cc72b145d646619526322454a465f93f6232408f465d82923f422a4cf1d1e3e081c2a4465b81ae072c46789ee85831db43b882c08cb300140e741db83be076c419808b0cd5195e419885504a911be04b80a50e1e1b54377846e8cab2ddc2df45e996ee17a208cca1f02310d065d7834117ae089a2bbcf1d03ea3c7a240c57718761202291ce79106639da05dc5230176194c6f940bb81763822329cdfb1bfa37ac6018de88a333ccc1b98f3088df11bc28c46518dbe2234327ca6d191229ba326c0ed039d192e42a884106c5132615884c88c7b29c46398a748c7318e431e81ca8867070421983f2875f2d641d7411d975616c408e448b8346122a323c85504e21f5a31fc627102518ee12f826b049d18de3b586db0e7117b604481d88b872eb444084c6823b2eac426811c8aef17b434d8670833b2cbc238857b0b861b6c2bb4195832a067416d461b849e2fbc12a442b89fa13b2213c42b084e39347278e45181a38e22c9cb3114dd123e336810b0cd5123612f81b104b111ae5d58ad505bd116622c8545176111665bb824e860f2ebc23982cb058a11ac37687d915162a241834455891e1232156c2ad08b10a66156845484eb09d414c45238176382a22cc59308b10a862c98fba853f0a7c29182a11e0911fe14f8f0085db0a7c77f42e985da0ba219bc47f175d010e16e8baf15362a5c56c8235066d00ee021803a88a702b430d43b5814e114a0adc3c103920ed40ad409b8a16026a2b1c7130ac50b6605682d88947290425144c592f213120ccc969033118c62a1850115f213aa316c5c9174a224a14bc2af052d0bce2f2860705e518962a28bb08c47097427346218a82139a30fc6350c3b20fc3cd84b085573dec155461b88e21b745384619954a228454b45158dc6145230bc1b1086b097c0ee4433886610d40e44615818603140e445b3911a131a1a7c34f08a9016602c85b3175516767b381fb8b3a3ddc0fd45f78bee0d720d0cdfb034237f229ec76f0a79184e3cc87970395039607281ce88cb2ebc1438bac86b73c746108f1e86af0d5c1ad8bbc854f119415345b98b7200b6467802c8c23015c5d544ed89ce309c27645d39756059c2e9460f944e1a32306c6371a7e08046b3857f0172354c14645ef8c5e178c3c485ee8bf72c2c58984088097076402581de8aeb38e41d18e411cad15c62cc85748a07164c2814331866215c22fbc9fb175917d627f84f08be725d44bc81ca8bdf25e430382908bd319041664547893e151a17ece5d05fa38e472045e186de147c0c545df84aa2fac126436d947e11c454d42cd92ee288c1dd417f975e089c60a817e82b70b341b6815a8bbb20ac2ec45af8b5e1636389858d0449176e29b8525039d176650185990cd9175e061809907d517562c98fb88ba7130411645d1903a2afc1e645cf8112172a2e6c6490c8e072a2e5c46913f60e621e9c6e114d90f461e98c1507a117264478bac873b0e745ee839686ab01c41aa81cc8b8f21043e845c5953a317c54b45b7975616dc021cbaf1756013c260817f00860d622e1cb2f147e1702174c17f05d20a0411a8a928b8329c462c8a768b7f1e6c5a98b228b7b04b40ec4405914e10122ddc247175d16e631a8a0313d116de02b803a8107233423a407980f2020c5de43058b320c12262c63b09890aee0dd82ba85ab1a6c16a45b58d22312c34a45ad9192280c4f5405b83b2016c0ee45a195862eb21e7c4fb079d016602c85b5175d0aa62d08443055209722d0c4ff09da13bc0da82b085530ac4154456b8806047c4648bac8aa30dbc284c4ff0729137e513864113cd114e23784748287050c2a8856b1e563ce47928508884b050c26f434f8aa2114a153c56b0aa20a9a19dc143067507ee2a881fa855f0abc21242a58a460a9214cc523053108661578219069e39b214fc523053d10ee291843a84370abc10d40bb855e02ea003c2af0a4608640034383855e08641c14349855e08641a4423784320abc29182371e69167e10c82af069e399a14ac2af04320a52104c2af04320822146c2af04320a32100c2af0432080214ec2af04320a74721438982860e220f8c14303e1108e0a1842286d7050c1b544598ad6116222ac56b08a90aae2a882aa855b15447c082ac8b3b15ac7d645938ad63eba2c7c63b1306279a2c3c16d02de072216cc0af0b460b62185c30b0b261dbc2c3458b839e11c444f8a988b131cec2c3cc590e6905ae5d884c102d60c921ffcbaf0b622b541ff45859c9a0884727458384be101a184c51f061116065a986f50fb115fe6be86a31af508a67a080f7045115f62388a3f05b915ee51f847114e915e60b3827104a915de44581ce8aeb20ac399455f9f9a157c7e7457384320abc104832d052a0edc6f545719e123cac2b7cf110adb3bc477d4569869610840fc8568841721043cc820a8acf1f8c2fe87d480170abc6eb8567001515ae7d38a451f510abe6ce86e11b3d050e0a18bb0843308642cd82ae8a47148c5d645519f0a15447c14569a05e0a122b3c21b0175159631d86030521158e31f85a9090d15865898b051525012602480190069157e55b8ab5039d0fde1fb840117790bbe2fe82ef0fa2)) (q (ReplayFast.packedGroup 6 0x14d42f34789908208aa3a4c54101721d223c3c3c1078d0d06035807106811dfe260816b064a058c0e4474982ce09e4246466d9cae0a3a10ec7f10cb208722cfcb5b0b3d0fb6176874882873c5421e830f1df6080c78883ed0a92050a2cac5950d3a19b23bec8330cd90a061408bb08eef3ca422447039aa6359c381857f0ee3105c1d180b2870702cc1c187708ee70a1c77947718746105a09bc7d1026e1f623b6cbaf1e0e0a1c37e4137821204da0b8c54903ae15da09bca9b02e204dc0e7476b835e18ea2edc5b10c1d0a4e2ed80030dc90a161498284856f147c15b84f08ecf180c3464379975e28b41bc4765874610523b1c5b1031d09d60568274866f2ebc16283370b4a0b2a3b0c36f0995078e0f18576875f2dd451483ae810711dc04181ca81d703ac2ed475f891e073a3aec4ff01fb0dbc07e47599dfa10ec77847578c8a1d5a37cc6290df11d5e51389ee8eab06c41b246d18f0a08dc3d845698da20f8a14dcb510ad1099e133829a8d831b04307436586de0d923a8ca230d2915d62ba87048e9f1b440e7474d985e139a3a5c20104d11d2678a87479e521b323a1c5db08291c3e27f808903b91b2e778843a8cab28fc32a46c79c4a38b41b386c688df3d6c7b5443b867a1c541d982871e1210620f8cfd103e102ce7128349082e1b240594433802e004c219443981521e7c237429f88720a7a1a5c439087508ce119843a85270d2c14942678696099a224c6cb08911b3e3658f4a8d9b1b2c7a440bb81761b3a147ce71051d179e70386cc88a702c422943b5813e0ed2295c96d0bcd02d62f1852a813302d404c45158e1e1452241c79714861bcc24141318dc204c2131c23504c50cd63cc8607107e0cd22e3c5a30d21167e37982a58c12171a059c59f0549021e04380b28e831e14409473f9cae105234bc6e103b109d605786968433086413a473b8de61e1c3ea46958c122d6c2ac869301c211c434a8a9d0dda228416a473981b2072a397c4fb09d91cb619683668a333f0c7e98fd106770dac19d85188daf18141cf43b39e4e1b5a0fcc3a31cad07c60f8833b06960ecc14981f905091cae2398521039d1ca6625821683c7078c2a4472785423f12392c1bb06051c8e45283fe8e4316942da471f9e221c52363c6c70422395a38ece6f051d1c2e70286cc89ef13dc278431f89fe0c7a2f3c5e70e151c5679286d68bf317e41d24713847e11c2386c9fb08111c2e3c48564870b1e641c24709865a38ba35ac32d06fd106e35a841a86a73c741a98f1e8e0f1b9400285da8d8f38bc36340418baa401402046c79c7215d472086c68e0b39ac13a47039aa6359c2bf838280833f147e9836b008113e622e85d509f21092380c595074d1bfe7a38f5501ee3d9a112c639039616ac11243c58172097c1e246fd8832106a374c7870f12072a02fc24d00be093a235cbab0b6211aa29dc89b0a75156e374855a8df71bbc1f1425b84da096c12a440d85aa103237cca2713dd156e37c855a8347068c2bc451983e20ecc28c46f9815e033c371455b8ab2156a374c0ad01621b8a1c2c5e507091b96726821d1c9d1a5e16a82d90b46313434b46e388e22a7416e889f0dda073a36ec6ed05b919760eb81ce8ae71bcc10742b5856a073a295c789070914661a581f90a5510867e08fc30cb90cc621081f885fb18a451189ee8407146417e83308287146417e8142836706cc1018572884b0bf4212441b8a32106a10cc20303660862224c51908910c3e28c830e8707080c0d983828693080c0d983488b3f080c0d9859e852b080c0d982948413080c104420184060802196c1b306590a760d982030539002e0d9800b1c4238da1a5c2fd069507e617e81f88daf146479b46cf83663872366c1b31c351b2e28c8f38856b2ebc44f833718860ad20aac1550d2515a64548a9c89b3189c16a867487e31bac5538694846f1f8426c400783661464101800708360d6c11b404185fa108c2b4403d808200f41f846c9842238e2363ce591c4a0dfa362c1b30406375c14a44a78d12129a20ac41504e91b0e513865e882304b4337427f882209fa360c6030d750d6e783835b1e110bf680b8b5d2031065672382fc8327064c0ca8212892312444228812843b088410e81cc8d7f06c421541b39c2206cc70942d19e3a0b4478f46bd8baa3f1235dc8d111a6072a35cc2db072d1ade5528a768d6b106420bc417054918ce3198a03119e27aa2d7c63311a616ba359caa50b81060e0af81810b8905960b281830b891ac60a585c48d5f198c1f24127825a049a356c8c9038a12dc5d7428d84060a320bdc15d02f61712181c51f06051aae1768f148d4f25ec1e743698a3e0dbc27f84e918620da2352c6a50b8a057435381b117621aac27e85c08d571504276842d0b811aa6216842a8d4f226c194856317590a362bf828c8d4b02bc06784708ac7233c2b146998c1226c2245c16709151a5654c8c79153512d642684b48d1f09d472b8e6a8a471fa41f7405d80ba0732114c22903f509d62918274854b148c152428f8a460a3a21cc523087108ce2918232800f148c00342378a4608da345c8c917591a1e0d8825f0c351a162a08666805f233c017467d975a198c2cc81748cef27ac281cc8713dd0c6e513831a888f28342cc866a86633bec78b8331087a3ce42238f4908963d641a78f6b08ba) (q (ReplayFast.packedGroup 6 0x2ec4122864314060d0c5bb836f079d0d0e2538711175612dc1a18bae894f2eb450185990056206439981390eca16ec2f187a9053a129c3cc45bb975a280c2cc88190cea136434d81750b761a2c3c78baf064e12dc5d54147975a280c2cc88190bb20c1424785e30b7623340158175028e203c0a945bb975a280c2cc88190a06122436c86d30e6a00b4326450b8492092c5d683e7048a190c118850b07ba16ec0ec432191920c822ddc6e1103e166450185bb0e661c5c38c8037085516ee37085f10e662eac40784b70b751b162cc873289331fc424c4691811210440ad45db9bd6354c2bf86c48573211432085da81e713ec15c4085810a03ca077c18f0d2203bc0e744d789ae1bea3d0cc650e611e6606b8793805a27aa161c51b05850f6628d83d882131f6408487d08f1b1904513818e8be31b840bc434d869a2eb21d2c4c3105617c462883a48edf16642a94487812600b424345b79756168c3b782bc872b2ec41e084b6819316dc5d740c78192031c1ca42b5975e11cc29081f705691dfe5d883c1064919763048a231082190434943fd8a6219740cb426584ca0ff23b6c66305020fa23a6cb5d16aa0f523a0c5f308091ae60e782370fe206c438743eb80b61ae2046c0890cd101ee03d808d07d5103e561840e8e7b12cc25f8bbc889f251c16544259e8a3d6c227834f08ba1cf4212471b90aa182434646bf8dee1bd42e944878e32121a043c095010d03363a684ea8197032c06683948cc310b42a086be8b532d7428d86608a071224399416b97620bec0b541bf805e2ec2004cad1145e00220dec1bd037e0f02271c599103e19d226dca45085a138c26d8b2f111a06945618a6f01121b8412f81d8893b072c2d4849c831715040c544a98176375c10d438d975a2b14254438b871a0e2a14ec02d05390a56281821883f30a540fc4207840e2eba0dbc77f1761068e40f81a2833f06dc0cf445594821152202ca410809005e00b8bb085070a0c5d543278c4e0c9a095c00f02550f561ea84e48acb07143a042bf8e360afa218c9830ac90c4e1bd8312824f10c4093421d8fea087218ac021003a065a011c0270046065a080cbaf062a04041654739947e2cc423e46cb8d962eb231bc81f0c6d0f365608b290799063607081ce80bb063401c805c8d2f2b0c11d85d9044e0b521e6c83107990e2e2e4838b0d2e29ba0d1c8330345046e08d87388ecb1b4c2b84039831a00e411640df8c82289c06f40f387c20e62078c2a501e203cc37b822c8baf01fc2eb475985ca0eea185c81f0e220c2a31bc7110c6d0ebe4208ad1075d1d0611a891b078d1cf67e98fc50baa0aac07b8f6a8d931b5416b43e78cc60f9a361c3c1071d17b612f84ff036217b2334c1b109fe016a202c881080915963d08564827b158c09e81ca8c7f280c26742bf8f460afa2fcc585032d0f76045808906090f5e247853c858f0f7416383d6881f1b7c2c942c98592072c01b840e83030a0425c84c115261bc45d5415f82be060454b431388820c4a2f2ce2d1c8e14a214ec1cb01ae121a0fcc28d055e37cc3858e2f053a07e410c42ff8cc60bfc5d645cd8b322b0c39e459b88e21c4c2d286908a070d243b244759de21db222ac8a508e9067e00682b101020faa0cbcdfb1bfa0edc5d5819f032d111e16d839c881b140c2d643a98a82132a196c8d10b99086614682af1be61c2c134832d0d8e38941a482190d9210520bfc64105cd00be017817f0c8217dc5d6888d1586120c3c643a5941a166433443918bca111a01fca19007d0c9e42284b082a704e40e740b793f600b4204402f805e10b40a94035816e00d2173c8410e81054e2a084b6828b21043cd863e81f30c3c22540178026005c221877e805f00bc5d68627103e2834561888d0b320f7c257848f01f205fc0a28153148a11c417386d50b71054e2a084b6828b189c5d68a0d103e166407c8ac3111a054c1938489028a10341c88a6d0daa01c2017c541175a27ec561888d02fe190425b8a450eb2089c4f486c307760b9422184410c822eb44fd8ac3111a120c017802d03a6180c1d2816704d6097402a80350b360ea21dfc6d5005907d62988665039d05fe0bf81c50b6505fe2d085b313b2277c4f083bf085a120c5228c5709822eb4446802f119200b411385f908aa05fc0fa859907bd1d665d6888d0f310efe5bb8b7b077e1e4c27f84ec877f2dec26084bc840f1c543ac8353040e1b9420b428385060efa3b4c53d0ed11eae2cc87aa8f671dbc39b44d189a22eb2326c1750c9916ce5d68a0d0b662eb2193c98d130e0c9a0d2cb410349194630982a4881b207c20641a595861942093c1a5024d0d365068599069918fe40f863e88672b0c36a8a4905fd065e0cb81cc828b1b6c53681450e79070e5d688cf038504ae095813b08651ec651386bb01bd1eb6511864107751eae36a87328a6b375c29a47a79fb60daa3d2c48303951e7e11d81ce8f3b1f4c63687d4844f1b6c5538a7280e32eb401684c680d701ac03882268227044c037459b83ea166c1ef4799975a2b0c241878d975a32044b68215005a070a22acbad07762dbc2168ac313f6291402c805700aa09740e9878d0daa0b9c238859707be256422a471395422a8c389427f8a2e09fa3cac05900ae1a323c9c1b5036e0f023c6c9fb005a27ba0fec06b00e207f229ac2970e16) (ReplayFast.packedGroup 6 0x2b0c0a582be82b3092c0ac8760830b1c443b44159800a190c5bb861c800b001401c864316ee06145bb8159130605720c2c3bb1759060605f80bd04b905762448144809719941fe404584ba1d72002c36f1762001406280c304ba0ea2002c4a90016183429a8e33084e0dbc5d881811f8240140a38149007201747a88fb3049609143218d6704822ebc00280450b9205441898263115e0a8c0258241175e2ec40178baa80973d0431680f707520da43aa8a03088638e45ae826b1c8a012c2ed8f730a5238943638ef11fb60d2c1bf828f05da207c10185950e8501160028bb104822ebc1b781470072092c124815d148a2a2c54682bb022e082c331804482bb1d84221844104d62eb4501822305aa1684113404b90821e142908242808b061423b4005849600145228760800b08c411e82450492051c5d8836f048200e40ae8bab175e226c260824b0b422a940028a730d6e1b8462d85010096076427684eb06121bdc0228b5d041609740e887a4854b2d742904243908215640e7863f175909060c08039049609143218c7704862914120424386de0ea45d842419082156c5ae83648303092c1228bb106de0f6201cc2430c8609141258181148a00e45d88437108a0b6414d84710b8a2d74388881f06ca2c1c120429b908a190c2ac422592da0e1201cc2310c8608f412282490496051c02e8f510302090c14d8bb1088611041358f73007229145d685ad14062324406880f0df20c142cc8ac30b86040c1528224832b206c36f830515861a5c2f18881054a072a0a1cb5d0e5500e65d88fdb175e3c241ae8f41175613046b38201055e02ec29a8e330bb638bc0ca84371f8240140058427029229147d98bad1de2280c1a5881f060a17642d0859501161a6c23880390f5e11f201cce250d8e19a43aa8369051e2d7471c82ed040a0dfc01c8707082a050a1aecbb1175600bc5d740a381462efc5928b22854b280c1828489103e088c36a810b06ba16543cf429b8c862ddc5d683bb0c66120c01b42439762060406280c304b9081652286f708da2a5a0eac51b0be90606122824b048606045d781d517562b541b782048487075412142758dc20f4c6458a7284872eac3218b770c3906065d6824316ee09241258bb104ea0c9451f86430536233c1dd803716a6060214dcbad14062ddc32189ea84eb190c0e28b77140627aa121c24b0ec1081627286f50b5107560ea8bac83bf11c438985c683ab092c35687610c862ddc50189ea831b0aec61383d483072d7437b82050415059642086c0825f169422740f1914205940c1823880bb03c4122824b00ba06340978baf048603c20c6c51b07a905365018118825f0914125805d01e209243218bb109720c945d681d50a360f52078c0f1048a092c02e8a3f07aa309c26541238dea184435f40f182460914125805d0e9a08f4124812f04ea12d4511814d153a22a45d788411756190c34a80f109822ec20a6cbab054a1bdc32182810ae203c43c4412384ea0914125805d0e9a04bc0918643154a0634125805d0246190c05c8bad140605345d68a03154a077a0a6cbab0d5a129c4008b6f16ea05342ec418d908218243eb86091082063213ac24b00ba1d72121c05d0496190c5bb8243038a12ec30e8baa83bf0c2c40f85990ebd063632e8a2302220632097c05d049609143cd84ff09d9048e02e824b02461e6c0ef4123848a048c125805d0e9a04ba0efc36f099504be4208609025d048e0ef8123175a140414d805d049609141b784e68247077c091827505362eb2091c1df00ba051c125824902460fc2215c5990e610a6e50f832e84eb0174125824504e9048e55380b1015a2d4451f857d0536048c3b6857a87e30174122824b0a3e0f520efc1df176109d628e83d483bf2eb45d7805d0496092432181df07e2075419284b904e90fc60ef8baf00ba092c124824507aa14745018275038a0bf44bd84ca86bb1b9c2b44275864a12dc14083f11755077e125805d147e091428f83d483ab280c5bb897706b903560e5802d0e81017602e85e9175901765d882750c8608f41248a4503aa10dc02e824506d1017651188410c1219745ad87890ab21a54070857108e21bdc15287d30416186454b880b0ffa1e5c16a88a70282072c06a85888097012c02e81de857f14f40e786db0b9909d65d880c5018609720eac27517560754122880d096a0da45d8427596ee07565d5842b03aa2ec421b8a450496091432184410c2a21145118275099a0afc2dd8b5d0ea916ee15f86f10152025c5d883690ca10afe3788b51057e18643a7442b975a190c51187ad12f210aa2b8c05905021d6c116450b94ee316c53944a793d632144f4442b94061e4a0a3c147085a2ec2034c069006607220a3cbad048a092c397814706362eba208c5eb039d0d0e24482e795861b7c2b84147849609140a38b770855051e0a38343038a092c12286430e5e280c00d80290911051e253824b048a190c5d8872f028e0d0c5d882f9048a08c413584110c8620641734147828e1e4433986810bb9051e122824b06860be401982490c8608c40a381c9008a19bc08b86e10b32207c56287328823022420844a78686071432184a7049609145bb84fb09d9129e50189ea828f045c5628147060a022c096866e87cf280c35382fc858713ec16143438a1609241258bad07ce))))) (q (q (q (ReplayFast.packedGroup 6 0x2d74371828101b1046e0d8836481b721040728bb1175a01ec1b780da820f0cbc495811a81b7232450187851036166456186df02c2036c0d58b5d0a42041c44489411201046e4648a0316ee006c01482470236204a0b0ca0316ee006c01484a481cb2ec42a08bad00f62324501836f032a124a03dc785176215045d78bb102c221045d684c102ce280c1b7820d01ca0362026c04d00f5050e23e83090286140206cc20d103614242cc8ac30dbe036406d8471037a29cc1848881046e167c1a140e5975a210421680e50a960a92083c237039e10bc2f5810709c506f636f881b148a11dc19285e3038a131c0ba8a510da105865d78bb1175a0dbc50184c102ce058428f81bb0486140440d859915861b7c29485ad01b6104426c41618a3e05840de832a854b0a940d543f5850213041fa45ad815a02c423e40e59762280c260811706562b140e284b10cfa0392178c23705e1167e301842e84e300dc598865480bb09c402e825885e30bc40e7458f8e2a125229acefb0a6916262bf82968ac3012c38445478e121cb2071c1b9177d036e07180db0e6114d62488546884b3d042124139827202a2284c6df0a69091e5bb82470a1224642b0450996ee27ac4f489230ac113be28d843709dd0da60d48368893300c4731448f8ade1262108c2110d1d01be0448508809f013c03742eb88a638942f2427d9df6123a0c5c629059905861b7818a81532eb41d882ea813f2ebc04f80a9006e05845d64257838a27aa0d3c1a704f9094e12b8c0104a515de7a886fe8a9315dc5d644658a9211922b4c77706b611222acc04b0d69151e3a3849906b70d6c788404982de01222a2c629140619da17eca0305f914de0dd83588a6b2b0c362428d851a1c2c2f3865304d1037606e86270d460552280c501166213aa294c8890d65149e396868f06fe148e10884b8809b2eac02b8279009914766eb82008a17375c19f431f8a3606c418f41d7975609e40eb45038b92070a27bc809101a1f42274c22d17611396511879482831b6c0a0873689af146c18f43338a3a06a419944cd90561dba25dc7f107dd12e671c86b4896b2a9c3ba852289632eb42cc8a03074d12a611d81f48403080438585e70ca61d2a0c0c46d030112766eb8296814728fc051435d8fc60d7224ccf2b0d99125679586ce88933cac224447f9e521b3a1e9c47f07a5124623f8f1685db0bb41e9448f85da3c5a147ce59051d0dfe72c8704817702ec7184367817638ca005c0bb001506ce0d98366867f06cc1bf4297836638ba146c28d052d0abe14682ae8403080414b432d8dd20cfa11ec23d0c7905961968164890f1b0c5d842958c7212720fcc1f90529058e5bb861e8253058c094423184622eaa161c36f058511d659e85d088ab09e438d4097812e121a1b8c3710bad081e1038bac82c3231c22a412b82c204aa202c8cd12ea1012236c201055d114e71c83a30481113e2548e25001638c42134419976213cc20c44478a1e13da1a4c3490ee110fe23a8bac887b280c31a84a6833f004c0cf407b80f6073215ec58901b60af2086c6f30fa10416082810d0fad106639e854707d110560d4852682770ac4265411d823a2eaa094c1290276110c1f9411f9446047a1fec36f088d0fc605780ab107e1bd40c243d7817215521d9cb31147e1ce40e78c7308a50ec62cc848e841b1e144208472810f08341f0808686b315042f0424d8c8a18d4126433f83961b4c26b433389fe150421b84f0864f1c541d9835b08310b96044805a853b105c18a86650e0d092e0178baa82b3288c0ac424996b61a62122c7a10e6d08f636a85c1046b22040e5422d886e1504116423180ae0d62116c1b103a9024e04f809315861644281420584ce151414241d586de07520ebcbab00ae174a03bc1af00ed06561d886f883032eac6f483b7057d051e1eb873480d325ec27f806589d630c42744039944e163a00dca03003500c60188b770072190c30e403b867e0c9a018c03104961d8201cc03104961d843cd8bab096e07145d68b771406006c32180290492045c3318005103e12244098489103e1a243d5829c80632ec40a38bad1586120c0188a45048a08c4002824b0c861104221826b060a207c50185991082022c2ca85d9091e11c433f848700721e140ca403986d21d5427f8b5d03ba07643708a730476220416a8613093100ce370823a806300c40198b770c861872019cbab09822ec2018c03103a62ddc241815d130216e45d64031975a00c40348bb1088500c60188bb1030100c640f800505ca280c1248bb116ee00cc0328235047a190c2ca831b005200c45d88442806307240e88031067e00e45a9820508e2075c1998491007500e61168845096100ce00282e5144e00cc12e8bb0806700cc01c43d586de07240e085d687a710f421f835b1e29047656a811c84d30a341344385975a280c464838486bb2eb43f082f506b90e165d685370a4a0b141aec7010a990c4e2cf85f28043009c010844686132224552850a85b31c8c5d742bf9be61c2a15dc6390ece072a151c2150cbd0a6e109839c84c720fc24a415785aa055a121ca45147e0aea120ce451cb508ae234809a84072ebc78382870e3d0566426822a807300c41e34005976200140ac84430882185414d81590882110c00286150c86211416c8039175a280c3888599103e) (ReplayFast.packedGroup 6 0x2ec421683cf07ce0ddc1ba81c5036d081e784837f0a66081a15dcbb10982059c1958c87038a0bf20fbcbb10982059c0fb42919ea23bc45d68f09175e07ec11486fd0902078a020cf4101ee0102137ce250e5a05f2136c3cb077a13aa11ecbb1098210b4148422387920ee4275421f8176050a109c35707bd07fe2cc82230efa09520fbc3c1065504de5d5884d0dea0c642d1813681171724045899d072d07c617e88cd1446166450186290ce2131416a85150cb507ae2ff839e839b01240e640079aa6001a0e0c62f0721001e71286fd004a0074372800683771d1c2478025003a1b9434740078afe001a0d9c5690ad9069604e8bae82ff3f0411e417d8cda148c147415f97562b541d5412b975e0c6c5d64113975a2234561834c81fb13fc2a0843701f903ce5d78a270c522b540d884ff06de0ea40328a4516ba21342ad40ed9fb62ec47da833303663f0407681490a3103b60a4817e81b716bc5d685991586232450181790db60bdc31780a8813b2eac37a8ad50b62213418c40858572144a03fc2ab0d7a11342ce834f1f6a118c7e18fd5043d00f601a8bb102ce15040dd8bad01b6130401e81a50a5627ec216832b02d6045c18382f90cc607042ef885500fe2d4c3c5896b0bf602145d689fb110e14ec1fd81c305860b8c0af408589a21caa03fcbb1175a00f433081a4807b00d45d88541036200f4220844304d6097c203403d806a2ec40b385410362177c42a81bb01da1e2c2398bad01b612dc08b82f90cc600f439c86df147e000c2c985c909fe18ec04e83fc807b2ec40b38541022e09b413d836f067a13ec06984f3057607ac1fb8213010a102c22b839900fe0e5409583f301e60d540be8173007a044a0f5c36f176215040b3833d09f6034c14d40ed806a2ec40b385410362036c26081eb006a2ec40b3854101b606c417c80ed088618ea0f5c017097a110431d40ed86de0ea206dcbad1762150406d81a5085a0c1c01a8bb102ce15040d885df10aa2eb406d8baf037607ac3c5854b08e6289c4fd80ec83d72ec45d680db0cc20692076c0ed04dd036e5d78bad006a2ec40dd854102ce07ac4648a2701da06c42ef885503e22d4c3c580db03ee1caa0f8cbb10a8206c40f841f7850209c20f5cbaf175a00d45d881bb0a82059c0e281b10bbe215417a8b530f16152c23981f7144e03b419b82cb159a16ac16980351762059c2a085df10aa0b3c5d681ff03761e2c5a9826d04f60dbc21684fb01a613cc19e841904260fdc14d81eb06be17241fc808b0fb210c437982c885eb2ec42a081b103e10b4e561873885772ec4216841883e307c4220844304d60aea0f8c36f07522ec20dac6bd1fa60dac226859d069e3ed40da8fc303e10aee01a858285432a8c55081070b350a5e10983f707350a462a084bc85071de4169423f847e073a132cdd70519041e2fe8106848b035c1dd41bb83761a1211ec6bd0292117411e40c985060f04064421f825e087a121cdd7040101062258747069e144c22e82ab008106562258513069e065211ec12f1fa6087e133836b0201080e7838baf088a1dcc17641bd8e8e123c00f82f4836b0a8423041b385423f1a0bfc5d508c105867ad8f6c8017002c21441438016109a097d005071104a680284228203401419840ff81160a42026c0c3009903b60978bae81d308042c4406992ee01a2069c53904c9012617d8048813b06d4094407b80f606ca04bc649012d01ee146829680db2eb4778820280a3165c250403582fe090c5d8842d186229145d68ac302022eb41218bb1085a30c403d8483057621045228ac300da2ec42608243085a291456183090882110c13586df10321e140b3827907aa104c02b805105f603fc01a860b013a087c2178553048a08dc3c082d280db034c320809710822b0c36f8597048a03b42da8a29143206f456186df103203a42cb880f048a03b43bd806d0a5e058459c823c81a706c40694101975e04044648a27037604bc069c36f028613fc1814051888611041ea805102ce0bec0698034848705fc1a1876082ff2ddc40c817f0e32090a1a1c54117610cf624d84b307d1099624f850708020992161c1c105850c1e3568bac85a3227c4a08238858b11a419042b99de22eb45d78f07050e0fb2106c60b0571040656186df175e1e14420820d144e0ebc46481bd00f60b2c1838947128a0b1423e82d116720402197c559082d0bd62b0857484073bec10141bd96de06f20c2c6eb03090b4637684b4857718d45d683051406025c2f18235846a01c20cbc5310cca065a15acf5108ce033c7ac42a59ea203dc22540cf88fe0d6c24a4095812a0f841e8402790820aea012c027004a119200fc0cf01a2152200ec01d003e1192138c3250d5e0cac5228308832f19640cb40d99ee617a406c42479de21b2c19e84948487120c13841fb8aee07ea0deca0108e906ae1b782db07a10656155900509f1058623c8475070d050e10687851082050a08dc715064e0b441a9804b0705041e2a7869280f701ec1168bb081cb2ddc01b89e881b72d4c15a407b8c6a01ea06cd005084901ee03d8541176101ee5d6807b1192280c072878510822ec40b385ab1886169406c8a4508ee180c21782f5046e227c1fa83e9158a0d7206cc07b175a1e14420881b020e046c072807b175a280c3c285a5041a036c4208bb102ce)) (q (ReplayFast.packedGroup 6 0x2eaa021cbad060a18d4501881f1192053409c8103091100ee5ad84830c6a2eb4501881f158616640bc804b066a294c038402b958616640e083bf02f1001e0038baf02263d047788d53055e389405d8dd7051a1794731871d1e0e1aac10f834b05da2eb41438777034a13fc7ed8bb100362b0c2cc8f73140623240ba802b09fe155406180c506de188a015cd670afe0bdc1b7806d019a0f3c7a280f31f6637ac01d802b0692068c298815680773f045d68baf050e1d1c21f841f02c203dc03f40079762006c1b4836f09fe006c066814917620f3c7d984eb16ba139c5228fc1000e20cc7128d531bae0a347168e391c8218a42bf8f731de20abc10f80bb0bca0d2c731871d05da3f6c5d68ac301ee010c6b38209067e3bec248856900aa06542268f51069e288c029817f175637ac1558167005611bc12a86cb1e8e215422a803b12621d4202acef1048e033c20b8385040d014e37a884d0c522b0c2cc8a230c12056407887510d261f4c16a87530281001e1b78bad140618a41d885950abe16641868e390afe13fc7788d53055e389410f80bb1bae0a342f2834b1cc61c741768fdb1762006c06684e709d60f3c5228b5d1f66010c6b38209067e3bec248856900a637ac01586cb048e3f0471c8f73175a2b0c07b844d032a0d3c7a8817f075a0aac045846f063a001c7a34053975a280c31483b10b2a11c456185990d6204aa021c12517562eb450184ff00362b0c2cc84ed06ca08b42098189148a1104221825d16ba145c28783c10b0e185402986f502b6186c02f804302f2036c1308a5f04260ba200dc01b0a822ec2025c81f158616643888146808f2eb450188c9015100ee6b38dd71c4a354c19f8006805738946eb8e39067e0a74059401b808e3ecc7788d53055e389410f80bb1bae0a342f2834b1c5a2eb456185991ee62ec4501804b103e18d45bb85d907623f6c0158083175e3c2400d857f031616543518f510abe021c07e80f7032e078c7e08445033a3d04187803b175637ac260826904de1aac3a38513055606d47aa8f450e2a3c4477d81f91ace09cc0b381890826015c064403b96ee158c01d401b975a280c5bb83cd1586166431a802b103e17641828bb102c61e6c5d584c10b2a1a8434f884102ba074c4c1801b01f61d641b086ad14520974051827700aa055c087856512aa08e2041cbad0b3218d45018b770056207c464813900361222025cbad02a2020c0238ef11aa60abc71280bb1bae0a342f28e630e3a2eb418d8f090d5618a42bf821f06960bb45018bb11ee63ecc561822d0eba03dc1b78a450882110c0938d67009608240d18efb036616542ec83b11e221a8c0ce80871e82065c0f185350e2a11347a2834f08de0aac076859d0452107c7a886fd01420b4a025cbb1024e359c3ae8443088229141b7822d0a3e3bc46a982af1c4a02ec6eb828d0bca398c38e8bad06363c2435586290afe087c1a582ed14063dcc7168bab1bd20edc13485271df606cc78880a1054a02541a7834900960a4415a82ab01d9054618d8bae824f1d7422184410312161c09340a194062b0c2cc818b144625dc5a880f1161e15140f886c9005a074c3028587024e0284095c1570db605e2093c6150621020e0958ef11aa60abc71280bb1bae0a342f28e630e3a2eb47ed831b1e121aac2bf8e2d1c72390410f834b05da2ec40238083175637ac092826905fa001c16482071df606cc0678f4717623dcc7d98bad045a03dc7e0844d08de05241a782ab08ba1af47e9833b1fa23f0c7da859d03f6107c7a0843302a1020e21c8bad0ac600dc5018082824b2eb45018ac30b32059c260805704f215540ad824d018a030c1d8825d0d5a12c40ba84af039e1b6c09f812507260fbc0bc8282808f2ec402384fd175a076c093842d0a820c6c5d7816b056d076e2a081db1bd6011c27e8bad063607a45d781ed16ee0b0a0f6cef1175a0c6c7848d53055e389405d8dd7051a17947168e391c8215fc17e828f0d56087c1a582ed175e0aec7a88d671ee610b42a081491cc61ab417b8007040e16cc77d81b3054a07ec15a8f41055603dc116841d055a3f04153845d0e4e3edc7e984211fb60cea0f4cbad140610b42a08ac30b32059c13c86ad03d2056c12683a702ea29ac25783b10856073c3bc812504622ebc206836f121a241c2d484f083b72ec40ed804683d32eb450186ad07b5076e2168541175a280c35685630b8614dc21c83390395051e078814682b720cc40f861a808f2eac0d2804708722eb45d88a030ac605bc0b6815b03a608d20a8cbad0b660bcc0164047975610e40d284fd175a1664501816306322ec4314842d022e116c0ed815103e607b40f484f105f20d8c0ff86f516a6011c34d869d0efe121c140836c82a32eb42b180371406020e19c80710396054404143198a822ec217ecd531ace142a17cc12d035a0fca17bcd530afe082217ac69d0e410b8e50181568153207c5d685990cd604e405484890dda0e4c07d879c82732eb42cc8138841338946eb828d1c5a01ec10482c8857718a4166862505750b4e6f580b285931a3c2c282c8859f16140cb42c99c4a149c3478525032d0b0e3138a03005213040b3832b038a006c0ae404b8e2a1b2c012801f009602ca003cef1175a3c245d78007062a008c29886650e0e05c420d40079ace3c243818006836f) (ReplayFast.packedGroup 6 0x27ec3ab40559c4a11b405d81810bca37a45d58dd7076e1d2c038400b8016050c1d18e250175014628982ab0d7a015408080e300ae11741a780510add038e13386250509036e2a7823e81870dc406140d9975e289c5d585b105b20ffc44f80d7175e0b2c0af80ee819f150434380990b0d03365d581cf0a7a0af2064c6010fa501f61be807c81071d2c04140c594460912061c587049d00f601e8bab099a2eb205aca270ec502ce27f81b1019901b65d88fc1029201b2054c5970f65028e044829b0a0a0a5a050c96b0e1900965d68ac30602165c2a6401f81ae1ec200ec025003e00741974095948a28fc265408b829e038a043c6bd00a9020e2a3821109720dfa00ec025003a1b9203fcb5d16a60d9203dc45108be139a028c0f700a101b615582ad08ba014c036820480e3151c0be40358c2600d2036c6bd00aa040202fc36f09dd015e7e9812880ab3f4c3d340539fb604ba028c4490899012e1938494808f0cf45d84043853e080a01ac0350395001e00381b080833d4407b8512806b1bbc1074007800e01045d68035099a2eaa020c041000e2eb40218af91616011c0258bb11056166436c853700a5012e0238bb10a6e001c4158bb1008e01040218b0b0a862eb420784cd15861b7c4448bab0a1a18ac50185dd076201440e74047800e010c025804680a718f4561813e808f001c0208043161a02d45d6804700aa014c18d8bae80ab011c5d680070b3220ac02080431616103c46d888902ad014e0e2804100862c2c0038bad047a233c466832d1755011e5d68599000e20ac02380af05c5011e0208543175a001c0238bb1085a010c58680b51616014c5018bac80a7155c2f5831b039e2ebc33e855d022e04f427a4047975a001c2cc882b0082010c5858b0f15f2103c56186df11121cc417880f50961010e02085431762010c216872e8087001c5d68a031056010c0208ac30dbe18a42ee83b10a86063428f836f148a18c407340439762010c02085430d51010e7318ef11aa60abc6eb828d06ce050c119800708a61c741768bad0b3220ac5d880410a863ecc26682e715861b7c5d58deb02d21cc41348fdb1406014c28882791ee618ac06280c309860ec42ee825d1e820144356830f02ea073c0fa87790e1208c42ba82b900da010c7a2834f008e0aac274817e80a713a47318ef11aa60abc6eb828d06ce050c119800708a61c741768bad074a3d0418784cd1bd6359c07485750a6a010c77d86290c7e280c41583b10afe16640208fdb15863ecc71c85431ee60d3c0bf82ab008e3d14036843b02361c0c788853103ea3c2408a82d0809b09ec13f404b8f162d4c394854a808301045d78bad140623241914041975a01041d280068083012c5d68bb10082001c26685411756013431586350a1901365d58b310a82280c0268035175501362bc883306b218fc2568a3f0a520eca025c04106d22ec2020cbad0082133400340418082001c598878b17622eac0b384c10a822eb4314863f147e2d4c5918983009601340e2802d0d5e1bcc2b38738809b2eb40038bb100a62eac020878b16a6012c51f816715860132025c62902ce13042a08a03085a08f435683e904ae20ac02585d90cf2085a026c78b0a82280c314863f08122c1439c83090e56195c2564041800e2ec4029854100aa3f6c17d81c51e8238e46a982af0746002c7788e6304662eac132836705d61c74176830f02ce13045d68a031ee615fc314832106de129c78483cf1ea21aac7d980f707b23f040a48195008214d4012801d0aea13fc311804d1ace127202ac007175a2ec45d584c100a6059c2a0838f04e205247e0823d1f663f6c7a08e391aa60abc1d1800b1de2398c1198deb04ca0d9c175871d05da0c3c5018f730c5218fc19082371e121aac02a8f5101ee01040ca80251bae09a40de40558c52280c2f784a716b6182439d802c80a7001c029863510361e141314053800e2eac01a404b9056133c33e83b1039d011e07b846e808703dc226403b800a122a015c7f10a59006e55386dc800f001c2a08bb0800f001c5d8801b005600ec21b84d680772ec400d8047000e207c5d88bad158610140218baf00962eb45618007080a010c5d78053003600ec1b48bb08077001c01d8bab175a280c40f863507622b0c2cc80550906280c467802d0be6181c02b8bb116b618d413c86bf09ee288c4f64055887a12c40ba880f095e054a029c57f1bae354c6b381491f8218d47ed8bb10036014c1b4803a80a72eac0db8fb306d22ebc2608f411c4a01ec7848ef1055e087c05d828d0bca0d2c71c86091082142c272828f05da1aac1878053093213fc5d7876106ca09b411183c30886067c3c340478d523ecc7a880070c6a2eb45018fdb15863d0427f8365060603dc2768b5d148a011c7128d531bae0a347168e391c82120c5ae81491f822eb4501881f0c6a0ec42ec8f731de20abc10f80bb0bca0d2c561859900aa2eb456185990c6e0c2c37a81cf08e2052c54b40559bd609a402a82ed061e065429a857f00be2eac5ae8bad0d0619ec0eb827902460e0427b81830f31017e6b382fd00bd011e5d788c90b86011a015c81f175a16cc089802b04962eba02fc219059e1cfa02ace251aa60a347168e391c820abc05d85e50cda09bc2ca83150e0d014e7a08f091de22eb40dd820701b1012e2d9802f0056))) (q (q (ReplayFast.packedGroup 6 0x28fc12f808d0e1e02242f6808b16a6035c2a8838b05b61724580800304ea11c42fe87f50fad011e044825f0d22030c5d782b300e2026a01bc00101de13fc2a081b1000e160c05f80bd04ba0dbc278808902ce177c13d825f04b600e457c80371616000407780070bda1b842a081b10b0602fc05e825d04be059c0268a27175e1a4408b82fe806f006c02380d3006e030a00dc0bf017a097407781b106de111c2f686e1011213fc12f81670036045c331864f0b9201bc1ce83eb0196031c200819300f2013a026c96b0a8200040d88007007200ec02689ef13f62eb2026c1b10b0602f40e28017003501260268398807300043a48006806f13f4044870f05660e5c030807500dd0006002822d000e00f412f84ff011217b401b80bf017a00045d64037800a08b45d58339109a28fc37a8007007a17b4370825f09fe02240d8843508722d4c2a080850b6e00dc3fa86b908e22a5c44d81cb0ac62eb201bc84d147e2d4c2c080a116021a94079400197560ce451f86e108722d4c5618563005a00dc0e583b500022204061864f04ea2c0453d813680231b840794005800e00142a0875c800b00140b6816f0882138412e826b0102069a002cbad04be028c0d880670a820f1401c851f0022011402e844304ba09ac002848d0092023438781e5035501762a0875c808b02f403e40118a82005400880448073097c0d8854100720f140518977144601742f480731756177c1278b6b16e22be45858b0f00da0de405f80bd04ba045c33180b30146018c2f640b3839200041bd856301661b8416b81cb0dae181426280e101fe042c2bd841503ce0782059c0a30bd9018e51186e1025a11ec53a8aa715422a8c0ef80db00c5028e01e800680cf10dc2a081a903a9018e51181ea80af2ebc23580f0807f094c2ef816d04d5009e02c80268047207c362400f801e0edc5d5400f9762059c0078a450cca2eb4003825f007a008c3128315007e122c32581b10bda1c3c21684070dc20874406842f158617f4254403f800e2ec400780bf017a0972007cbb1001e008c3128760801f008c5bb80230c4a001c0b3803f001e004431d81b0807f018c059806302ce06b46fd80230c4a001c2ef817307e61b845d6825f049e19141eb808b00ae2b0c5b58b7115f22c2c01f8a7480c7008c31281670146018c1ca8baf06362eb2031c0230c4a04ea02bc0070046189412f8167014637ec06c876b01be05dc0d8824f060e1aa45d680070046189464381f7064a2ebc031806700ae08ac3ab40df800e008c312825f02ce09540d840d9800e008c3128dfb035a0be40b985de8147001c01186250026010a01fcdfb1bfa1e0c3328aa308e200fc083402380460edc5d540a18dea21342fe87d280e700e4166404d80e601ba011cbb106de001c06c8401175a059c0d080ef004601340e288c9175e13042a086ad07ca0cac1c684ab026a0372026cdfd1bf6001c05080d90802100c0cd81a1009a028c2e484c681bb17b42218130809b09ec00380d9175a100c0b3825f0a7e037425f8321175e013206ec6450c82094206cc3150142008c16d80070112035e27f836f073102ce0d6854109fe110c1b784e68143001c1b7816709fe02cc2a08bad09b61ab405040b38a8206c43108441088618ec0178baf004a120c06f81d30d7500fe6fe8dfb145200fa04fc0bd0049005e26081670a82005c19284410c7502160b48711049d010e00680150ed500e63228641049d00960038bb100361d2404e8bae80372ec41168005800e097c0d88005175e289c5d88541013e02140b3802516a6022c00d80b30b560ca406c401b9762150400381b1010a059c5d78a270116001451f8b530036010c04f84710dc615f40e781ef15a22b3437b80d701ba16ac48e85710652072c01b80390c0627bc5b5864702aa061c0a78bbf037203d206ecbaf144e1b0416589411759036617781050861022e42a88410bbd02165d88007036215045d5808500da022a059ca270f1a063c322824e81172ebc5d58ad50b620b7c06c88c9175902165d781690239010e5d78043013901b642a88450bbd010e00381b11762150401d8baf144e0bd201dc6450c82160a012c25f0076199a00cc1d1033206c40b38a270a8218ec3098bad11920a8c06f86f3101e1b541f14005834a00140d88bb102ce15041b784cb0882110c31d8006800b13fc5d8854101fa0dbc3928bb10a8203bc27f81b10c4607442658a4509d62d7405983cf16ea20245b7880d10022ebc51380050c8238946b3846d017614742f281431c720a8400d84d505ba1bcc07b808b1ea2001c2f6808904be1b840ee801913ae27840128a45175e0b7437982151e823ecc7b987bf1c9e19b402180f9010a01b2012c155085e04440124019811207443208a270ad6006430181cb0332128c037401981c210bc06e80190439022e51388a90626182432e8a9d049210bc5668191011503f607e8baf11922eb207ecbaf068a2eb202ec16700ba15e207dc4d3052903d61688bac81e711c429e81cf0dd612ea048c12106a1023e4d487d280c301840478091177903c635d80d881df00f400340ed800e00f404484ff04be016c0d840c3835e16f40e440b98172030a041c201175637a41db808281d3018414440e78176179412085f9057d015e12f88c90142015c22c4071858a2eb202bc8c912d6) (ReplayFast.packedGroup 6 0x13471c8e25001a00446b3846d01ce0d2c07b8f511e82000c7d98f7305da14d407c804100e5003e0038bad000237ac00680111ace028c7128bb1009a38e428e84d500062b0c27f801306de06c40028a4500da1b8411d8293001e375c3a540138a822ec2008cbb1000e00043a48baa801b0024003836f09fe00845d685c915860c74004800706de13fc01085c9011201242348bad1586070c0058483098e00045d5800b17622ebc2608bad038a23340134009976215040058bb10012110c2208a450362001c12f80011756059c00f825910aa00ec0df8007176200045d58baf004a0dbc00c81d30086182c0058bb100022eac3a48baf002a0664307880d101e16ac03881ca801306c4003825f00022eac0058bb102ce007c12c88550076122c0178baf004a289c00681d306fa010c004860b092e2d742d581990061002e0008bab000e2ec42a08012800700dc5d84001975a2ec40008541000e097c0d88011010a094c42a824f02da05bc5618001000e097c0d880a300da1c3c005801b05621b8402e8003148a08ea008c541000e02fc008400380062d6c37a8ac3015203cc01580c880232ec405e825d00dd002e051825f03621c3c5d8801703ce177c01f816d0882006a000c001101e001c5d68ac300da1b840114001800600a45d680350776288400e883f014606c4003871104be002c56184ff01121c3c0ec86e10002120c37a8b5b002200b404b85910126129c39b8815104211e416087450fee023c54a4035975a002c0018649002100a65d88003005206c40344029800e000c04484ff06e62eb40148649119e129c1d685ca80532d740018975003a20fc00585f3006a269c048401d809a2ec2008c48301a9002e5d68003014a029c4bc80c4800300045d84003909a06c40228bb10006189400384ff01120134014805116ba1c4437a8011000618940d8801d176202bc01c800a80232004406806d007a012c084801080a3097c0518039009a00a4387805700de145c06e84410266017c01f828b01d1012e05680ab015e0332022c007000618945d88013009a120c37a836f011213fc5ba8b6f175a2b0c0d8880d006e01b404a803d00fe280c370823b04160d1c032802d0fee1fb42cb822f074d004e12f81b102ce101c00980bf04ba01ba00ecbb1086e000c312851b06de0022001cbb1045a2ec42a0806f014638946eb821b0176050c0018e631de208cc0a48fc1176200dc7d985410362001c7a88f7308861104067863b1ace059c2c3806300aa37a4022827d07a61d2c71c809d1e1214cc07b801d00a1000e5d8800100062ebc0038025001a0df404c820d0085000e0018711107e012c2db800b9762150400381b104be028c026836f0e1e01b403f80950dc201940bd8aa514e62b0c5d640039762001c00187491acd000e5d8836f0dea20fc003800b00ce2b5432085b1000615043a48095016a162a005cf091762028c017804d1c7203dc1b78007011213fc7a0804b1f663dcc005834f09061bd47a88e2504be06c40ec805b008e1b845ae8bad1de2082c56180530ac600b407d84770556220411d8513044e05c403582430e8e1354355866d140603aa005cbb1000e01dc03e8f5100ea3d0407b80f91762028c0268e3906de001c04484ff09061bd40258e2508da002c03d836f1762013427f807880fb1d246b3407b9e122eb4561825f0ac606c402d804716ba3bc4105802d01f611dc440822702e201ac1a5844480f3120c37a8ad50c8216c40d8804716ba16a410588a5123616340e5407786de2ec4026804b000e028c04484ff0e221bd441f8bb104be16dc0d881d90e1e011c3708bad16ba2b0c2b1820b08ee08ec032c06501e501d62418bad0ac6085411280b6809700dc5d8401d9c4a163c00e804a80d711b405d82430bc9019e56a806680af13fc1724027868201ac0fe80268063072c309810c803f00c404f4015800e097c0d88541004a027c00a81d300ae2ebc01281d30332120c00f405785c2101c42a80cf00ad01ce155829900a73f047d9814900a5003e39f800f0d69014e22e808700a5017e12f80b8808702f400a80768027004c021405380be014a000c43700020c7a01ac711006901c6521857280df00043b0403d807a10d2036c03d0bd9019e2d383f080cb00ac05040639bae020a02fc05f01c50186077844e807b00f4003405f80020402028c00100a10176000807a80a70004029404f8002017a026c00106d1011e000806480730004354403780021982014c00106c9006e00084c8802f0004154400980020e82002c00109cd000e05880d1030900065d880070002000c5bb814480032eb4501800101de13fc0448617000600245d78031000a1e6c4208b7706de03b45d6864116a61504014871709121c640e989830c0603944f687d70d5a088426e825d058e0732004c003002e2ddc004898313020572004c001000a00e40018b530f362104513801b16ee059c2a089ed09be071418b8009147e16fc0e382a103de05942d2891d0dc5006e2fe84850fad005e3208003800215040d88007007600dc001896b009a289c5d785f7002d000e01b800101de001c1b781b109fe15042c180bf017a09740b385df04f600e401d825b008e000c2348bad0d5a030457f801a8007000407781b1000e150401d8583017e02f427f836f006e011c0b380050b42)) (q (ReplayFast.packedGroup 2 0x45d58baf09822eb400383c70b9e071408f400580060eb4004836f09fe2eb40038ac30b9e140c1ce4003801a028c27f8bb1000600046f58e25000e01341b78e39175a00446b3846d0a3a039c26a8013158606c40028a45001e19b4149803300d9003e0078bb10012028c27f8013009e00040308ef11bd6) (q (ReplayFast.packedGroup 1 0xdbc24183c9075a0f0c00285f3001200345d6400f8362011a006c36f000613fc00583dd0b960462004c00b0c82000c511860910821a3402c84ff1762) (ReplayFast.packedGroup 0 0x117622eac0018749000d000e1b78bb109fe003c001800b0c82))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a00800000000802000a00000000008000004a010000820100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a00800000000802000a00000000008000004a010000820100000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a00800000000802000a00000000008000004a010000820100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 59, 76, 85, 87, 90, 115, 157, 159, 173, 183, 219, 229, 231, 234] 0x4a00800000000802000a00000000008000004a010000820100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j10.mp hpred)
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
