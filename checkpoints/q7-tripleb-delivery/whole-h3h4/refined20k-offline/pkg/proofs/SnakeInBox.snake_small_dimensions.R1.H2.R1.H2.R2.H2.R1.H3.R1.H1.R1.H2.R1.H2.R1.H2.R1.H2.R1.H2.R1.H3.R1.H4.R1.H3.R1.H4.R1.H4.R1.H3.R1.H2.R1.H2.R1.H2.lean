import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d232462889)) (.fork (leaf 0x1ce19c31827) (leaf 0xc4581300))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1da3345686d)) (.fork (leaf 0x15629451883) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba36c6985b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x19222424809)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21d439835) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x13225c4a889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1f636c5d89b)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a233c6388f)) (.fork (leaf 0xda1ac2682d) (leaf 0x123816))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f63cc59873)) (.fork (leaf 0x1722a452889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16228448889) (leaf 0x106605262))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1722dc1c837)) (.fork (leaf 0x1722d454839) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1b235c69897)) (.fork (leaf 0x1021e43b869) (leaf 0x12a824))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x11a804)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da3346588d)) (.fork (leaf 0xf21a432829) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023c4768e9)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19e2bc4788b) (leaf 0x130830))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1822e45b8b5) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3a43c86d0d61a834c61052)) (.fork (leaf 0xf21dc39867) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x101147) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1762744d88b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x1ea3946a8c5)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021c436831) (leaf 0x12589a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1131ab) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ce394718c3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xde1ac33863)) (.fork (leaf 0x1f62ec5983b) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x14624c41803) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x72064)) (.fork (leaf 0x1762dc598a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1f23a4738a9)) (.fork (leaf 0x17e27c4781f) (leaf 0x126645274))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xbcd722e2)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 105 [106, 107, 109, 97, 121, 41] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 3 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19e3346584b)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b634c4d85b)) (.fork (leaf 0x19a2b44e88d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xea1541a815)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e635469893)) (.fork (leaf 0xf21d432855) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023e47b8e9)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea394628a5)) (.fork (leaf 0x1b22844c889) (leaf 0x114621440))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x17e2ec578ab)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1de37c6788f)) (.fork (leaf 0xde1ac2782f) (leaf 0x124818))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15e2b45588b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x116a2b)) (.fork (leaf 0x1a626c49883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xda1ac2684b)) (.fork (leaf 0x1f62f45d83b) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1be35c4b857)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12b826))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x20238460881)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f23a4738e5)) (.fork (leaf 0x17e2844f88f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xb7d68236)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 2 2 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x122814))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1fa3746689d)) (.fork (leaf 0x11518f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xde19c17827)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ea3646a855)) (.fork (leaf 0xee1cc33837) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x110a1f)) (.fork (leaf 0x1822c4578ad) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1de39c71867)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1ea3cc728e3)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1c234467891)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1da2c4568a5) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1111e3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b235464859)) (.fork (leaf 0x1922a444809) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1c22844e899) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xc0d7a2f2)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(bitC h 48 1 2 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 4 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ce1bc33847) (leaf 0xc658523e))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1181ed)) (.fork (leaf 0x15a2a4528a3) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1be36c6985b)) (.fork (leaf 0x19a2b44688b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb215422815) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1722dc53837) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b6354698c3)) (.fork (leaf 0xea1cc32835) (leaf 0x12789e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1d239452865)) (.fork (leaf 0x1422644a889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1de39c578a7)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1a233c4784f)) (.fork (leaf 0xe21bc3582f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1d22e454889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x12e25449883) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xea1942a845)) (.fork (leaf 0x17a2ec5983b) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1be35c69897)) (.fork (leaf 0x102a03) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x2023fc60881)) (.fork (leaf 0x1e22c456891) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1398c2))) (.fork (.fork (leaf 0x10a163) (leaf 0xb5d64234)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(inc h 1 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1da3446688d)) (.fork (leaf 0xde1b435863) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c23746a89d)) (.fork (leaf 0x10d18f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xda19416825)) (.fork (leaf 0x1722dc5a839) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1aa34c4a855)) (.fork (leaf 0xf21dc2b837) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1d239c71867)) (.fork (leaf 0x17627c4d893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1ea3cc6a8d3)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1a233c66851)) (.fork (leaf 0x1e61d439833) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x15a2ac5282d) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e6394718a3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10de14426))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x15224444809) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe615429813) (leaf 0x610a212422843084)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1d239464869)) (.fork (leaf 0x1822844f89d) (leaf 0x128649276))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11d88a)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b633c6588b)) (.fork (leaf 0xd219c32829) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19e27c4888f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xee15c1b817)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e635c698c3)) (.fork (leaf 0xfa1d42a835) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2023e4748b9)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x17627c4e89b) (leaf 0x115623444))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x1ee3cc5b8b3)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x10c16f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1762bc5588b) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2023846c8a1)) (.fork (leaf 0x16a2644a893) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xee1cc2b853)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b235c6a899)) (.fork (leaf 0x2022043c871) (leaf 0xf15db256))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x87)) (.fork (leaf 0x1762d459893) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1be27c4d897) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xb9d6c236)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 2 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xda1ac3284d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1622a453889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x16224447889) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1f22e45b839) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ea35462855)) (.fork (leaf 0xee19c2b837) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1622bc54831) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1422744d88d) (leaf 0x138840))) (.fork (.fork (leaf 0xe619431823) (leaf 0xb1d5c2b6)) (leaf 0x2023045c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1a233464851)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1da2b45282d) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ca38c62865)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1822f45d8b5) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3b03e0700d91ac3504c058)) (.fork (leaf 0x13623c45883) (leaf 0x12e82c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x18620c21803)) (.fork (leaf 0x1722d44a835) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1da394668ad)) (.fork (leaf 0x14227448821) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xc2d7e23c)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 0 4 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 108 [107, 106, 112, 124, 76, 44] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 5 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d234464889)) (.fork (leaf 0x1ce1dc37867) (leaf 0x11f80e))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x10e1ed)) (.fork (leaf 0x1c62ac51883) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x15a2744688b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x13a2340e80d)) (.fork (leaf 0x17e2e45b897) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfa1d439855) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1d2394628a5)) (.fork (leaf 0x1722644b889) (leaf 0x13583a))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17a2ec5689d) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1be3446788f)) (.fork (leaf 0xda1942682d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1e634c59873)) (.fork (leaf 0x1722c454889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1a22c448889) (leaf 0x107607262))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x20230440841)) (.fork (leaf 0x1722d44c839) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1be3646b857)) (.fork (leaf 0x1021e434839) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822c456891) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xb4d62234)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 1 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1da344668c5)) (.fork (leaf 0x1d21a432849) (leaf 0x121892))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19e2bc4780f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x14227c1081f)) (.fork (leaf 0x1722dc5a899) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1141d3)) (.fork (leaf 0xf21dc39837) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1de39c678c7)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e2344678cd)) (.fork (leaf 0x1e61dc3a873) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1622b45582d) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ce39471863)) (.fork (leaf 0x1aa2744c895) (leaf 0x10d613424))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x2023e440879)) (.fork (leaf 0x1762ac4d83b) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1f23646b899)) (.fork (leaf 0x18628c41803) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x79072)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1d239c64869)) (.fork (leaf 0x14227c4e899) (leaf 0x13b846))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xbdd742e6)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(bitC h 40 1 3 (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 3 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b63346588b)) (.fork (leaf 0xf21a433865) (leaf 0x120810))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1de39c678af)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19a2b44680d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xbe15c0f817)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfa1d432855) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x2023e47a8e9)) (.fork (leaf 0x15e2ac4782f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea39452865)) (.fork (leaf 0x13e2744d893) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x1ea3cc5a8b3)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xde19c2782f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1762b45588b) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x2023846f8a1)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1a233c2884f)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021fc3783f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x85)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1d239c728a9)) (.fork (leaf 0x17e2844f81f) (leaf 0x13a844))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xb8d6a236)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 2 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21b43582d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ce2dc53827) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x12223c46889) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1622bc1882f)) (.fork (leaf 0x1f22e45b899) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ba3544a855)) (.fork (leaf 0xfe1dc33857) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1e22c4578ad) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ce38c63867)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xb0d5a2b2)) (leaf 0x2023045f8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1c2344668c9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12681c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1da2f4588ad) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1da39471865)) (.fork (leaf 0x1ae27c4b893) (leaf 0x110619268))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x17a2d44e895)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f23646a859)) (.fork (leaf 0x13623445883) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x12620c09803)) (.fork (leaf 0x1722d452835) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1822844e891) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x11e80c)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 0 2 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b633c668cb)) (.fork (leaf 0x1ce1dc33827) (leaf 0xc758723e))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1e23bc738af)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1be36c4d85b)) (.fork (leaf 0x19a2744888d) (leaf 0x12f82e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xba1540e815)) (.fork (leaf 0x17e2dc53837) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b635469893)) (.fork (leaf 0xea1cc2a835) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1622bc5382f) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ea3b472865)) (.fork (leaf 0x1b22644a889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1622bc568ab)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de33c6588f)) (.fork (leaf 0xde1ac3382f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1a625449883) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xee19c2b847)) (.fork (leaf 0x17a2ec5583b) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ae34c63857)) (.fork (leaf 0x1021f43685d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x2023e478881)) (.fork (leaf 0x1e22c456831) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x14227c4b88f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xb6d66234)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 1 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1da374668c5)) (.fork (leaf 0xda1ac3184b) (leaf 0xced96242))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f63d4798d3)) (.fork (leaf 0x16e2bc538a3) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x11218f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xea1941a825)) (.fork (leaf 0x1822e45b899) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ba3646a855)) (.fork (leaf 0xfe1dc39857) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x10ea1b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1de3a473867)) (.fork (leaf 0x17627c4d88b) (leaf 0x1378be))) (.fork (.fork (leaf 0xce19431823) (leaf 0x1f63cc6d8d3)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e2344678c9)) (.fork (leaf 0x1e61dc39833) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15a2ac4682d) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ae2644b893) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1c23646a859)) (.fork (leaf 0x15226444809) (leaf 0x12d82a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x640a813024043084)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x14227c4e821) (leaf 0x12964b276))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xbfd782ee)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 4 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x19a32c6288d)) (.fork (leaf 0x1d21c434865) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023c4778e9)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x15e27c4788b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e636c698c3)) (.fork (leaf 0x1ea1d432855) (leaf 0x128820))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1fa3ec798db)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1762744d893) (leaf 0x1368bc))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1ba354668c5)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021c437869) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x10f1ab) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16a2744a893) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xda1ac32863)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c23646b8c9)) (.fork (leaf 0x14622c41803) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x5702e)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e23a473869)) (.fork (leaf 0x17e27c4b81f) (leaf 0x125643484))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xbbd702de)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 3 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1da1b435865) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f63cc71873)) (.fork (leaf 0x1d22a453889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c237c6789f)) (.fork (leaf 0x14224446889) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1822e45a899) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ea3544a855)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1e22c457891) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ee39c63867)) (.fork (leaf 0x13a26c4a88d) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xb2d5e2ba)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e234466891)) (.fork (leaf 0xf21d439865) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1da3a472865)) (.fork (leaf 0x111197) (leaf 0x11161b268))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822f45d89d) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f637c6e8db)) (.fork (leaf 0x15626c45883) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1322240c809)) (.fork (leaf 0x1ea2d452895) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1da3945686d)) (.fork (leaf 0x1c22844e821) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xc357f2fc)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 0 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(prev h 5 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b234464889)) (.fork (leaf 0xee1bc33827) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x15629c51883) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f63746d85b)) (.fork (leaf 0x19a2444688b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1d439865) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ea3a472865)) (.fork (leaf 0x1422644b889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x1da394568a5)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de37c688cf)) (.fork (leaf 0xfa1b43282d) (leaf 0x123896))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1e638c69873)) (.fork (leaf 0x1d22a452889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1a228448889) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1f22e45a899) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1b235c69857)) (.fork (leaf 0x1021e43a869) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1622b454831) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xb4561234)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 1 2 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ba344668c5)) (.fork (leaf 0x1d21e434865) (leaf 0x121812))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023c4768b1)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1422741081d)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x10f1d3)) (.fork (leaf 0xf21dc39857) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x109147) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b62744d88b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x1be35c678c7)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c2344678cd)) (.fork (leaf 0xee1d439863) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1161ab) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ce394718a3)) (.fork (leaf 0x16a2744c895) (leaf 0x10d613266))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x2023c440871)) (.fork (leaf 0x1f62ec5589b) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b235c64859)) (.fork (leaf 0x18624c41803) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb615429813) (leaf 0x7506a)) (.fork (leaf 0x1762dc59893) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1f23a473869)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x126e46274))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xbd5732e4)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 3 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b6334658c3)) (.fork (leaf 0xe21a433865) (leaf 0xc8589310))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fe3bc738af)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f636c6585b)) (.fork (leaf 0x19a2744680d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xba15422815) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21d432835) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023e47b8b9)) (.fork (leaf 0x15e2ac5382f) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea39462865)) (.fork (leaf 0x1b22e44c889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1722dc5a8b3)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1de33c4784f)) (.fork (leaf 0xfe1bc3382f) (leaf 0x124898))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1762b4558a3) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2023846f8d9)) (.fork (leaf 0x1a62cc49883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xde1ac2784b)) (.fork (leaf 0x17e2ec5589b) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ee35c63857)) (.fork (leaf 0x1021fc3b83f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x5)) (.fork (leaf 0x16e2d459893) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d239c728c9)) (.fork (leaf 0x14227c4781f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xb8569236)) (leaf 0x19a31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 2 3 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe21b435865) (leaf 0x122894))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ba3344e85d)) (.fork (leaf 0x11718f) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x1622b41882d)) (.fork (leaf 0x1722dc54839) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b23544a855)) (.fork (leaf 0xee1cc2b837) (leaf 0x129822))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1622bc56891) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1ee3cc738e3)) (leaf 0x2023045f8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1a233c48851)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1622b45282d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d2394718c5)) (.fork (leaf 0x16e27c4b893) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1de33c5788f)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23646a899)) (.fork (leaf 0x11e23445883) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x11620c05803)) (.fork (leaf 0x1722d452895) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1422744c821) (leaf 0x13c848))) (.fork (.fork (leaf 0xee1a433827) (leaf 0xc157b2f4)) (leaf 0x1ce33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(prev h 4 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x19e334658c3)) (.fork (leaf 0x1ce1bc33827) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1f637c6d85b)) (.fork (leaf 0x15a2744888d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x7a0d40e815)) (.fork (leaf 0x17e2dc53897) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ea1d439865) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1622bc5582f) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1722644a889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1ee39c5b8a7)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x19e32c6388f)) (.fork (leaf 0xfe1bc35867) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be35c6789f)) (.fork (leaf 0x16625449883) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xbe15c27847)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1be35c69857)) (.fork (leaf 0x104a07) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x2023f478881)) (.fork (leaf 0x1622b448831) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xb6565234)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 1 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1da3446684d)) (.fork (leaf 0xde1b43584b) (leaf 0xce595242))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1c23746689d)) (.fork (leaf 0x11018f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x15a29416825)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xfe1dc39867) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1b627c4d893) (leaf 0x13783e))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1ee3cc6b8d3)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c2344678c9)) (.fork (leaf 0x1e61dc39863) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1da2f4568ab) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e639c718c3)) (.fork (leaf 0x16e2644b893) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1c23646a899)) (.fork (leaf 0x19224444809) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x2402803004003004)) (.fork (leaf 0x1e62dc59893) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1d239454869)) (.fork (leaf 0x1c22844f89d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xbf57723a)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 4 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ba334658c5)) (.fork (leaf 0x1d21a433865) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x114a27)) (.fork (leaf 0x1ca2b452825) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c23746d8cd)) (.fork (leaf 0x19e2bc4888f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x4207c0e81b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e635c69893)) (.fork (leaf 0xea1942a835) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x15e29c4782f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13683c))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x1f63cc5d8b3)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021c43786d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x202384688a1)) (.fork (leaf 0x1aa2644a893) (leaf 0x133836))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x20238440861)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b235c6a859)) (.fork (leaf 0x12622c41803) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xae15429813) (leaf 0x5602c)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1e23a4738a9)) (.fork (leaf 0x13e25c4781f) (leaf 0x125643274))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xba56d236)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 2 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xda1ac3282d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1722a453889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1a224447889) (leaf 0x105603262))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822e45a8a9) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1aa3144a855)) (.fork (leaf 0x1ee1dc33857) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1822c457891) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1de39c53867)) (.fork (leaf 0x1ba2844e89b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xb255d2b8)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c234466891)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1da2f45682d) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1da3a4728a5)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822f45d8ad) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1101d9)) (.fork (leaf 0x15623c45883) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x12222408809)) (.fork (leaf 0x1ea2f45a835) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1da3946686d)) (.fork (leaf 0x1822844e821) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xc357f23c)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 0 5 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 5 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d236464889)) (.fork (leaf 0xde19c23827) (leaf 0x11f88e))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x10f1ed)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x19a2744688b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xda1341680d)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ae35469893)) (.fork (leaf 0xea1cc32855) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1d239462865)) (.fork (leaf 0x1b22644b889) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x17e2dc578a7)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1de3446788f)) (.fork (leaf 0xe21bc35867) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1d22c454889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be36c6789f)) (.fork (leaf 0x340580a012223846010) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xba15426845)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b235c4b857)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023fc78881)) (.fork (leaf 0x1822c456831) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x139842))) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xb5563234)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 1 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1da374688cd)) (.fork (leaf 0x1d21a432829) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16e2bc548a7) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1c23746a8cd)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x7a0d416825)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b235469855)) (.fork (leaf 0xf21dc33857) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d239c718c7)) (.fork (leaf 0x1762744d81b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1a233c668cb)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1a233c66891)) (.fork (leaf 0x1e61d439863) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1da2b4558a5) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1e6394718c3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x2023f44087d)) (.fork (leaf 0x1f62ec5583b) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1b235c4c859)) (.fork (leaf 0x13224444809) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2102202402803004)) (.fork (leaf 0x1762dc59833) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1d239c54869)) (.fork (leaf 0x14227c4e891) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11d80a)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b633c658c3)) (.fork (leaf 0xd219c32849) (leaf 0x120890))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f636c4d85b)) (.fork (leaf 0x19e2444788b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x13e25c0f817)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1d432835) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x109145) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1de2bc5582f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ca31452865)) (.fork (leaf 0x13e2744d88b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x17e2ec5b8b3)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1762bc558a3) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x2023846e8a1)) (.fork (leaf 0x13a2644a893) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xb215c2a853)) (.fork (leaf 0x17e2ec5583b) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x7)) (.fork (leaf 0x1762d4598a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1d239c72869)) (.fork (leaf 0x1be2844f81f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xb956b236)) (leaf 0x1ca31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 2 5 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1b435865) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15229c52889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c237c6d89f)) (.fork (leaf 0x14224447889) (leaf 0x131832))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x720dc1a833)) (.fork (leaf 0x1722dc4c839) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ea35462895)) (.fork (leaf 0xfe1dc33837) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd613425843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622bc56831) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ce38c53867)) (.fork (leaf 0x1422744d895) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xe619431843) (leaf 0xb155b2b4)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e2344668c9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1da2c45682d) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ea394718c5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x110619430))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1ba3544e895)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b23544c859)) (.fork (leaf 0x15623445883) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x14620c11803)) (.fork (leaf 0x1ea2e45a895) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1c22844e891) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x11e88c)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 0 3 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x19e3346588b)) (.fork (leaf 0x1ce19c23827) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1f636c6985b)) (.fork (leaf 0x19a2b44888d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ea1d439835) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x112a23)) (.fork (leaf 0x17e2c45782f) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da39452865)) (.fork (leaf 0x1722844c889) (leaf 0x11462126a))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x17a2ec568ab)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1de33c6388f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1762bc568ab) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1a625c49883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xba16c2684b)) (.fork (leaf 0x1f62f45d89b) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1021f42e83d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x2023c460881)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1be2844f897) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x11b806)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1da3344684d)) (.fork (leaf 0xde1ac3184b) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63d479873)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ba3546689d)) (.fork (leaf 0x11318f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822e45b839) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b235462855)) (.fork (leaf 0xee1cc33857) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd214424809) (leaf 0x10f1fb)) (.fork (leaf 0x1622bc568a9) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1d239c63867)) (.fork (leaf 0x1b627c4d88b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1d239c728e3)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1a233c64851)) (.fork (leaf 0x1e61cc31833) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1da2b45582d) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3c43c8750e41c630851062)) (.fork (leaf 0x16e27c4c897) (leaf 0x134838))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1da3345688d)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23646a8c9)) (.fork (leaf 0x19226444809) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e62ec59893) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1101e9)) (.fork (leaf 0x1822844e899) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xc05792f0)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 113 [114, 117, 121, 97, 81, 49] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 4 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da374668cb)) (.fork (leaf 0xf21a432849) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023c4778d1)) (.fork (leaf 0x1171a5) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19e27c4788b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e636c69893)) (.fork (leaf 0x1ea1d432835) (leaf 0x1288a0))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1b62744d893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x1da394668c5)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021c437831) (leaf 0x12581a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1121ab) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e639c728e3)) (.fork (leaf 0x1aa2744a893) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xea1cc32863)) (.fork (leaf 0x1762cc4d83b) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1c23646b899)) (.fork (leaf 0x18622c41803) (leaf 0x12c828))) (.fork (.fork (leaf 0xb615429843) (leaf 0x5d03a)) (.fork (leaf 0x1e62d459893) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1be27c4b81f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xbc5712e0)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(bitC h 20 1 2 (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 3 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1be344678c7)) (.fork (leaf 0xfa1b43582d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f63cc69873)) (.fork (leaf 0x1622a452889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1a224446889) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xee1cc1b833)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021e43b875) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1622bc48831) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ce31c53867)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xb355f2bc)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1a233448851)) (.fork (leaf 0xf21d439855) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x114197) (leaf 0x11161b434))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be3746d85b)) (.fork (leaf 0x19626c45883) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x15222414809)) (.fork (leaf 0x1ea2d44a835) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14e29451883) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xc3d802fe)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 0 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(prev h 5 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21645d2885c885b2b945278bad149510a64b5896d04f9103e43388610501102656f81d1045d101e2878867106d10161d4847a85f3235c20242f785ee0be413d440591b20a02201c2b704f51006317896d0c0d0bce07e80ff04fd0ba617a82f304f50b7e17182df04f50b9e17482e704f50ffe7ba8f8485fb0bf46e943fd85fa37421fdc2fd1b9d0fe617e8dcc87d30bf46e542a1854233aa1edc2a119d10f661508ce687970a8467243c98542338a152c2a519b90f1e1528cda874b0a9466c43a3854a335a1d0c2a519a90aa61548cbe873f0aa465e439d855232ea1cbc2a919710e2e1548cb68703002c657437d859e316a1b4c2cf18b10d761678c5686b70b3c62a4357855630e2158c2b118510d561588c2685870b0c60d42d185863062153cc0b05a20a9c5fe434985a22fe219ccad90a4d0cb653f87f113810c7e56e86ab16e61aa218ec5b115521dda18cc2ef04f50c5e31486a886231abc3098684860f0a142b0888d0aa90bfe6f287f31bcd0bf66e380011b910bee43d887d15e10b760c28adc859303bc01480f4855f019402f42ad986201c461942a999660a1c65a42a599a218d466942a399822cac66142a199be0a3467040b78b4e02dc56f4111993e32745918c7481c30384644400b80163264644829f00160b341678c990222312c62d8c6d00160b3c1558c990222326c6408c8318ea31a462c82dd18910a7e62f8b2118c104466448c41162e310a005c2fb02220b3c62e82cd189e0b2461f82b1185e0a8c15082a505520ab414f800b1f063e045df400b80162f3214fc29f17b50ab61568be485530aa45f942a5854a300a150c2a118250a8e1578c2082230b3c16682ab05620b0c6388c7318be318462d8c4b189a310461d8c2918360bf415382a317f62ff45fb8beb02222fa217ecc0b01c6301217dc2cf059a0aac6428c8718ea0b4c6368c5b189a0b7661c8c31161e30ca169cc7518be2c7463042d185a22f9c1418be885a30a8c5f542cf98a20a2462942cd85560b2461e42ab859a0b3c15582a7054630346078c0717f62ff45fb8beb01f62fa2167c2c318390b361588c2a85930b2416182af183d0b261588c2c858730540018c168563308c1428c24855f0a841558c1085430a941508c00854b0aa41528bf085530ab41548be2855b0ab41578f811efe2ef2157c00b17950ab614f8bd885570a841538bfe85430a941508bee854b0aa41528be085530aa41558f7f1efa2eea155c00b17910aa614f8bd6854f0a841518bec85430a941508bde854b0a941538f7d1ef62ee2153c00b178d0a9614f8bd485470a845ee82a3054a3de47bb8bb4854b002c5e142a3853e2f42150c2a105463dec7bc8bb68547002c5e242a197a60a7e56b8bce80172b4c5e0400980122da4005429d80122d9c005429b80122d94005429780122d8c005429580122d6c005400780122d140054005800a2c04003428d800a2bfc0034289800a2bf40034003800a2bec003400180022be4001428780022bdc001428580022bd4001428380022bcc001428195b22b54576427f95ae2b4c575427d95aa2b64574427b95a62b5c573427980162b3c004425980162b34004425780162b2c004425380162b24004424d80162b1c0044249957a002a123cabb00150916559800a84572a640054227952e002a112ca950015088e512800a843f255c005421392aa002a108c807000d080e402800683ff200400341f18ffe001a0f7c7fd000d07b63fd800683d71fdc00341e98fea001a0f1c7c7000507763e2800283af1f0c00141b18f82000a0d7c7bf0005065e3dd800a83271edc005418f8c92001a0c0c647000d05fe322800682f7190c00341798c82001a0bbc63f000d05d631e800682e318ec003416f8c72001a0b6c637000d05ae301800282d317fc00141678b1e001a0b2c58d000d05862c5800682bf1624003415d8b0e001a0acc585000d055e2c1800682ab160400341538aa2000a0a8c54f0005053e2a48002829b1514003414b8a86001a0a4c541000d051e29f8006828b14ec00341438a72001a09bc537000d04be29a8006823713fc001411789fa000a08ac4fb0005044e27c8002822313d400140fb89e6000a075c00709e20012074c00709de0012073c00709da0012072c00709d6001206fc00709d2001206cc00709ce001206bc00309ca000206ac00309c60002068c00309c20002067c00309be0002066c00309ba000205dc00309b60002058c4d3001102962678008813313340044097898a002204ac4610011024e1d0800881230e7c004408f85620012046c2ad0009022e155800481130a9400240878512000203dc285000101de141800880eb0a04004407384fe0022034c27d0011018613d800880bb0564002405b82ae001202cc1530009015e0a7800480a70534002405182960012027c149000901360a380048097045c0004049822a0002023c0970009010e04a8004807b0244002403b811a001201cc089000900de02d800080670164000402f80ae0002016c053000900ae025800480530124002402780560002012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2b721b4ca5f14b22bc21abc2d706e10b4e5a78370859f2d4421842cd89360f7a13bc57908cd09b613682770f522b72136c26d15bd0aae0e981d104f50aa62388ae4854b2b7431986a085470a0c28040878096021c13d42a18c561c8c38b40e181e62c5407c40dd869e0d2c577400b85461f0c15082a50562333c154836906ae002c15582cd059e32bc64e8cb118be0b4c06e8c61193e16dc61940dd987231340708c5f193a037462040e198b6312462c8c6f1902038464a435786ae31a41c0811118f90da61c0811106d2320464b800b19611f0e6768cf68547342c68487c319f20a8a3e1c2b119960f1c1ed839f99da33d2158c39f0f860d7464b82b106d2320a3e1ccad06ba32446448cab193e2c9464e435d856231fc63e82d305870a9c63242b1854e0d5c63542a786ba1f0c3e282b105861f0415347c5855a30da3e1c761188d1f066028045180d1efe6dc80071b751eee6f980051be91ee64088e008f6f3ae41cd8eb68f6b3c6421e8f1a8f673d9414e8f6686fb3db40048f6e86d30d5c637837d0ec20b34625435786d21ecc15683568f671d8462447b18c661e7c38d479d827206440c5478995ba065401f845a8f072b94272848f148d1d86620808518851d4664e8c9f0bf217cc140474f8c661e7c249418780ce017a0c2c5050b81013e56e8185009e061a3a6c511124613ea3a5c28904fd1d1e4918511102620ca3a2c50b0d0d1d0e31486a68e831f6441d473f8e4a1c8c207473d8ac61c0239dc9e51395107677e841d1dfd165e448855f0aa916562ca859704f91cd6388873d099d1c4639f8743081d0c665728a471752293a175c2eb0631011e023803d03ed1c3e2f382808e1706d40db827a8a4b06dc02f40458a4a011456e470988760ec41ef4417882e106413f43c3878a0f0c13d4435886a10fc57746fb90f221fc1404231846208e45a187768deb121c1d7847a8de717d42fb8af08de327544e889cf13a60a042f786d18be22bc2364cefd13ae3bfa35dc1f7161607ea358c49d0526264c1f0443d887a2b8a350c6a115b91aae5718b5308611a4e49a894515e113f625984fc8d2317ec2fe8af08d1b157c2e0467b8d921b1457846758d8e1b34578448f913e123a339cadf0ca61bb43b6466d902609f2335c54d1395196e56f87850cb5198e20782810f9620e2330cadf0f421b943b8465f8f0a1db232ec8e711c60a0232dcadf0c9e16643d284ea8c931f4c323c49b0645191659781888c871cd457846418fce14ec31fc9d913be2bc226dc60309b605540ab85be8c7b103c41a463b9a4e34f210acd6f042a35c231cc947123118de2b787188c4318c42e7461f95be193c3ba461d8fe22854261454b8752152a30dc1af03ba20ca302c7ad0ae61bac27744e794ea139a301c16702c216fa300c23115bd17fe2118aee8baf2a0431587130e3615cc0c785ce8bab2b740c68b3108b5173e54084290b7327145d289c882d305ac0b445af84ce03e22d5c16d0a721c6a2d4c60f0c0d163e43a858e84233cb414b8f2e82bb057410845a7875e11e22c9ce8306a63a122c8cefd1dfe27944f382808b1f17ac4ae44d98f0a13622c6ca7514fa133a2c5cb1301e516265258b9b14a1133631984cc8b0f396473545859d860a5476245539e9e154a2c1c26701e513561d78472897f20d443084d5097d160610182808aff14d40b689c68acf2b7c2d28aa90ee113e627c8f588aa713e47ab455193a2273c578454f8c9a18bc232454d94f229c4578454b890e11e2238c479167611c2101c1ff040620c2119cadf04662ce411745498f0a16642e14545950218ac4e045438e461c722a0c84d108e20d229fcaa514f21eac56241778d0205dc33f453d8fce07fc29dc9c31766271a29cc17f02f219f229bc5950aa914d60c0817b0cf911d624681b908e914ce36b860689db2a2c27644c5864e2d24194416582ca1312298c281081e202c3e588368a5f193c3cc86b10d5114ae56e845108b514a635886b515e1149e77e841b1dfd14567a1849d1e89140e42f8b7310b913fe420884b106913f60dc847a89f720cc5d3883089f33d4c14d8f5489ef18cc4e0416d82da05bc33e44f5903e209c42c44f38dde1bb413e44f18852291a277ca8109db18cc38944dd91361372275c76f17361dd2274c86513e620d2273ca7d15e1139637586e904f9138e2cf85c089c3054c13e44df95be072c117416982d219fa26ec89904f906360c68adc89b71c745cc871489b32b7c3ca81bf046113560b381790501134e3508b8d0d45133e431886515e113365408a150e261bac374842904fa1fb44e044cb8b822df42df44c98cfe2e3433e44c794e629ec57843e387c62d241f244c583e20a02108c2110501130e42b8ba710a913063c2847e897f19f441a817f081d12f61198ade8977202c3e88832895710a4196422f845e2b7a252c89f0dd6167c2aa44a18cd619d418f44938dca2a04389448f913a09f2245c29b098d12161d783b5065a2b92241c80b09031f3c419447f924616942e0446f86e62bba235c3df07ce016420b827e88d32b740a0844d05b9100e15d840288cf2a0c3894465850e1b74306860688c7299c524423595be09040df823488c32b7431786a088bf0d441a6827e88bb285450b845b830e2b7222cca9d14be27fc55b445780122a8c5088a791589115639d840e8887) (ReplayFast.packedGroup 6 0xbfc43d8e7485ff0bfc43c8e6085ff0bfc43b8e5285ff0bfc3e18e3c85ff0bfc3dd8e2685ff0bfc1aa83a307d2377217fc2ff1c250d563d9835510ea368a3d9c6df10e2363236fc6b910da35da35cc62110d63582310c62110ae3532310c3c910a634fa2c7c0010fda217c41287c887930e2c4288d2887170a541e48d14855f0a1400982e7055d0a561d0838b1a0106b649582950b1d06ae35c81ab035914ce32b8963050e18bc30885328a6f226c2ae82850dbe15d429b457d81a203343104515951e15f2153c2a711190b461538c8d05a21ed465243a1854e0e843d98c8e8423084428a487f842221fa3e0c7c110fd23b677d8f0a91d73be478548e99df63c22473cef91e11238e76c8eea91bf3b6477448db9d4e0ff246bce811d2d234e73f8e96919b3a0474a48c99cfe3a52463ce591cd923167188e46918738cc72348c19c62392245fce331c9122c61ec8e1c85fb365c17e48ad9b320bf2455cd6d1b01229e6b58d80914b35b46c148a39a8a355a005c00b1a6922860058d32911b32341d042a7911a0a9c633488d98c631ea1becf5d06f90f6e7ad837c878f3d747b0439f9eb63d82051c0a31a390d260518d1a8017028c0058d1e85630d2468140a3911a0e7c1ed83c701460ac4666488d8692341a444c3491a090df67af837c89f33d4427c45159e82145243fcf3f0a291f5679e87d490fb3cec3ea42119e2e08423e0cf1504211ede78887c08ec33c3c3b043fd9d6a0ff21fdceb307f5161675885850f6e3af22c2c5851d9121ee72e88799c9e21de71c87c39c461eee17f8e0e87b3378c1ec43cb9bc20f2a1d2cddf07491ee66ed83a285ff0fa43dc87bb1bb20bfc6f447bb8f7637da3dcc7b91c050bf66d482fc872f369c1cb435b9b4a0d6a3dfcda106a90fa643a83e90f7e367c3e18dae8f7f1efc6de48759b1221c66b9886d9aba21ae6a488579a76214e69288519a220f261c58cfc8743328c168438b8f6a21441e483a1198a32841c5485199da33ba3dacc8b0f67318c63b42ad97ee0ab21ffcbf505590df61ff837d0f663daa1bec37d1ee50ffe1ff87b50f663da23dac37d1ee108461088f2b0f6a3c82108c2111e691f063e08f290f6a3c7a3e0c2111e651d863b08f270f6a3c723b0c2111e610ff61fe87b71d810ff62c28ecc87f70fec3db8ebe87f7161476543f987f21edc75d43f98b0a3b1a1ecc3d907f20bfc6f843f98f7637fa1ecc7b91c150f2e1e583d905fe37ba1ecc7bb1bf90f2e3dc8e08874b0e941e582ff1bd90f2e3dd8dfa874b1ee470343a387460e9417f8dea874b1eec6fc43a38f72381217ec2fd07461f0c6db43a38f7e37121cbc3fd072e1f0c6da43978f7e370a1adc3fb06b61f0c6d9435b8f7e37021aac3f906aa1f0c6d843558f7e36fa1a4c34907b2028c66483a4869333b467942d185a20f2c1d18397198d0b466768cf0855b0d6c3b082ad06aa0b441a487c0902f3c8c50b8f248dbb25a430886dd0c0d12fe0b384be8a4b103c140883903d2216a03ec28500fa149208cc2870276046239dc7e70e75156e00088170fda1f222aac2850ab615523a1cadd0d5e1d0a02fc28500c6017a425c37706ad0e561ca88ff06e11d1635987448b2f0a142cb45a795ca121c2d34831816a071c13282388b530a1c2d446f3850a1492378c9cf13a21bcc378482f850e04f408c468d8b3a1a3229fc2850a6d12161d38484894b0a142524009801214fa200c28708010b3e1678ae2905b0d0c5a68344830f02b4142807f05b606f40c343078b661b6418340f9805a00ac07c4341868e2c541a047bd8b862ddc2e4458b8b1603da2a7c96d0a9d14be2978adc89d713ac56f46a58d4a2b7223bc47715c911e623c8ae4800f001c3de46a78d4e2b72354c6a915b920ae00087c890470a5c513429b85362a6a404c0051011134614e84d08ee31dc456f476d8eda2b7a22bc94508ad15ee0428ad90af5151e001854690430a544ae481f850e0462325c28d0c952076142805e8313062456e42b3800a0aca0adc28d02b501560018054886310c45714607850e181a40dc29d156d204e5258ae4900f293c572480580122b12401ca4715c91dce3b98ade8fa729445724775949a2b923b7ca4915c911ce2398ae4846f08dc56f44d7850a15521cec77515bd0d763b78ade85871dac56f429f8012135a051c39d0146329c0888c9d193e32a42f68c89191a31e41618c5f016e3182051c7d306ba322414f87d301460b0c63d8c6306b61d84156835505a21f041a48bf5160a2fda14fcc7518f20a7c16140a398be028c630480183661ffe13282388ffb3a0c32e8e848ff72b7c3b68b910ee119ce56f87850ce51fe65728a810dca0c623fbc0b3015e09ea3facadd02760b722a4c5110a911fa6137804101dd1ade69086b71a451f861d9827a8fbb002426b45018506203c2908500862f2b7435783168faf10c457147c18f8230221aec35d1921145628a8f488fab14547a347d386ba324a156c2ad18691d863b08c448d471a8c56e47cd817206f43e342d59c6a0b5471b47c7850a0b8c0c347299ade1ca46b847c595c610ec50b83a708611cbe74188db1d091afe6b7872f1ae106b635f81ad0502001413f47c39b5a09b46d547a99afa35bc5a08d708e8338d44348e368b6f0214040871285cb123c172837088e3103c3a08280870302d411c418b8316))) (q (ReplayFast.packedGroup 6 0x27ba289cab311b50fe62898ab307f11d8640b87608b0b2acc2c243ff87fe222236fc4150f710e9620a83a4855b0ffc15686df1b210f2e20a83ca91631054458434987fe0d22158c3ff05610a5615683ff0529028e1ff80a285ff0ab420a83ff05fe39ca3e1c3ff055a1f0a35cc3ff055a1ae21aac2ad082a0ffc1aa43e9855a0ffc1f44af7855a0ffc36f8d8a87930ffc15683c887170ffc156838a87430ffc15683a082230ffc15681108c430ffc15686211ac9228e00588a28f83205c3e04211902e084243fc81710fd1ede40b87b691c7144c47148df8a26237a1fdcab307f50ff65598ea907f92bd62898ed495e7144c76b4aed8b3a168413e44b79262206a139c4b708960e4c139829e95d704fc40f4ae985220ddc16b832295ab1d1428586b315a92b9e14088ff0fce271a160c7ed05812b86447889104f92b6e226813d05b92b6605080f495af1a1c56acb830d012b4e16b845f09892b466b782211ae12b3e57286e51506200a1abc37b06ad2b3656f82410c012b2e54086330e352b261bd84c48bdb327c2f68c9c94cb396c2c98a64958f23fc4af85b88ed72b7c3728adf0cc21e845c7876a958b1e3c33f4ac3855a0ffc1c5863b07921adc6874ac190322afe49f8918806b04b401a4abd95ba098c514c1410315111624d8a28806b00d4222817285ab0b547148e0d1c292aee69086c69573205c77b8a6f11da21fc3db8ab189f221f42a98ab0956f1c545c98712854f1e8437182a6955f202c407827c914302ac120860080170ffc4508ab71a1a2ad4557800a956f0d240054ab5949e33e2289cae31d9e0ed476843ff998204c466142ad855a144c1ff4ab39d5a24cc7554ab19ec60df2557c2b10145152e57284af0a9501ae035873104fd2ab614c834d06811f8e3e587e3105507b60f689c89347179c28689a315572dd42e14aa38bd217ac5784aa180e215a4262409987c20f7c04c84128a7f15cc29f44cb8f1e14442654a9d8fe2273254dcadf1533099c1194a9793f2186426441ef906a07bc41944d389a62b7254ac7ed04f907b60f689c09527128c23e847a9523146c1338adc93fb103c4fe8280951f2b743578627063d28662078a18950f103c14087db107529f65408974941f283c41d4a0190ce280253dc5790e3d29e6258847a86231abc309831116de1a1a53ac43315dd29ce357828094e33bdc47689ef14df3c1478385271dda3bc2514c06f145129b67788f00834f34840d38d2294d735bc3998d70891712442454a69892a1342532ce630c6f39dc74642d1881e1cfc31b42a78ae61c4a088c2a702220b42528cd210d86348a035c06b06a21312527cd210332348a1acce8306b23a12526cadd0c5227240c086a89497020c07747378e6e0a02524c39f07b5286e56e82a50c66286a523cd471a9d28ae56e86270e3605fc3544a29825a07d2513c48908f528966b787371ae1288e09683e485831f3c41542bd85820af413d4a21838e072413d4a1f837606f413d4a1d90b22e8c42d4a018a1e28044eb417182e2063c29d44159baa0a4c6eb4413882a104a304c6090c0d09de541857904ee05c438c4a1b82861aa2503c721140d286614084710fb2283e5b7883892eb1c8c4ba4a0d8c0e09f2229c26908a60a7a504c26701dd281e3938af0940b39ec7484a0395be099c11744df84ca137a3f2c40f05021f9442f49fd8fb620da4fdcef51e090d861b0827e93df1f043db84f910fa0e7c2a983da8827104c57749ed8e4a0a024f5c26915dd27a6326865104f9277e6a78d6293b31b2c33e49d7906a2e7441b49b78ac2135a30ec5230c39052e39285710e31051e2868835028e052c5ba85c69367157426b414d8a1e20d40a68680934f063c0ba871a934714342f385c693431234239499f8a2227e4419499d8aea135a4cdc92f0a2215a43c785c0933318cc2bc8a8b0e25262e05a826701e9260e3c28970930302d413280ee828f052c0a385c281531dfc30f40a7814e02a413d49778efe256c3bb41cf839e073443b49758c561c6a4b8c64f0eed1276243849c8e630a3c1a6832a8e57103c398872a88eb2b94259847492df0b0c5c7877092cf07140e1887692cb2b7450a82a48a0f141c151495d8cb2195c13e495b8caa194c13e49598a120a8a1d5c3ad075609ea4abc12112ab04f440f46f385de029c3794953851a117a4a8c6530b5125162b285e50b89150e3158542927b0a0420787e710bd24a64b0896304f9249e3e8882a8adf15bc48ac72512131c745c58718920f016c1f249018336068422f48ff93a6275414048fd837621da322cadd0c8a116a24ec49d0edd1f861d887e091f723d4446806b0989152e2a58ae488eb11d457248f9839e073413d48f795ca12240e184728f371e6c3bc877091eb06440ca845e91e704ec40f488d8322065413f487b80de0c8a43cc48708f51bce04080630de521de16282c704f521d64b3896904f91cae267872b081d078e4b387eb1055075e0f181d713811e462c98e9088b32b7c327877f0ee50a76490829d0f221162438cedf1ddd0fe67698eaf07f121b67448e9a90d7397c73c48579cbe39ca429ce3b1ca121467088e248f7f384471547b98f7e1ee2412cd751b151f266ba8d908f8718846af47bb9a96357a3dacd4b1ac90f261e48d3c852b0a5468c47b399fe34621f4c2951a250e8e67f8d1286ab) (q (ReplayFast.packedGroup 6 0x6fc30044a5810a1292595c521165511ae13f828f08d52cae2d1850685672cac22f82b304fd30561a8807910590ace20b82b298270d6c6bc8d8e98230b645564c0f84da2b2a5abcb751dc10cfe19e8b57067d30365328b74955b117c556834300f209fa605c12307bd00f6191803d06550d6e471835a8dbf238c36f439791c60e5a456c8e311590bf647182fc85930e4416b8083105a0b2422f459b8b36248c48c4c099dda105477a881711da3b843dc8edd0d923c1236ec62d0db9301e21e81ef0a2130162218a911279300e49785110b8130065728a67110a204a231cae51116118a0fac12d047e287c03381f497ff2b94554889510050bd60e282f500fe017a1f2c12b08320f92523cd7d0f521ca45234471881e11c428789d6975f122425782ed037e11ea5c0c49b03e90ed61da8ae28a3b14745f246a795ba146c35346cb9a421b2c69148739c6a21cc71b445993822ebc4e140a98d9e2b7c3cf8459170202a2438cf011e061b2476e887097cf3bf477f89e717cd2dbe13684668d0b1a1c5b7868497fb04c41ef46a58a361acc3524bfb800a0a020fdc1fb03ee1e5403885c097f301641f34969819a0344326860f0c5a2f8a2d4c9690b512fde042871697eb2aa458b4bf38c6a2f8a37dce350df638da5f8c6130e461abc325423584da1e7c11a4bef8c62181a5b5c2f11005098e56e826308d125165888b6b12892fb6041839106792fae2f785f50b21238e6ce87951b35028e47180a3166a345a051c0a31a5d2cd66908d231a1e2cd46864be99c9a0bc47254be79dfa2c4c77f4be58b42141a5f1c87514192f863cf80b515bd200611f80b510012f7e0a4828097bb06d41df8aea966f01bc12781f5166e07ca157c26d0f4208ca04ec09d055d2f6e2af84d697b30e441644bd79cce3c1473d8ef51d222e7459c44df89be2b7a5eacadf047e287c3004bd3951a12bc4e04bd195021b544ba89ed0e352f1e56e8523178d2f3e2cc87768e5f3a34747872f1cde215a5e6c6af0c2a1a125e5cadf048202ac3004bc98fa2267a5e3cadd0f5a0a92588c5650bca171a0fec1fb162207f20d2cadf016a2a6a0cec19d034a117a194c32916220caa5e2c49909a12d0656f8601163e08da455cae5091211da452c8ab114a35bc6b88d671682356a579c91d111624620afc5c302be170246fc241105f06fc11c4585824a20ba118c2310ed90ff61fe8584874b0ff446f435b86b60e921a4c3491a5d238e0518d308b0b2bcc471441595e63b9a1ecc5851d123a821e5c3cb082a0f6470f4bc38796386a57ac3cb1c3116162c28af487f73a941fd487b893621ea580c267160100d612780348583202c16046498f9e19225e0c0a915bd1e6e3cd8ade83c722640f14907823e241a5dfc2b915c50abe00682ae8a0314242804b13884e2c4a4aac3bf12a9156636985590ad6135a134c44f04d21f724b7c96f15bd2ef636b860d0ca6181a55dcabb1a451ece1ff87b29777157c2bb84a497071b4c5c14bb984da099455b4bb794fe1f4a5dac0b506e12eb6533877497532a0c3ba43bd877a0efc13d4ba795ca0f0c2394ba38a1a20e25d0c5a513071e7c37289828807100c5714b9d9d460fea5c9c5230d412e46121823b15dd2e362888832971307b414046a78d661a9a5c2c3e107ce04c421e867e876f0edc1dc827a970715845a44b7d8fbe267a584c0f5161203da289c51311bd0e0e1c18aee96ef3a345bacaf51d3e16125b9c78506b906a669081a91a452da62e28b6b0b8d29ce3598a7296cf327c0838c9c86bb0d745cb876c96ab05dc207486d9c6a2d5471b43f990da0fe25accadf0c9e1e7c3b9466d902a19b223bcae508e62d6423b477d95be1e5c3be877096cb2b7c1618b7f0ee52d8e38c8b870e2d2d86369857713652d7e13280f496bb14443ca867e96b7356c3948b539ac635e2562c511158902e605c88768f3b1e7456e4b51806206540b94b4f85c22d36246847a96972b743148a150d462e4435344678aee1bac23348939126225c13e4b49912e15dc26b4b479ade35c435f873915e129d621b8a748f5335fc3d48d5b1ac52d1616c84b30de92d0e3c785fe8a0b148432882a38a0a0a8a59eca6b144a0a02280c6510a0117fe49185110b8502b60568b3a883b3bf477f841d0bfd2bee2148afa967701fc40e409d8136027413d4b13884a09fc4f28b1296732bcc772492580de2492598cb47064d2cbe2da85b304f92c6e0778b1b01e12496492891d064d2cb656f85b516392c361958b0d06492cae147827e8cbf2b7c4ad865e963b033c05d8b1d15bd2c963d087129647020c1a14b218f0215a42e04b1d8efe256c3b64b178dca2a045294b15810a020c3a743ef903e0fbc1f24b1380060a02587c0850e9d20ae3f7882a9617298c5294b0795ba0624584818a960b048412781f4960704941ef4b0195be09b4372896e95ff2854196445988b22b7a57ec95b0ee5130628884c095f729fc52944598f3e116257cc08301e100e6079803901dd13862da848e8237046c0ee84e095672a04401470f81fa01e407a41038bca1c3a080c10102062bba09ac11d026a207a26acae5090e1352278cae5150213c22d6c5ad0caa147c4ac432186422d5c191407580ea018422d4a71816a02dc1ce49ef925624c457848db85262abc415488995be169455487fa902f205c53847b9902e) (ReplayFast.packedGroup 6 0x340fa409d8026005404e496995be06fc5e548ad81ae1ba44b44585875a06ec2c243cb915a0f2a17ec2fd079522c645688b089f30bf445843c789f20f1a1cfc4f9073d231e62488c6989b31247344c4b9892399a1a4c3491899028e0518c4c872f36541cb4c359a5a312a5c2cb2917090b4e2d282ed05a530ae6568ade967f30d45724b2b967e2b9240ac81516552ebe0dc8c2a87530ea45d7451d8cb21472603c439180d333e15f8ae291b7035406b88da8e93333c56f46d38aba1b4a17ac1c10e91026e04d82f4815302a456f45ad901e16b256dcadb15b9258e37089630c62254202ac03101fe065401f8054992f23342898e631cfa3a444358c9695b30b8460d410182022b62670c003194513b637185770f3e13b2592c631164930266048efe964b15e45924473891211ca57bc06700f91b7e57b86de883f108420f827e9947328c77e4cdf93ba3bfa3d3ca850f4d2f5e6bc87c88da33bf477f89e31dfe16445f589dd0da10d6e4738e430f7231245eb42ad855a0d6a1dbc3b708e5337608a827c88ef121c23b423795be08fc0df823699b706044e149fb91ce27ea66cc63b0f6933466688ade99af04140704cd59e0229263db87611491334e3db855299a3072c61146378c6e0fea627ce41189d333e2cc87a119591dce1368772999b1e7c5b24ccb8e5235e23eacc9f021632722a9c2110ec213e43ea83c70aa60df2594c3e716520f82664c7e304f9331e3ec88611071331664e810f821a043a383c9ed0e0e1c0c0f64cc38ade25d41404b7996f20a82660c149026e1a8a3a5cefd1dfe164421384250e95274e4e987e713952c8e1c88b22997f020c1378b1a95cf03ac07280e915cd32f621283e695633bd455c88ed1dc23b743648ab09977105477a42d3816e0e441694339808a0ce211ec23d047132e677a83fb16712c4e4f38b12996f38a42b54cb584ba32ce50f8238987330e410a8d78994b0e446524cb185ae037441648ab91562b9262acae5095e3152657cd93072d32b636787810ee132ae6958c4a835706ac691456b9c7e313a2aac56b0aa932a60e181c504f5329e7318e76994b01fc19e4ca399063bfa64bcb9d1d1a325a325c62b13aa185c391864a99431fdc59d4b2783ee2c9c0fc4c9b8c76354264cc88d0319325e5ba8900992b18ec3dd4c938c56279c2dc4c918faa154a647ce171c5132363dd85a29917316c0028b3c9873354461c4c87800a1d4261ccd5b16b6358c61c4b899b1e0d6a558cf050f6e2ac2087c10f15dd29365268b88990b02bc03f80ee93f727ec3dc4c61847e06fc6304c83884a109c13f4a9995be02d454c4c818a1a20d2547cadd0f3e2a3a63fc6af0c2a1a0a352c6a515b931f67328e770b263a32388c07916111156388845498f718ac4f389c298f3214c42b4b0389122c0a1bfc37f09a1214e42888528f9f1f3c4154c7795ca0b8459f4061845e018430047a78f4e2012639c60f15d931c656f86e516b114fe272853e98df049440f4c6d84ca02d4117450b8a16179c3de4c6b837e1db2634cadf016a280a633c73b05012f6e3718bda98cb040407044df816a137a631c6b30a161a0262fcb8b18bd2f6e2bb8bda98c3099c1c04a4984221f54524494d929a201262fc0e501d2316262ec69312312f762af853e824304845ee4c5b9ade08846b84c5991fe272c2dc87e70c560a0262bc121103d315617682a898a718ac2dc49a195ca0b844d04c518722292a623c289050130c6623828094ef29dc5784c1f826e16fa604c9dd13c62bc2602c40f180911be1bc846e97d3216c5b8885e8da71b4c29f4ac393ca0a02524c4f90aa62922438ceed1de221c243ec87d0aa524064808c08902f240440b4ab992022ae2471cc31183e2b0a3dcc9010f71214e5f48852855b307c61882ac918f2fa4463458797d2161a14acc1f05290bfe5f48c1f1862238c17f47c3983e30c43e146b9983e30c435c435597d230c460f88e306a90fa660f83e895ef307c6188af68793307c61883c88717307c1c54111983e044231dcc310c7518866188c1f0c41228e61888a2801730c40058d451ab113e648084f88aa724042a94c4f97d23952626cc311a85312e6188d4098932fa472b4c478fce24f45b8885a988b103c50e447d95ca11f4251847898872bb45b047358fe2272a22ac73508aa133a4f6c72313d93106091881e987f02dc05a8770987b04b424483de9563240443f8ab0987708546ad4c399af6351c3dd47c98f920d6a61bc125170130d63ba8bb116d500a6014802d0ba930ce1e983d506452eb6572888b175921b64368e2092033d2c5468f4c8f5335a43d4419d9202067406e449d890e2b9424f849d17661dd22e2c5c516da1722110c221043a09fa455c1bf115523ce09188f2986334dc0e08d388dcf2b9424382e108e507060e086e715bd30be57282e109a930b608580f0985712cc36c4c2985ae11d2613cb391de9209622f83248b47209436f45058b4620642824c2590ae0fe258cc7e710b50d1e1a28b19068d308e56f8265016a08ba610c3af0912288a08cc12502310e861d08c1f98be02dc6304c1d95ea38b259fc487075e135459f8478944710ec5114c1b86f602841b846d9875e0bb451346d78dae1b6413e45ed875e22aa1d0c3a1022217b46444c198af223523a4c7950e922d024ccc7ad1331305e56f823f15be)))) (q (q (ReplayFast.packedGroup 6 0x283a6e2c37b00ca0c8a6e1cb6d106d34ce1208d329b830a2c1f0418b891a0b84191402b831600ac16e4dbf80da0d441934dbb9b762b9256ac7850c9e2b525e6c64f179936f656f8aa90db62cb436b4dbb97522ec4567480595ca2a044024db9940e1b3c4844db79e0a3bd459c8b9d1b6b164c7484db38f7a17242e1807112660c8a6d8c26d04ce2b7c3728b6481f3013c22d80f904fd33fe6978cff0b4536be57286d5150210b21c2c385092a0a441954d818ca6360222cca1508b1100637684009997332c5c44b0b8db62c2a02bc04d00ae06326d6cadd04fe22340288b069b572b74446827f02722c1a6d4c42904fa123c2ad4da78876302a04ec07f0139184636d827d10ea18445064ab795be1de43cb877088af1e8c22b4645831218d432287a1156d369631a871699a718bc5064709825a1c22438ceed1dc63bc44388f0719a5368e4068af29ad320342384b3196620c92523cd4f1ad2291a62fca1518bd332e1d083ff1a2e32ac6a8862119960ab2666c95d1999363e3db8d8e9b430b145714d9f8fee2bda6cec64f0621366e28889f90d1109de3d0827697470e4443b836500fe2c22551c867174523be0ab89088e2323bc55146f38de635b207ec0fd0e2130266048efc9b330ed41d788129b2f24bc3464d9595c6161443b4d6d8fc235b2396c72d0e55364e57183a7089a10c2693ce0d1a4d36462b28d889b1f21fc43e839e8adb15b426b49278fda249a173c00d05ce069e033881c833f348469186b715ba069c0cf45dd810a17740774ab395ca1b945594d8d809a015c5834d8b8dca200a5ffcae514fe2ffa61dcae3089e1f843eb4c3985c22daa0f3c43b15c5077e0f381df16811f261b48d5881e7105c209803f04c20424079463b91160e441b842ad87420ffc68b8cab074618ec61c8d470d720ab461d87c89b1324bc28885be825704ac20c83e086ff10dc12a837e97f32fe41ef4bef88522fba3b9ca090ee5360e3098cf69b0325b4303438184ce0e0234cc26d0d312f3e3d086e5179d339e03c80f098d7222c6734a858b0e23224a6c1c118d50a7e13a829e925b2a144a6418f831e1c744d347878f0e24b26a6ca510d960a024f5c95b1a99096e12d89ea9aff281c3804d7998b6168a6bbc26f0fe91ab653986ac9aeb32a42394b7d925e2df25dec631177901a609e8adb00d20622231cae50db62aa42314d7395ca1b6c5338cec823306d408c4d6d84f61c2c08c4d6b925e144427d4d5f8f0a357a5e7c785179d2ea657286e51751357e576876c833f067c13f492d925a357a6b2c68f0d0135863e3827a9abf2a7c52e881a80b301640f947738ee603ba6aec7850b3213aa234c26f08d12e0e2d98b829ab30a6c5784d578ad2130202dc05300b62c1a34cc6350d320b726a6c60f0cfd352e55a8caa972f3c343db47158e2a2e5c38b4d49838a017a6a2c66d133d350e73d8caf043135062568aee8daf1dfc36b876c99bf04ac13f4b539a9e2d4c5c4482b885220aa0d0c09f034118960e1813d18dd1826312860891bf337c77e41a184ce237a0cdc19b034209fa160c96b058133b63ba8bb30edd23063c085a50ed921ce572895f0ff121be71088c5118238d471b88731c5a21bc57a8b3d17c735e41cb441f993e32740858b67083e33124e3c9cb1716271a592c95d1a11188e5458b2484332bd4676415b8432056a305c6230c162f8a30bc0df0c2e33da69fc267190934f628685e70b8534ae1d08d2a9a771e5c38d4d398af21c62682c80d0d9e341269bc17d0b0534d628685c29a67287c11c4bad95ca2aa45d648c79c86231a698c5a30e521b7a697c6df0f861ca42d14d2d8fbe30f2695c7b31955243e488890f058534a656e86331436272638989c90e35349e710874110a534965408add0c6613bc5658a1b139305644e44d1f85722b8a68ec5210955346e2bb88d495130e441ab494184da08ca402c6e510251ebe4a08a890f5e201266acee11dea3bc45378cd49a330b5c1bd8d15872202841b849c9939207b44d38280991b2b7c11f8a1f1681125e31d8b3d19190f1e03f882c86ff125c1bf437d878e0df2689c085161118e6554863897eb10a45fa4cfb881e33ea65cc3a51cee239c65c4d11850e21da685c1b9169d33166628c9e80fb02bc03e461d92961872684c52117c92fb63f987f117d904d609a827e9a0f0b1465088769a0b251c3d0856f1a0518e62d886389a07103c49e851908850fee74683fa9a0331f41fd4cff94d61d4267ecbc31c5933ee28d885a85d30f141e182e916752dee67d8adc8fcb103c3f2851b143928364ae8a0c8e3b2dec38e4ce794c2339a60bcc9f0d22327227ec48d05b213f258fca8d17a61fcc3898085068908de56f8c17163e08da67dc95d04fa14843cf82a499ef1b3c4f6870099eb0aa4546863308b11cd631981ec87b729fc39a439f873e0f6a62fc63319c92b9e62f8ae699e72b7c36d8781111133c631489c296b72d6c5c44cef82220e8a676ce2d19d7390c625438185560e020fcc48d00de07e265cc7b91d1a32e47824ce99dc63bc478387b704220f1c1be8c910ec23c042934ce792be2fd2672ca8b0fe2116261ccd471a9e1ed461c4ce39cfa3a42656c083161131263fb87e88f7f1efc3a0856a8aa73c042a946df9a8e1ae42d18c3b0dbd2f6e2ce8bda835706ac690453f81aa02ec29f41f5802a) (q (ReplayFast.packedGroup 6 0x2b92709c7811c0538460a2885e93a7257c4e94e0f857e2b8a705c28113da15c438f4e098a2219f253dc7a114f5381e30a8d9a8d3f011450b869f05b91a2630c8688804f009c13d402b95ba117c015803f089e06740c64481925e12025c9cb9315b938164b587ed11b51f261a987c89c07158c2e24e01942e10c2562c95b13f218645624c2d807e30b223bc47715c937fe24384049bfb2d9c6fdca51190e067a6fcc55d0b81267644d899c9bef121c16c84b308f537d616b87308aff1fb42bf85309b93194c6e44df38852130a6f8c7d50e9519fe288867e95d704945754a978efe2a5a6f7c27d155e196265ec28f197937b6243806a9bd72e7c41a4dbd913a227c56f895b1b792f1624f829106412e3e1d387d688d32e3c33e404195ba01042344387870e2f121cdc39b128e0dc2202c4af080937a638d81590e25379e098812d0991379617088789bc7287c5e54de18a222a5a336c0bb0cda34b2678c9e719e123662b888d911a930c62b7897505a230c2682cd050f4225d26efca8b0fe2270a623ca51188e067a450c1bf11413776155847a9bb701c41904dd98ffa000c1b0459b928e20342cd4dd586f62b4a6e9c43d142e10c268fcdd315c920060a5840e8ebf0b1c0c38d1f02e62b7450a87e1087616742d0875f0eb61d943d3843110ee048c6ea88010936287c1f78dd69bab2b941708dd49a3f347c43b828715da16944088bc912660b5c5db4dd7885234926eacae5055613525ecc07f17b1374e43a8a630bb9370e24f8487175136de01f80e09b032e7c41c4cb3847e32ca6bbc43b1b2535d6224844f15dd180e3018662871b0e341b983709abf219c2214c41999a10c450b89c08d5b18cc35648d784f61f846204173847e02dc1338239037a06ec43b4129832204a40b947b99cc639f446b851311ce36dc3dc46c58d8a151a6aec2d71b7d2e5650b8698898729fc2618b9510053506136826712c934ce31589cc95832dd440cc5931d19205640c881515822a6240ac81515b92066699893f15c620643f88115057e2152699cac115be285456e80b515352b0644a8aa90b6a248c5604d2d8caa2562455cae5075e22aa684ca8d095e18c42dc4cfb97d6302241ec511101a16943c28d9712b624bc0af81770d02103c5ef87d9107933a64ad867e905f08fc4174cd38f3e187a5efc7bd02be2f7a666cae3089a0eec2184ccb852634b21d5c3ab18dd023e56e8523142a1182045c08b011e0f72004ca11001132d64a38da298ab2b941dd8c54985315742e24009929e0022514cadd089a28a25f7c55d04f920ee6e1883a97b71fcc3f88346976f02dc1c88370888b093c2224bab89463502239c47315c9141e407850696bf16642b2892f0bca2cce28887850b952c96022852304ca03ba1a4c3491a42028c1588cf91666348a509c0ab1a6526060668cd292c308ec65a44b1877612c2493c0cd17dd0f261e48cca921b333456f406980d22b72460cd7515c9221e6af8ade9107037c67d461781d6185a415c0d510551cb61d78ae284a7094c39646ed8dda3602234c46915b90b9e0e282e690e32584493463b85e218ea0c7c175031d1ffe6bb8adc8f9f357456f462591822b7a1e0c3c10c49196632c8d088f4f0b14571478785722b8a3a1ca130f4d1c76674887088831104571464991061f3a2eecae5100e2eac3b745898b122b92200c6570801156e38e871a8a4b09b42ee451d93fe1e1a08cc3b302310d761ae8ade8583223c1604501910e2f6a1cac93307290d861b08e8289872edc5724019803a00640cf44758046007c0cf40c995c60b1c162870b0191060e137856c81930b1c16280c915ba060c0098d6c81130d3419480890689060e1b7887701021f1a064cc290a022b8c0648aa91022251c1b6836f0a3a166c247828715ee21da064cc290a022aa45718475057e0dac1b6836f1022020c4c08045142a032426187ed1246169448c889f164a123c1438af710ed0326571818308ea0dac0418981008a0dbc5af8501058e0b1448680c9106209044188795002621842ff85f3081e29cc5a58d6c81932b8c23a836f06d6020c5af8501058e0b14510836d1a0e1ffc0644183942a11d41b7836b01062d7c0c185f315c60b1c1628a210ffe1e544c08045057e204442c890d048217fa0c1c36f08ea2b8c16382c514421ffc3ca836b01062d7c4c0850105720afc1b688110192341c120864f008a248c2d285110bfe20d42fc843d142a14941d9874303061f5a064c07101921302280c47515c60b1c162836f04ca2884117447586da11d46e9855b15be2aa44b6896b15be193c28084f31abd156e56f836706da375444e82c10fda156c46d864910f601c42604dd595be20446ea86ef164a13ca6eacadf1552374c3fd87849ba7169456f4bcd86d21dd22b6c08317b1155e2ab856c93ef1e145e6481b93ee296c40d4dd19416208a3b6cadf0efe1b3c3b64d8b9b162b9236bc6d715bd373e14687fc99db33b4572481b8f26206a6e6cadf12b61b5a6e5cae51952268249dc8dd127606b2384c49b05161c225e2c43f1789342e0818db299bb219c2a3416b82d63372209c37906e6104a414c829081e209c0af44b18962342a1b0ce8506b20d82186c6db14c6201a184cadd04ce1e220f5c309061a0f9a0f4c1e903d620da6e4c60d1589182e44d88990c1613726e3c40f0526) (ReplayFast.packedGroup 6 0x27041dd8bd3058e0b1416c88f910f1269e6f489a71106198c2884c19850e0b9c43b4bdd816e16945c74ba59aea29d42184b8f87220d5a5c0c9cd1382106c1f349d780062f42130c26104ea29d24dfc5f90be628624dec2c1016e2bb4143887700fe0b9a397c86b0e5d1ab650a879f0d5926e652886cb143126c656e8a1516f526b604683de8d27133c349885e8c87190c56e498d8b622aa465a411d823a04cc1e2881e9057035c26e882a92a302d405b84ea91e31a04098843d07bd21567378a6490a30bb4202481988761f5a3f2ce5b10d620623e2cadf013e2a6a323c2d70729181e70888548b5f20343f2454195be16643b544bd8a22057a253c6cf0f4215ba23dca4f15b9116657282ed08f10fd6406889d10e10f1e2268b8e872701bc5c0435f8c6611621a2c48d077611ea138c56b189e21b442840f98b4602e600c86cb191502564f789a281232b9444d8dba80eb1bac5ee406995163062021c40f00860ae415f8013058e0b7c4088443025e150449980af12460e441b840438572103c14087db102227e441d403393f227f2017c02f10220afc15c840f135e2b742218043005e01a41d38811057e0ae420789ad08862e94019812f1ba6275a021c93d025e275c21e8d9280670a043ec880905f223c41778391078d00be1d38033012a0e9c01981c10dce01a440882bf057226bc2078443005e1464681851f09ca0a047008dd30a622db4603403380d2004c16382df074e204415f840f135e26b4221803300d2004c16382df074e204415f82b9081e110c1a2851701f624f46e98835106e24cc14981ea806700bc28c8d0305022e94700806704e213141a98809052607aa017cadd15be004c05c82c705be0e9c2268811057e110c022826718d212f4017803300ea16bc504809106c60e4c2628431008629d41af80f887a31a0c1f3434590220afc207844307a20a04097806900260b1c16f8285074e26bc56e844d136201141a28013058e0b7c1d382b91022374c41a883712660a4c0f5434590be1fcc3f687f1137e09f44ad8ca512a2181c03f8391096a10341fa8131068a06241f1843703390f4603483a710220afc15c840f01ca24f47008dd31076004c16382df10220a4c0f582719266301a0f5c0670c8d01a61d38811057e103c4d78add0886011443b8adb04da01a4089811504ce2b7c04a8785073901a640882bf135e2b7443b813d058e01a40e083aa80d307ac40882b9074e374c2078069107502560e086e50dcd01a628883a7057e204415c89af15ba07ac7008437089a103c221804510ee04f40c480951ba626ec56d826d00d20a1c4dc89bd0572204415f89af15ba0e9c0f58dd3081e20d449989d705261f147008437089a110c0228877027a062404a89bb00d22b6c14389b9136209c4253827d0fa214c40d7800302861a0c16b898c84e310dc13682d70e260814138895501ba0f4419549bd95be098c54887130a62129c13e498d807a1e1420b867d02620f82341c49f090e1622253c0850aee0e4413a8cb083d7204415f82b9135e103c221804510ee2b6c1368add089a01a414383a7137224f442f8c05025e1fcc3f687f1137e2b7c13e87ff04ea0e443718713010a1a0c24f81eb131a264c41b41eb83d610f46c941eb93ae13fc41b893305260b5c19f83210656129c1fa834b14ea07aa341c811057e103c42f89bf0fe21fb43f989b9024a367a234c4690d0526e64dc89bd10bd15066c085409b570c9c1928933052620e26cfc811057e0e442078443127a145c4d78add089a26c4022828712aa1ffc56d827d038209b4602871315be02140a8858905da12bc19e4d3b84ce32ca4dac7d104f926c64da89b110bd26be2078443142a146c49e49ad935e26b442f4ca184a634ec2674499858a367c43b4251893209441bc84d095570eec5554015802a004c6504d8d8ac613025d6c023003e006c2268daa970f0f1462b4b7395be16945b944638b4a2c82187cae508c62ecc5d6430b861e0c2c1ef4aab837e2a9a02dc05b1b1a0f822e3caab0b8d2d363528b870d4d142606780bb13f214246744b0b872203d2232c62d08c92a9e16c8b4c925b10ec58547ab94221eac553892c9c97123c27840db80de00c607f803101b522864508ade9c93287c02f4d39950634e2723c26714250d061a28341010a2a343894e2d95ba343435b8e3c9b9f291c6574ccb847e180211ec25d04793046223844b15dd2c2e1d78cca8cd7154433543619b9e0d82461c95f161522fe45f88c310da38b25e3c4af18211cae7208ae28c8728545e343a387420e8a2f1c5791296178a069c0d301c1094e432886304a6190c3954017801e005c6544a6b94d628945434e41858a0b1c6544a87881e32045434e3f8c46224a6f5caa310ce14346f54e3d9a2e32aa71dccaf037e36125ffc95f17fd25c63cf8970903b1e8c503406580ca207271cc2ed17d938de0b781810b7135f615f8ae28c73203431c44df89be2b7a6b3cd671af938d63ea8c8a97e3189c5f84cb79c421d0465b454b95ca0b642a54e338c2a103a59fc2f105b22cfa5e7c95b179d311e3658c469c6314446d94e2b878613f2713c1330319389648f8e238ad2172a3c5c78b153e12da70fc8ff139938760818e1294ab15345788a5514a5386e4f78d3c969b12bc5a64e19951a18d410582a69abf14646af44c38986))) (q (q (ReplayFast.packedGroup 6 0xb1c2468ddc994b329456e4cb1887630f2652c7ed12d6285427bca8109ed2f0656f86db17811f96540835e8e5f121c6ee405d8e5e1f9202cc05d00b1078e3e881e297872f0c56f4c7d9cde31f253acae511322b3a245ccef192910866758b7b05b721b4714409787be0f8404b8a74834f08fc11c408181020b6c0d34217842e10842454b459c1a2cc467587bf192d072e0e58b44989f326c35b4c4d93f219fa36ec6570db930d643b8ae2966b21dc571416181fe36da0aac15502c21c52561c9c319e22b0a1d0c3a1195630d459a83a298972b7c05a8267045d307e3c9878d15e1306666c8c1311c608545db4bff86f621ea5eeccab156a0442558c4151561130e26e84c289970dec49984ca926f24dc48d891897a7325455a86ac95f309bc57c4b1794c2018458b419d95ba06745834bc38f0a187a5d6cbc315bd0d1616c84af19520d12472cca11075061657687850309238614d88e511c20a02370c6e117592f163c78de09787256c5b94897927e225c46a4827904e217a2d7c93f0b5d2ede6ad8c94975b1e7c3894ba58a22248c41a4ad395be16c4330403b85ae2b4c398803b04fd2e866b18be2931f263c4cb84fa971332a41c34111822232ac61a8b3519dd2e062238e2c914733e435b8d2a88f70ffc64d86b708f633e2270c8a309c10bf63da87bb114a0dd417e4a5592be295214ac44705292dee7228c4a96f339146264b559c86313245fcbc3117d2d365e18e2e95eb2bd445f4b3195ea38ba1cbcd7b072d238e6bd8b8886930d246aa400b8692002a051c0a31aa51eee0518d548f6b028c00547b391c61ed2356c8e30f750ffe4718d5087430e843d9434787420ffa088c1110f650d0632786ac84f30d1c1a04257966236aa126c257049a09e4267880d141d044e05a8112960b37cc57246e399962b7a259c4b31c711b8637186e116f50eae00983aa95ef16945db498181ae260251bca3715bd1e665548ba08ef7193c3cc877b0eed18be4b6862e903310e45aa464d90322b8a232c64d08c92bbe5a68adc878f0f1c5714aeb97fe2b92186c30d15c92b865338bc4959b06d457545ed85b237fa1c3c5ed15c9095612a83868cdb033433649278dd2249a441c0d9110520ae0578af685df033c415401585de005203ac89100e92afe5d68adc90e3202c4384659901e1962521c80d157d28de2d08b1c911f257c40247a5872232fa306c89b16c1138645284e085fb32bc17e44e19b9e0bf2223c11107fd0dd66ad87291acd045e36780d10ca6183449340bd95521dfc36789710a9e138455486e515022cbc02d896b100502c626e8ace811f2b7432b8add0f4a023a052cb791861018608b80b5111e045c05e8a371486291444582f107220dc457183af058e0b141558a9300c219346348adc80c30184447811715c60b1c16282ab18d101864998061045e18041368795014a0dd405886d886eb111c288837507522ebc582863109b5111e1d78a7515de10c450b8447175e34a2454cae315262e92447c0bd111e0a1c571809b10ed223e08b80bd05e206fc3c2828715c6016c60180711a0d045e5228a3f1122223c56f805b0cbd044e05b865e817b291451f8891111e2b345708ae30506223c45480bd022e044c57682c5055631a4117826d12c92b3656f895b110d1ae635c8d309153291451f8891111e22a405584d9037e0904566895b046122a605a84d91152300a57bc2e315ed2cee50b844d09552c1656e8a1508c11a9e56e8a150d4d0b9e00982e68c5f18bc57f4b038a222e1253cc79713dd29362678af11416217a4dec12f183d24160e78a7888c32b74230862f0d52050c526408b851e022c19248f998f6103a43cca1710310c5e56e8a150d4a0c5c140482580de12340e18b0487730ee4581417f82fe1a1a324c28508521fc413e84dd0c92236c6e245b78b6e017a02dc05b15c51d4e1bc83708e3324cc482837085a705540b0871884eb2fe4412405b816e016c143887700fe0b9a02dc2c7058a0b6402d84b311f21bd202dcaed0b4a0b645db893310220b4c5e4805b15da26f424382d9016e1b945ee85a116fe0b4c2d28bb710f209d431a862b134e0c9403883af126620442cc8b3b087a10ec28885bf106a219c207860302ae17cc4848ba30ea619fc0988967103d2cee1d78b3b002601fc1734b3b960621da543c40f1b022a1a4d3c81107220b64149831310562cec4d34b55887a144427d4b3b80fe2d5459d49a7875e21dc4b38c6e8b7b103c5074275937a121c1d78bdd0fda169416c8bb712662044169859d0b4210a43728a8104ea0a4c5c08e011ba6269c2de84fa970327044b3840484eb121c1d787ed0b4a0b645db893310220b4c1928071134e09d25aac46d0685269e5bf843d0876144441a85bf10ce12fc38d87170ea6055c5aa405b890e0ebc57687ed10f2169416c8bb706e60de405b83910b3a1684214859915020d3c1a6835106020c145c0846d095a0cd4683819d1612016c015827517a629d450a8109134e2c1a5c0c2d912ce1bd24d3c13304fd09d67008b8080b7285c226842b1aea272c1f38109190500ae3198635160e00ac13a819c805718d4319805b005521e62d282d9176e24cc05b8811057e0b4c2ce85a108521b945408add162a1e7c3198a1518322bb43f689cd134e2b74319859d0b4210a450a8a81016e2c5460c8aed0fda) (ReplayFast.packedGroup 6 0x1444065848715c609b415b82cf039602d441785250ac62a04150840f141e0a4c1b38320859f2b8c5d68ccf011107762d38b2b151a0aec0b3847f1b1a15740ee80b50a4a0cbc1508dc70d51077628889230b4a189458e8653067214b45d685150cc60a842bd889303b90aee0628b1b066a131215bc55d094a2c6c2e042b5861a2b8c1d7826d008a0ad4167844f08920aec15b84030522121c16c80b51bba0aac07084a3047201dc197838507060caa201ca4515c602245408ae308720a442d2865f1b7a0a1446183b908050cbe197833501dd0c3648f85690b4a0c342e88b32861b169413680451336144418680a101c10c8e30c8c4c80f710ec57283af148a01ec61e40278f42009c022826d06de0384288830d923e16943c08a0308c50abe09b812f0419009e16b802683c317cc70940d39cde396c7068af50b0e23247768e21183a33ac73d8e91173a0ff45588b7510aa15ac7148e15182602d46c240c5818a034a013c367004d059e09b8d3480af27e45d2403788be1aa2013c05715522b94246802711ea1e0419380cb0a21009e02b8aa915ca1234022826d0d3a015c571852b031a116c50b8aa915c609b402285a71656135454680491a0a07842628321065e0cd414580ef006e009a02bc0570a210426572895f0619015e3c080cb00ae23d4262405782120114136869d00ae116c50b85d5022a1e1c57282af02ce157437b84291b5d059e40689230b4a1e0423f85cb02ce0c8c41c829310f5015e3c081090196248c3c382af0c4a20bc2b186f700ae23d4262405799da2b8c34e826d008a116c50b85d515ca1124227880d064620e441a8293087a2e7c02b83208647103c420817082131e04065810911ea1312084c78715ca2b84084811519da227c2148dae82132b8c3c38ae50d3a09b4022862508b611045708ced089e1124084805712be36ba084c3230521015e572889f008a063426280b5092a03746d783b50852147c070810908be015c02983e28f0f2b8c15782b9091a1e1a417c9230b4a09b4022847f0b961744082809f01c11e1e3c080cb12460c8c149880d0e7e20e2157c7810f0e032c157880d1246126c1918293106619ba065c9230b4a09b4022807108fe172c05f80cb0ba203823b9c291090e0c8a157c6250d3a1e0402282af105e1892157cae5016a126c39882af04da0e443b985250072020c446818d15023692417c26d016a20ba547c635193118e6491848f0c71078e40581e294a722540ee4a4597122b920c2c0cd019e0612439c95f162e21ca518cd0d15ba2e041f48c4e86330c640308a529407041471249a797d616442fb8c0885ab33ac16a8b7a934b085460949059a8e30622c5c2931b5103de2c58b0f01ed11ae58a80ee87cb0f9423546a986562c34192807112661e042e0466b96ce067a323c7851c6118f63c08c288c0f0dd46a38a468bdf3854598420d8f02388a104c209041a03ba2e7c0b5016e187a2a8c5bf02ae2d8a26cc5f30ac616fa1e0caa915a50b9e2628933171907361e088768317193c54741818efe367206bc43d1b250226044818101ae10ec66640d7830202245df818b1502121c17083af0002035c006800f1869035e0e685ef00b6364c28884d9087a24142e7862b0a721c5404283c119523582044c2c7000206040c581cd00b62efc17082e7087a10ec28887850aa2173c5df82c1030202240c580d71c0a0b841bd887a85cf060404483af03162efc000848701ae381417383de8bdf06040c58bbf0112035c70282c105c20dec43d45cf8a22202c1f3893312460e441b84551819e035429a816d0b9d0f9e25e863c85cf0494654827b00fe1f1a06bc001058e0d1406b81cd95be0aac50140d781ae033c0d7839105ca24cc40c83af1c02016c26c896b15021fb44e086350a8a227406b80cf171e06bc1c882e5126620644058aa3090e0ebc0e680d7019e0e441728301134d07361f3873b050212f20c5cbbf150202d456f805b0142060400087f701120ebc4b587ed019e035416082d9090e073409283c10386207c31a89c10b9e282c5088dd310f20d943c285110a6a062c288878510161b9451f8a31035e12dc203883b0a62094c0aa871702ae17120c5c8db031636cc1f0803d00e2278c58985c10bde27ba0e6c3af039a37da0eec9231485022604480010fee21dc03f82e681130ae443881dd035e02242a88845107627e22a8c089078a0ae443881dd035e15443f6885b1ba620ea2a8c7ed12d6210c4318865148a077451f8551016a191c5e4455195be016c3be8adf001e00045e4896f12620d143d1866a81c71e8c6154089878a0ae443881dd035e1fb404488670c0e21746e98ca48113003c4b587ed0002022450a834509ed02260c083c5057221c403080d7019e137417881dd035e28c4540896b0fda0e442a8803f0d522f24144893305ca038c04489a48aa30e440c082b910e2291451f81dd035e2a044b587ed019e035c4fc8bc9107624cc495893110ca0b9405a80b715be25bc3be8b010f462b6c2a8866b172a2712652c12f106d26960e1811d04fd1aa647f86a91ba6269441d8e328d5334cc49e44b19bd22b1a0c0cadd142a202c3f68883196a2b7c652818115ba193a0c0ca8112d62b7450a87ed0c66273456f879f0dca202c02d86a90586060451f87e3050212c46f44cb5994a0eec00082ed095e)) (q (ReplayFast.packedGroup 6 0xb4022826d01f61d6402e82d7183631d472d87810eaa0c8c76e869d1a1e322467c8cef00762b9454f8f371c1a002c2238d1717ba0d24452875d1b0a13e41248c851e1a3a646678e210e8223142c380930f2e0314776836505e61ea46578c1d19d6034c022826d07222b8c642811910ed034e5ad8e151c5215ac0148165181224ac0b340c595c62b6c43b409387220b5c60d80c480bb1444497899b041a028466b40498322389a01dc0fb004e0bb4016875d1b0a1d543ac869d1a1e32242238d1717ba0d24022826d072232147868ae31d32024c05980a118ea266c24380d3199e0124022826d0d3a0e44642802d01f61d6457180930142266c0698117147e28d451e8487075e0bb46678089007610ec6d088790fee0d940e781230e62043413e85170e0e0b7407881e118b20c341f1403b81f600b43ac802715c6024c050899b1cb6383434e8d0f001632242238d1717ba0d24452875d1b0a13e466787411c4223142c3804504da0e4464280d301121e043aa8117147e28f454f87970e523bb4243859318ea0ebc17682491e1a3a6467c832319de3b741b281cf05e61cc46ad837516b632bc70a8cfd084238a4466856b0a26398c73e8db5173a2ce477a88ed021a09f428b81651e0a1edc108839f19221d847808ef11dc22dd442a805d0fe2349c2d1803b10c2075c10f892b0bfa24e415a403b9912311c3e18c9d0faa1d44146803a80933ce459585a709aa356c1ba8e3b065636843fb836500921cc40c681950322223401d8ce68657396c3a08e211c1a3074675800b0692229427c88c50b0e3bb42c985110f0233e41918edd070a3bf477f842513ca279c6238751079234bc70a8d2716890c366498c6685bb021403c8a8f0e290ad646e8820843f18fc15a41d7991232740788d2f00f2067a0b2cefd1dfe237c19589e313dd04361368391190a21dc4cd84870c7a26cc04280f1185a00ec4b3811c81a72b8c56d887681270ebc288802705da01141368391190a1a7443b833908fa024a03bc077115100b6571869d04da01140138391190a21dc56d8eed01f60afc3a082871c420b1c7068d0f001632242238d1717ba0d244528f0d1d321f84186802d008a2b8c1368391190a21dc16387e105da23dc013804504da0e446428ae310ee1e8c3cb82ed0d3a322468784471a2e2f7407d82bf058e1f841868adb1dda1d0471085111c1a002c1a488a51e1a3a643c08089067202d405083650226361463a899b0aba183431e84f91cb617047378137043e23142c984870b0e24c44648c090e62073c1ba8caf183a33ac73d8e91173a0ff447383831dba2ce477a8f050f6e08441be8c910ec23c047788ee116ea21542b58e291c2a39045ad8dbf023a067c206827e805b2b9479b81651cb6164c16b8c1b18ea031405a83651b0a28dc27c88c50b0e1ca454082cf021239bc76e88c90a26034c1368391190a21dc56d8ae51502042405a8a3706ca059416387e10e1a2be43fa813b089e10ac0c681d7005a1254483803a81a7356c1ba8caf183a034c6758d631cf63a445ce849b1b7e2ce439889fb033e103465140c58a220e441368781008a0384525852506e224cc3cb87a31502170c25e816709d20a842fe836907ce103c14089ff141e18fc348881d03e20a6a049c2ed07221e0407083711266031404985c3021a1d4c26a8d7500920b72206cc9b0faa0fa21c1c61914c627e430b89fd01d233da0e7c1cf1bed0ce654087a30f2e0bb4288839104da1e0402280e1149614941b882a11266031459085c30b8212f40b383e709d217f4038840f050227fc243881d04ae18fc3e4430d84da0a1c28883910f0202dc2d0859d15da03845258525061a0a1c5768ae305da022447b430d95ca13c454082f1035e0a8438c88391836136420742f399360ffc00c8475193a126c01d42cf95ca130c306842883af2b945408a170892077431e811303ae13c210bcaa10b910776086810b021e03742548217092200ea0b2cae5133635cc06280a10c7503ee15c8ae2819722446b9404f88521fe2013c80d004d00a672d87b8804f1e845df80cb0f2e0b2c17880cb008a077405a80cb15ca01141368bbf0722292c01387970596149454082a10f020c340ee875706461444417804504da1a7457189230722038444a802901de01fc08b848f05061f8454087a30f2e158c14e851109d2103c28b8ba5141e0a0421e8dd3052607fc0b287e70a7a03ec3558703093e0a6c3494029889a00a416e804f081a2ab2165cae5053a14444918aa90b4a33b452c82bb89d231720eec78104da1694288892315ca2aa41c882b7163a36f427840fb808a09b407085a50f022fe44918117091e03ec354834d08be0bcc08585c281971e8418682d9004e1e040ee851101960b2c3c087550646121c57183af0a22032c4918045059e0aec42483830d550aee2d2892315521e0457182d91656169c54683af0a2209b41c8890b0576363419c82a106de1492201c17707cd0e162c988cd090e0b6428989fb16722e747488ca91cf60a2c73783370d510e0e21e8ba486730f9c6e9893c865730242c885630be22cca167c14d02862a8c21e868505262ff2165c2cb0ee50ad64e38045142e213c505869914ee27120eec30d090e2b8c16c85a50d3a09b43c08045056a248c288839101960774022830d056a169449183910f02) (ReplayFast.packedGroup 6 0x38841c8878115c60b5c78687411e6e396c02282d5022a1a546878cef0322358c5f183cb118a161c1728ae5022e2a0436d8a7d07221d0479b859304ce0ae45048767007238340428109059e30744848edd1cde33ac39088c91cf63a441d2835b1d32203424782ca85cb36142b38e9906e2212c40882f300150ade0158ae5022e14441c8878106561b6c16b804506f6306c05089230ace2aa41338777056e045417284f085e724cc54342d587221e0436d82d70eee0e745548aa5153e0ae4504858306e2204404289331212170c27487270d210a260228391067202cc0578ae3058a35b213ac2bf15c509a65408c3083e33bf477f847d0b2100ae015805b15c60b141638a448313000c1a48aa3137a10f4149807104e905ae36787810a222ef413e86630c061364689890880ef011431a869b031100ae0b580770a3200ac24884a703e2103c14087db102220ec4fc41f18656124403b86cf0bb6150a0b1c6cf02c505ae15c8ae282cf156413e407795c60b640f88bbf065612443678ccf00562b8c1d7848707221e0416c8045151a25d403b8771073a04540b3804506561244571878100ee1b3c2b38967185d059e56c81671b422044163816b026e0514286863d1b6624a4148897d138e342454a416b951a2b8c522895f13a6022451f8bd102d631620f8c9670de905ae2ac816a821b0e443c088110a2227e430c821f021a0dc401982c50fee158c1c188f682cf211c43c845b1ba61f6c4c98997021a0b5203bc4ad177e129403b402b89221b3c16c832b00562dc428c84a715c60ebc0b38ae3075e0cac24886cf005614642538b71151a25d41688cc3199e2efc07888111279059e2d38a7d0502103c6678bbf01e2204449e40f196e2147c5088a0b109a21e422d8dd31c0207c43e58dc9180e06b413e89310ae636e2015c6cf05b20cac3c0804507222b8c01580f100560cac3678ae30f0201142568da1058e059c57183af065612443678811151a25d45df8ccf090e1e040228923094a1dc4485846282cf01dc3b88a3d148903c62d380f1147a1dc4134807682c71c944778e1280572b8c01582d912ce1bd2078c2d90b4e1bd41c880450ace34fc0e8887680572efc571832b09221b3c1c88781008a2a34256897509522b6403b839d02ce2efc19584910d9e011457184ad095201dc3c0839d0ee20e445468975075e121c16c893306e2204416287f7005610ec43c81231b4e0f8c149873b0cd219bc20382d5145e23da015c39109522b8c16c893306e20b143fb82c7102224ac4988b6d1912111c3c084910d9e0cac02284ad00ee0e7434a8d0f1a2e2f746c28ad918ea3a645468bbf1c1a333c786874119f233bc1798b5b1c2a00ac07882890c6a04cc0b189c885130ebc2368125103d03c672d8e0d1c42111c3dd8375195e30746758d5b0e521ed445384f9118a161c76e85931dda3ce4617800b070a03c4144838082cf059c3c088110a2212f42e086630aba256a25bc66f07cd0e0600c8ca280572b8c1d7832b09221b3c24382d9142e284450588471ba638045038291086e1c6c015832880ef0ebc1c882d9016a34fc2c183710ea621dc16282c706e6074403b838089531244367832b151a25d45df8ccf15c60ebc2438781008a248c40684a50ee2242c231c78108c604dc0b38aa316660dec1498dda88c71b3c23180e9180e380449e44a5901a248c1c884870d9e0b6405a826714120cbc04289090e7e144450782930d511256499837089232b8c27e83c505b2126223fc391067111f64f289e71c39118e4f682811212158c0ab8b3286b73bb437d8be706b509c61388e6288b721346e9883a88a3285c50a87ff10ed010e43c83b3008621da220c97b130a20ea215ca8b12e910860e086db0dcd10360748e1c86b3281c2ad416f93e61a02014c16f19b5002e67781111cb6388470687291ab6002c45384f9118a161c76e8eed03222d6c70a80c51c5215ac014859117ce1b2c1ac80f08793285c228885e86930514640433984de292a16ac9ed05a90cae3678026861b20ac6b642dd95ca10a408b84c285230a4c148883a85ab1cf414042b58f022a7c52f84b6849324ac4318834843f24cc1bd83e6842f16945548a52841b33f416a41dd94a21d420ebcc9b16b5065664d8dfb07fd031670a80c48323326c6fe83fe825f326c66c410d828604bc33e40fb8dfa1a1a078ceed1cb63884714856b0052325c77e8eff1a4e279c4f287511a5d034e03c810701e1009e2f08026818b2d3421040939b9209f202ecefd1dfe237c2c889e31c35012657183af039d00ee47a8aa0804f2044013402d8a2237e46e6402781f600b40138ae301a6333c3a0804504da1a741c88c85018a3bb47108da10876293c01d8ae5153e3cdc3ae8d8504921d647068c891a1e111c68b8bdd1d321e04288805d012602cc05087f705ae1f8461d81230092193443c844906ca04343cb8a8102c606444af83830ac631620c8c05d1cb60d241ba8caf183a33ac63a800b114a13e4462858715c610ec1c88c891e1a3b741f1819103c21644014856b1c5238545ad8c9b07d2094420f41919cb60d241ba8caf183a33ac00588a509f223142c38c89193a03c41f4807919362d6c70a8e290ad600a4670816482c7000c09b845f042d043616b843b07222be409d818d02c623d45348aa103ba1712069c0270722))))) (q (q (q (ReplayFast.packedGroup 6 0x112422783750e8234b465788c504fa30742c3855d0c7a33ac46485c11cf624c44958e91173a0ff40d6843b19120ebc16b8e4116b62a4c64d83e904a233120d6ce151c5215ac5328b7519f610544738ef51e0a1edc108839f19221d847808ef11dc23b7453183830c3227e4378814910ce06b438041cf99f20e8c0c887a9195e2bd42c388c910220afc0e78d2d01122d6c13e81150aba18f473d8e91173a0ff415d8edd070618644fc81491c110aee2888ae3075e016c2c98e5b1c1a002c77687811cde204415f81cf1a5a38840448b5b04fa1d0470a81150aba18f47148e7b0b8215ac7488931125629945ce8cfb16ea2ce44738cd4835b208c50340e3954a038a0c6c1470582266c5768116828f2b8c5728e41185d00ae2d2878100562b9455486db0ace0c3c6de8ced093e297c52c8aa90b4a13044918b430a222034038819315d20aea016c709061900ae054802b15522b8c1d78e4108ed00ae5718ccf1aae396c2438593075e0bb463a83470f6a343c68b80fb0f76229471085a50f0236147378421005620343b68b2d0ee2194c7868bbf04da0ba47068edd098236344918b430e8200b427c88c50112161c79c8c77185e11642a588c906ea38ec77687490f4630746448ceb1cf6051c5df8511124619bc1f3836f06ce0a340c68aa0828f33e41d1819116b63854714856b035a16444d389ff028d0ba62d284c1124619b42ae89b51a8903c652886cb01e10b962cc80e708190b6e7378791059e39ea16ace6f0b262322167cb5505b62de215bcc9f0bf23272157c08307223122144c189171e24cc28883e6847b08f45d54275881e2c6414041ad9cde398c3c88cb8807700fc085803a831b117c01f832e83130e445da41159c4233f408a417585da0bc46b9416790b6272c4e08175105105762fc85c682af0b5c1c88aac828b2e7459c8ab914ca2d5a09dcd710e6635ba08ac74119d504364478ae482132b8c22683a70c9904165728a81021103ee6a583a081e32fec0cf40ed9a4e215a075cc7d16e9032e72d85931849030e3bf89f90d1103064498166817f1eac2d88e3f0f4215e45458a431a0a248448d8a0b1b71001e3bc87970e42001a053c0df01d6360a03bc16d0501019667c8a51091500ae0058ae3058e0b141a2400b80ca00ac05b800b00b62b8c1768af7058e39044d0831b05d10196572802b00160b0457681168073032c027402b80ca002c01c832b177e1b3c49782af0ad22ccc01585cd0a8501961c880390d9e002c49782af0ad20cac5df8b3300ca055c48a40658d9e24bc2b4899b1666028408288111612286404285428077099c05a80e08073002c01c8ae3175d00e657282c10076147c01c403b801601143d2899a80731b6c005892f0ad22ccc2e68597022e09f2015c92f16be204450c400b801601142cc80b70b4a11fc195802b15ca1b6c2d0859d08520b5c57b837712660e441ab8a7d102200e46f5816a8073204457180390016169416b8af706ee24cc2cc8391016e0d5c0158ae5008a11fc54086db065629f42d0859d08521e04288811702d62bb40a28aa3137a06bc03885890d06095c37b818911ea1c6c21780768073002c2d282d715ee0ddc4998599072202dc1ab802b15ca011423f8a810db60cac53e85a10b3a10a43c08511022e2bb4557816b02862a8c4de81af09e216243b180fa801700ec1bd80f10016148c0158ae5001214645b8878106562b8c36d82d7008a333c21d8da1014e00e45718da1058e1bca01cca7d094e2a04140840f000a1f9c40882c711f630c41e4845d10f201dc32283b50fc21c6c4e2808502ba019439081ad045200e431f40a785ae030c05f80c1014e2b24094812316a2117a021c119093100ee0788a4f0016148c6878c75068e345c655851903e22dc428f878106562b8c0158ae50db63c343a08f370b26396c77681151d32333c710803b14fa129c08b828101da39bc08680b51b0a0bf446285871192010c1a38d1719561eec1ba8caf183a0ae4706404399d639ec7488b9d07fa27ec59c8edd12be010c573410d85ae043400540ed8a6e204426e8429199100ee00580f11b42148c13a82d70f0201142e980ed0fee15242e2813b126600ec0c6427580160b5c08640f18016147c16b802b15ca1b6c1958781022a03c41bd8d1481e300ac572800b001214643c0832b15c61b6c13a8ccf016a25443b88653153e174c2ed80af016603c40158ae50656002c28c878104ea25443298b7115c6333c288851f008a174c05785490c7a384c5df8429155e09f422887ed104e15fa078c63d1212124c5df87e1155e11544f68b8b01e230c213ac00b05ae043209bcaaf0cc609f208ac6390ca60c72086c5d3072215245a1849480732a7c3b8400b80562b9419586db0f020114571828900160adc01c8a710cde045405980af14fa058c20781170a2210ec6d087f7177e1f84408883b052204344fe87d1026e18f413e410d8936302a01cc6db14fa058c207851107221e0416b82d50cde00e4491880d057220d201cc3711096204410f400b856e0a24644844719f204443dd837500562b9436d832b14fa09d43c08ae305ae3c343a08f3718ea058c01c80b5015e02cc2e78d850ace2efc3f08d0f195e3a64086800a80730cac144816318ea32242238cf902221eec1ba85110e521ed46ad88a700562b9436d8a7d04ea) (q (ReplayFast.packedGroup 6 0x14446bb864d1b42002c22482c71a5a051c3ae816314fa0e44207837110b624cc3f68bef0b81051e6968511022e1dfc36d80b505ae2a040c4893306f20dcc2e081470aba13c413e84290fda059c30d4149825a126c1ef4147855608f43974107820e041403c811713360b04576410780f21b6c18781070342001a08fc439087a051a083c5a5133501e600388ab15c5017603c810701e900e67068e210e82086200bc06f1ba9001e003810500ba005c5548748802f2b8c15c800700ba005c5548104802f0b5c02e8117000e041436d8b2d091e052402e86db0072045c0038105165a2b8c02d8b01075e333c04480a106f609f40b08ded050a21dc08f8133002e207a0a4c4f10b662adc40682ca8073001c02e86db029a0e44050817506e20e244088149146e00e20a4c6db1502299c18c896b0efe016c030896f163a1b5c2148561136e15540538705029211c20a6c6db1502299c18c896b022e1dfc445891d165a2cbc214896f0dae15841838555014e1c146b481498cce1c020a3c91d1ad101760038ae3058a0b1c02e41458cde1d320a0ce15196d04160508b8e81f70e6414f405d95ca026c1e18dca80571e8c26740078056001c0a3805d01f616645718e0f05ca18f440882c70bce2b8c5df8511050a035c162855d0f0214fc5168a33014e103c14081e917d235b44dd82a681f700ac0a3865b15c6001c5df85990f021e84275865512b60f1c06b8811086e03ec3d082e50a220b5c2cc86db08522a0453e840f0a620a4441b85e70c8e06bc341405d8056051c2cc87810cc10126499837710162f22015c007028e00ac02e8bbf0eb21d8c2ce85a1085202dc1c882d70e32012202ec02b028e16842ce842900b6001c36d8ae31502045c2788b6b15da06bc57b893310320f1a024cae3074e2044288844d0c9a0e443c083c701ae301c0bb814d050205ac26c8cac80572efc0a38049000e00ac74c87811b0a144402e8f37020a059406b81410c9e35945e0414185ae0e4460a8c7519f20e846448d0f02820e8c0ca41419336164c7378e5b15c61d047068e2118ea0d1c67c83a10f761ea46578c1d19d639ec74887b5114a13e4462858711922e741fe82d71022144478686db0f020f1c06b843701f62d6c70a8cb714ca2dd420a88171dc23b7430c832307aa0f4c70487551b66052453e81630065041602e8f370056266c2c98e5b1b0a31d41a387b5009233e41d087bb114a383427c81471e1a322400386db1d321e045718e6f0ff60f1c6878437074606443d48caf15ea161c46480fb16b604140a082bf15c5050670a8edd169a32dc28982db028903ee16b8391089a05041398083033a20b202ec00715c60e9c2578de512ce2b8a024c109000f2b8c15c80491e6e06340a3802b18ea0d1c3c08d8500ba196c2cc86610f42343c0718f0d09d6333c68b80fb035a396c63a83470f6a345c07d87bb153e0b9474c8665000e2b8c66787411c423c3428882d70b2638340058eed1cde073c4088edd0c96103c15d8032835b33e41d181f080bb051c08b80491e6e00ac0c682d70b26396c7068eed1d3231d41a387b51b0a2b8c7378c890722059471087411e1a017405b85a10b3a2bb438c8429155e1fb45e48edd05d20b5c2c98e5b1dda3a641a387b5149e0ad46878d1701f61eec45281cf09f23bf477f88c513ca279c2c3875111920fa40d642e999f20e843dd88a5039e13e477e8eff118a27944f384250b0e1d4462388c9071606b202ec147031a059478687411c4200ac64480491e6e164c72d8e0d0db63a6463a83470f6a1e046c28e6f19a6343c68b80fb0f76229427c88c50b0e2324174818d0b2639bc72d81650e8238846c28e0d18ea0d1c3da8781028e1b6c6698d0f1a2e03ec3dd88a509f223142c388c901c63c340158c890a22012479b82d715023bb474c8ae3149e017454f8811035a0fa464f8c9d056e17cc36881cf1dba2b1c315803280bb06342c98e6f1cb605943a08e211b0a383463a83470f6a1e040a386db19a6343c68b80fb0f76229427c88c50b0e23240718f0d00923cdc0158e99020a0d7455b8edd0a260172174ccf9074606443d48caf183a33ac73d8e91173a0ff44808b7514ca15ac7148e1516b60b5c0218ae283e3164c7378e5b0e8238847068c75068e1ed43dd88a509f223142c388c905ca14445718811035a07c452886cb00663b720f8c5931cde396c7068c75068e1ed43dd88a509f223142c388c90b320b5c7768e9915c606b40e786cb03e10aee2f38546856b285427b41cf914a13e446285871192144c4fd8b39173a010c74883751a85059615f8ae280bb1d0476e85931c1a002c7768ae31cde199433782b500ba239c6c78f051dea2ce45ce8e911cf633ac60e8caf06ea04644158709055e35b202ec51102ca302443385f70a8d001e17285990f0201744d38006835b0b5c2c98e5b1d32326c3d48caf183a33ac73d8e91173a0ff44808b7514ca15ac7148e1500862d6a024c14700b6038c571818d0db600ac3c08d8519a6343c02486610f4228fc2758ccf0da602244ad40499c1a31d41a387b51a2e03ec3dd88a509f23c34288811715c60ebc02d85931cb6002c74c87811cde32240e78e0d18ea0d1c3da8d1701f61eec45284f91e1a144408b8ae3075e016c2c98e5b00163bb436d87811cde293c15f80890c9a01247108811142e) (ReplayFast.packedGroup 6 0x2aac17e8f0d056a0e7c15587b71e0a0bcc7708b77061e3a6442b89131216349c2d1813b144a26ba208c5271dba2e742c98aab07b323345bb851306410f2e571849b079607d420843cb9022396c6a38c75076e353c6c38add0d6e343467c83a3183205047318e0d1c2a356c64a8f0d1c420d1c0518a47195e30745718741057622c446285871dba08cc1368a150c662a042698de91522148c290859119120f64540826d1bd2119c2148c39153a063c602840f07960a021ecce6f05aa0b6c2c98e77074a0fec17e83d31a4e215c1878ee1060e29bc1ec44118e122f540078b3486ab1d047068edd1cb638846a38b9d184e0ffc77e874b0b22109c4f387d5144a37641aa88cd061e0fe41d2840d91d61c721ffcb9d1dba164c1cc43d98f6e29241088f01073e3bc41558aab1dd90f4e6a385a31c6a1ae21e5c395079307fc50743c18b2603021dbc3471c590a6614c827e87572b9454183aa875b2b945418c00875722143ba407984ce1e7403c41cb9cde164c0e5439b9c42383460e814107350ace0eb814081fb0e4407e429985320aca05fc8eb07120ad477e8eff073e109c05f82aa863b3b841cf830714de0c721cdce1505aa0b6c19c41cb9192072a197c3fb074a0cba099c2b5026504e609c8419082102966af80a51a050e666138f050f6e23345bb85131dc20c24778855287030eac1d0437d890e0eda1b1cc950cd62f4a14ec7f1127e236212cc74116a900fe68c8007007e220412c8ae5155235ca12ccae31a32001c01f83af04b20b14163836d118109665c1888114ce20545fa41cb8a260e0205fcdd906c500fe5718ccf000e0e6c53f8d19007e16c436d889515520dec3f88815017e09643cd81cb160a15d444b82d7073109660038d19073600fc2d888951552290c48d829d101a20543f8894306f6002453f86db149a096452c837d15f60b842ba8399112d0df644a829d126e131c5e6403f999e0b5c68c800707361b6c541803f112a2aa43f88815160a16cc5a48577112e01c41a98ac886af164c1a4c8cd19c60e941ab418d856a0d22099c31d06f903064668ce3067100fe1cd805b07362b8c68c8007112a2aa46e1893f101a02841bd8b0105c202243f88815022e00fc32480c11bda21dc1468133081e06321d5cab51c7906b60888ab503590e6e5728ae312ce30ba1ccc06f06a613121c4c8eb06450c86770830905e629bc15a8320870b119c57e43838b3a18321c0ca0506ad0dde10888eb05fa149c776436396ee1edc7708a6e86b73b8417943599c421d04462435791ce2e7415a8c2706930df4782831c8673144c5ce832f91ce309c191c2b51e0a0c861cf831d8f6e0aaa18cc8b51176283a187ce8d07b10c2620a88e8860f105477b42fd967223a2179cb391ded0ba673e8e9285a339ec46942cb8f6a229a15dc7b511490ad679b87c0855f3cdc43f42ab9e6e21f2153c07109ad0a8e499890306e1087e1bb821e809f013c57240b181622b9214fc4c315c900de225803681c7038c56f429599a62b7a008c011055d06460888190814f1dfc053428998da2b7a126c2590499094600783aa847b03444c040ff81fe18820a6c5a1029908661e08ade8317062c56e4081836e020208ec1c30239083607f87b283e310fc12841e983862e1a0e7c3ad159906be2da866c82bb03444934115841a045207fc3a107fd03863d0859902b900fe07f803f01c106b614a8caa828338340a04195929621720c6c4430d3e217a0baca8b085620020b5c6cf06b1059e2d887a112dd059628789d882c718bc6f7415d8a32179c2f141579ab61ca45d041479272217209bccfb0be2269a013c50d02b9001e0138ae3026e0efc003818710ed04de09b8105028e045c0138ae3075e001c1da8aa91566123c14181870fc104de571802707660ec400380b5026e0b1c43b8a21010104de0058007016a051c36d8ae31502045c15f82b905ae14440b184a70b321e842d68a7d05a2055c26589330aba268c09b416395c6001c05a81630572144415f82d70016009c1d983af0efe051c36d83b503120e444998811174621dc26c828502ca1d9c3ae87690a0e29f42e385f902d5059608b8a810db62acc4038a5f14b205943ad8aed14fa06bc2de41658a2213a43bf8d2d0b8e09f434887ed0c3628440b341578736055a0b1c147022e002c0138ae3075e0ed455485a5156619b424741579022110a0a3cae5004e2b8c1d741078866112421840798612055a013cae3004e0b5c021403b8e522f8a01bc4b50fb9009e0038ae3004e099c16282c71425009e03c81170db6001c05a8ae305720b5c01387690b321d6c02d859d0b422bb457b8a7d09e22044214893306c606bc551816a804f20445718007016a009c28882d7057e051c03c811715021dfc01b80d71ba6002c696803b0aba17041ca84f4807709f421487ed02cd00de57182b90a220b5c3bf800705121b6c53e875702ed009e08382d700f22aa436d811715c6001c4068027093a1694288892316861304038855d15d2166c01d8037078e002c1b38d2d0b160c8201bc77f087a20641f38293051a00da013c5a50db6227c44e848f12ee009c0a6c6550545051e03c81170efe1b6c00380b515c610ec0b9814700f2045c571843b101a1aac554800702e61b6c260855d1aee002c696848f04fa02242784147857e0ae416b8e011022))) (q (q (ReplayFast.packedGroup 6 0x39bc16a82db0b2639dc1d28a1501021fb41fd817b1106322418783d301d9073e7868e5b1a8e31d41db8d4f1a1a33e41d18d8715ba1adc60c81411cc60d1c0518a47195e38847068c1d09c20d642c3822b0406073a157cadd0a0a1ba424784e50dd62e64288880d124613a424d893f0fd60c4c1d382af147628540128e050b1e106c1f082f51bcd0abe3f5880d127e140c43185050a22126c1d38a1508520094702858f0f5e1f4c20d8225055e0f82189c42905a10abe60f8de6839f003c56e8c751ab6073c51d83131a1a33e41d18add0d6e351c64a8d87010207fc64483d31a4e0aba189c63315fd0b4650a84f6855f396c1a38d4701460edc5238d87195e00e46a78d0d19f20e8c56e86b718320504731886b05d213841ac858708222b7a115ce151dba39bc16a82db0b2639dc2898b9d16ee05ea0e7cd47076e353c72d83470146361c2708a47195e0d642c38adf15ba1adc6868cf90746356c0408c890c66285464a8c190282398c01c81ff07a6349c43582e908223bb41aa8dde801f003c0e780b5016e2b743c282948403302409b892b0b85073e00780b515bd05ee76e8ee1060e29bc3db82ab06ee0e7a007c00f15c502fe17181ea801f0ae4007408195ba18cc50a85230f5a134a012ca83142a1fc431984291399003e571800f15ca0ebc16c896708e5003e56e800f004a2b8c05f817b039e03241c8808305ae0204384849b06e20b1c43b870b0fc2369c46b831306022c9c1008342839f1c2424d81ff1056073c1d98876839f196431784dd0fe229fc50a812d0876288c1ef8e05058e2bb40b1870b11ae155c31a8ac282f702040908876817f2b7c0d986e2804b073c7768e5b001e085463a83471a8e028c1db8a471a1a33e41d18d4f15ba1adc66c8be300722b8c3a08e211c1a0aec45888c50b0e3b7410187850456073c571800f04063c3456e864f0f0a28547768e5b042a31d41a38d4701460edc5238d0d19f20e8c6a786b719b22f8c01c85110e82388470682bb116223142c38edd042e29fc3f881ff0c3a3a64644817b0ffa233428980bf001e080c56e879f001e2b7430e826515c606cc4158a1505ae020c1c88c51164a009424c82af09a502fe6c28c130282398c6718b9d184e02fc4358d27175e1ae46f883c0845739bc2c982d1140a0e941e58d851112304c74c8141175e2e747318c271cee23ac5bb8ee104550f2e56e879f15ba193c4b2839101062c920bdc6290d5e270c0bd8686855f1f8431a8c6e817f3bb447587fd0cb218bc26e82171d323b745bb80bf1dc2022402d8a6f1de2058c52485570b223c02115ca6f055e0e7c1558f0d0f6d080e56f82650465073e571800f05ae073c24c41ff8fe228544088882821717f431f400f95c62b740078adf0cb2042c0ff8a150405042e56e800f15be1e7c32c8785052a193c2ce822b001e2b7456f864f0a221e1414a8ae309360e9c1e588670a361acc63187450a8e10f409885bb07be204408543cb801e2b7c56e878516b22a7c55282950b3a1e7c0c58659142a18cc5408acb085237a4129828105ae0e443f382a310220f244e6422b942a375a108c633142a0842101cadd15be1e7c3c282950c9e16746eb41ff89360e9c511843b07e210c20c7cc1918260fa409ac7d518b5042e1498aa2801f2b8c24d8add001e1e7c085843b025a07d41158767154a2a7c50a827b1a4a18cc56583b5063e094c40883df052219da085cadd001e1e7c32c8d4718ea0edc6a78d5b1ac62b8c72d87411c4238341a380a30576291c45888c50b0e3b746868cf90f0a1adc28887990c9e0e8c64a8e99072e00e4085800f026a2a9454f81fe826b2b7400786591306167409a8ae3074e003c56e89830f321e7c327818b0a221e140c782d7030e0b140c48811058e21dc50f8933050e094457686350c06156a09ac62f00b610a4058410b9cde164c1688a050a262e741018f0d07961da416b8add0f3e0e9c3a7864312ca0e440428045054630543e6882d01de03dc2e18877069a08a4085813487973bb4266864312ca309c0428391008a1084077427b825a10ec1d38b35086206ec1f7422b8ebe2b744c1421189da12aa101cadd05ae1e7c327818b0a221e144c18af710220b1c1628933030e287c13d87e1031e0a1c6378aed0c6a136c33141ff95062b74327818b0a221e7c32c8a150e9e18cc3f88acb0d4e13b4214852f139a15c418f825304560a0435a89ef040607fc3388839101628320c7cadd0d4a374c631400f95c6126c0c7870903ea2f540078b34831f2b8c1e58e0d1c4231d41a38d4701460edc5238d87195e30746ad8e5b0e820aec45888c50b0e3b746a78d0d15ba33e435b83a3192a30640a08e151cc6105456e823304da109c56e8ae3046609b472d87411c42383463a83471a8e028c15d83b7148e22c446285871b0e32bc01c8d5b1a1a33e41d186b7192a353c60c81411cc63c345418edd0a4e2854319899908ce37a42698c89152214841e984291a4e2a74435818f05d21ff42d788cd07f63a6428982fd16ee3b841838a6f0f6e08441cf8aab0555109e50a863308ce347426944159cde0b5416d85931cee0e941fd84151dda309c786823308432a0456e8633142a3bb41368de909a62a444e48591147a0e2220ace0d1c4230740a08e1505b6396c7318e6f1cee164c1fd8edd05aa0e946c38add0a4e) (ReplayFast.packedGroup 6 0x1d745cd8a9f154a126c0c382d710ee010c09281bb076631bc0fd863515021c4c38d80850e721a444c54145828a2dca09acc8918ea0d1c6a380a3148e359c09a81ad082b04ec643418d822a0632106cd4719f20e846a7820d071610366098ad107f7351c60c8c13144a03c213dc00304f50e663a58ca3081234f21a8c2d7093636fc6fa827e83170d4412b40d99dba3bb42c98e6f140a396c7318e7707f6309c46483a5073230345f3840d01b21d041fc818b18f101b6208806d06a20b5c173c29305cd104624d806d06a20b5c1924409925e24cc6ae42fb9ade35c435f8b3d0e720bea09ac3471a8e028c5238d67026a06b21cbcc95055905c66a38c890222353c6ad8d6318ea0d1c0518a4717c60e5c0b886ac87a7351c64481111a9e358c63a83d31826238c0028c5b07e31f5435643d38222353c63a8d631826238c09d82f0808f0afc571403d807a01b414584c51952011a156cc8918ea2f5c0b882ac87531b9456e879f1a490e3e05182ba8217327c64e87510bf6042a13dc74104f504ce76e8ce310d62e745bb8c271dc223ac5378132831b38545028e29173a15ac653818c86b3034437484f0865f0a4c03888bb06490bfe17f827c8467193c119432191e21a1218dcc8309360f8c65e8cde86132b8c15f800e85ff1fbc27b41f79cde398c16d81f682df14a40b78af0831b23345bb8513031909ee429818b9a8e1d2c2c880190611058e76e8eed173a309c1fe88eb056a0e7c15587b714de3b842c98b7681cb351c63a83a3192a0392007c00f15c62b944b38386812f19641158162801f003c04b818b04f60c8418d8ae3072202d440881bf00c224bc56e86590dca1e7c1d48baf0db20bfc5468a1500b6286c2aa8a2b14310c8604b818b0dca2b743cf805b17850c6e56e864e855f204450c418b812e003c13d82af0f0a24bc288868d03162b7432786590dca1e7c31982c1009e10a418f8a0d0ed22f7c33887d909f50bfe3728add0f3e28544b28b1508522c9469242af812e2b743cf864f0f0a003c13d8951125e144434686e50316196432d8391142a18cc4b28a1b058210a418f8045141a03dc33884fb0fb20a042f98d90811f2b74115808f13610a764a4874284f70ae457142599c4233f412c82b90281097645e8c0283ef39dc19741ef95ba146c4a081b395ba285431984d2806f0e3c01b418d9dc206320b8c2b71c69007660c818f18260fa400e82b71915047e13280b50ad9025e04b8ae281332ddc19040978572025c56f81b30511025e00781f5001e026404b8adf016a047c1368232823f20344978511198e2b7428282af0c662a041608a1509a62b2c6f4851b14320c5c0b889e909fe167c2af84a11805025e56f818709360bd405a831b062a0dcc162823304ba09ac1638877143e1f84092809703ed026615c809881cb33fc07283d28133003c0fa8adf013207bc67c409981320204644409998ea0d1c6a380a3076e291c6c38caf1c42383460e84e106b21d0446385931a9e2b7456f80b50466099435b8d0d074630640a08259119a3b746ad8c95001e0264406892f0a22331c08f85a31a4e399467183a504da3c34282839105ae2aac13d8e6f1cee340450a82c1150218cc0bd84e51bd2134c18784ef0a360bfc0428a190faa254c416427b801e20344978511198e2eec14e411f944a0e9c24d813b15a22cf408f827a853b2a0c4458add05820a744f483168133003c0fa800f074e126c56f82d70312061c05a831506e608cc43b825d04d6049404c427b80060f92110c3a709360e8c1f48cf916ce1f5421d83e483df126c0f741f58fbe27e46b541ef83ea09ea007cae3001e2b9416c8ae512ce1352007cae30572003a076c95f1565003e56e800f01da0fc42d28923101a1e14327851113f212f41f381ef14e6381a0fec7f305ae285458a84b304f20cfc56589c9069a11b4001845f0442049c0fe43238dca36ec44c809112190c2664a8a250b450c1e77183070d920c2419143f181da1b9456e879f001e193c28889f9031622b41f7c78505ae0e44538837110220124576821e87970b5c24c437796ee32ec364838886ab1e7c3c288ad15da187a101c435182210c2076cae301da2b7c57281bf13420f1410140ed81da0ae4571418d860e0c240c643438fda220c70f40ed81da2b8a17ac2d703110bc63a886ac81db03b456f849b03ea08fc5a081bb10ed03b60078adf15ba27e428880ed0a0a248c406874d174a2f244c78979132613243ca878d0f260bc40df8b4085e313942c6842c81db20440078add15be03b40df83af1bca2a34170849b12be18cc20281890b7224cc4c3899e81db204456f800f05e203b40d9828885e3003c56f82f505e103b656e865112be2b7c54080b501da08cc4f484e504da13bc0a8881305ae06244c98933133d0bd60c388fc85e30b5c56f851113f206244998b41131e2d72076c87100920bc40c4400f95c6003c0e08c2f001e1b9457182b901d90abe375822b09c903b60768ae284571fb418940ed95be02d400781c1039e03b4044800f0dd62b740e081cf01da2b7c27289e90a4235042048203830e21da0e7cadf047e1802076c20315ba073c74c8505101a3c3472d8d4718ea0edc6a78d0d19f20e8c6c386b7183205047318e0d1c2a0d1c0518a47195e388460e84e106b2161c56f800f1dba356c2728c95055e)) (q (ReplayFast.packedGroup 6 0x351c63a8cf90742353c78687850a22126c069825d13fe01744998923081207ea02ec25d13fe034c72d8309008e06943728ccf19f205c401c8e211c1a30746ad874118ea0d1c6a3838f01460e8452388b1118a161c4c18d0f1602164c1c88f0d0f0a14447768edd0b8612f40fb8d4718ea33e41d08d4f1ac60e8c1c883d31b0a02d402e80f1072d07de70a8141018a04dc5f387a3187e0172062ce5b1cc6233406281f684bb034c4088309008e06943728ccf15020b5c2c98d4718ea33e41d08d4f1e1a1e14288849b00da06b44998923126207ee17a87311d3236144b7877d033e0a6c3d18200835b14440c580d5019e186c27840d39022396c3a08e0d18ea0d1c6a3838f014633e41d08a4711620c2402381a50dca333c71088c50b0e164c0b880391a9e356c6b189831a1e0e8c5808a8105ae3c343c285110936322477683af0112259c08386f5152612b40698e5b0e82383463a83471a8e0e3c0518cf90742291c4588e21118a161c2c9817100720e8c16b8d4f061206943c2851109363224776843d086e01b4662818b1266248c49882f50e623a646c2896f0efa067c36f8c190f46080470b87bf1a4e06b2069c43101a624cc491893108120bd43988e99033e36144b7877d06c60ab407287a30402050469381ac81a7259c1d7881105ae0e4418481a50f0a144424d85c3097a17040388d07024a0ee408e8c6f011607ec149863502fa20e4069840f04fe1ccc5fb8c2c835b398c4358ce307fd062e3c285110b82100c1f3895b0c5614e40a78714818b085c74c8356808f062c160892f06120694062843b025a2e6c54f8aa509360b5c40880431502011c5bf875915ee2bb418a82870afa18c41ee8ba313ce278c4ee8de913ca1a44140850d154622ec2df4047861206940628da102aa361416b80431ab604d46578811031624bc0238b9b153e2a9417d8259035a04dc5b4856511762a8c2c841ad8e820c240d280c5008e388463a83471a8e0e3c7068aa91b4205546c284f9118a0b5c0218d5b026a32bc60e88c7150220442c9818b035a3a647868b9b1dda3b744668339140a39bc3f88885093624bc3c284bd04ba300c6cc831910f223e451142fb9b0a24bc1848d4718ea0d1c2888785052a300c6638d0f06320e0417d8b52835b24bc085418b831624cc4958b6d018a07c424d8309034a3684023843b149e2aa474c8f0d17362a7c5528c891a8e31d41c884090b260b5c17a873115ee0a8c0218d85016602bc3fb87850fc230ec54088791446041c20f81ad1a9e07a414d813718122f9c2e4879705a50ba605a8d3a8537356c6b18e5b061204d465780390e82388463a83471a8e0e3c70684f9118a161c6448eed1dba0f0400e8e630cb20504687818e83d32a044998b9b154a28f40f4811d0c6a0d442dc800313c6277453c89c883170c24062810b0936396c0d28da1008e293c5548e991e1a2e6c54f8aa50b260b5c40881551b0a010c6ad8a81053616842ce8b7f0eb210a400e8efd026e324c28882d70b7e01c41698be7081e062a14dc3090876293c09681a50f0a0b5c2c98e5b1b0a0c2409a8caf00721d047108c75068e351c1c78e0d09f223142c3849b19123bb476e8511052a17042e18d0f00e204dc1c0808b0182353c7318d63032500763a08e2118ea0d1c6a3838f1c1a13e446285870612356c09a8caf007223346448eed1dba030419c8e63140a050473782111a1e0e046a78d630039064e0c7814082ab02d413382c71965042e0d283af00b628f451a8c2110f22044658873b05262a8c64982810f0a12f2062c309034a2aa474c8f0d153e2a946448eed1c1a3b7463a83471a8e0e3c0518cf90742291c45884211b0a32bc57a80c5125624bc72d858705ae0afc02180391ab60f4c0a08e630216031418481a515522a9454f8e990842361416b82bf19f2010c54082c50f0a14447868b9b075e016c4b382951a1e24bc72d8d5b07a605047318c75068e351c05183a1148e32bc01c8e0d071e22c457a8587093624cc18481a519123bb476e839108121cc42c982a3033e233467187f701ca144c5ce8c6f1a4e309c31a886b11d62ddc7708a6f1de22924780813717ce05542e4410b87823bf477f88df13ce042c5a386ad0b46349c43582e902ff164c4668162818b14440628811061210840d282c10f0a365c4ad8b9b153e2a940c985a115da10a4143860902fd064e28884e90b82170c1ce8403032605e20bfc78505ae2bdc5d189bf1b123644207831882f3144418c88bd1166218c41484cf0a9a278414d817902fd03162108d85061206945548a9f154a396c0628e0d18ea0d1c6a3838f014633e41d08a47116232bc57a85871d323c341848c891dda3b742c982d7057e010c71080391ab623341e981411cc603046718efd1dfe058c21289e7021621ac1c586ad04f7349c13d8d78818b108418481a50f0a144467c8aa917362a7c552805b0b82170c0af8071026e20441708e0d18ea0d1c6a3838f01460e8452388b11b0a32bc57a8e5b0b0e126c18481a50f0a144474c8f0d19123bb476e8593175e356c14a83d31a1e0314466851311ce0afc0a08e6319c62e746138f0514923c047788ee116ee21ac69380e5003211d4528845f081e095a210c309034a2aa4210893305e9100e288840288430c240d285110ed21e142e1881109d20e4418481a50ed2) (ReplayFast.packedGroup 6 0x18402e82d11a1e0e8c069818710ed00b60088309034a011c01e8da1058e0ba4016843b10222b9437287a11502038201ec04715ca0c240d286e5002216643c285ad007a24bc1608075128a142c214895b04fa204406c403d861200f408c8498807b0c24008804715ca0e4466780690936069401e8119093101a63a08e211c1a31d41a38d47071e028c67c83a1148e22c44628e5b0b0e126c6a781a50b5a1e142888f0d0dca1e842cc8a811dda3b746ad85d700c2358c045805d00d2285468783a31022034c28880b51ba6087c5d2837081c304b42cc87850b5a1f3c2eb866f01160a4416640d98c122862069cd85043232bc2068e99073501a64088be880bb351c63a83a11a9e356c6b180110b32011c5728a810f421b9428887850b5a175c03083470146291c7768edd0fce1fb4034810300ba361432d85491d3232bc687840907360e8c1fd408b90c2103c081807d85a61712034c7e70fda040c02e85491266062201ec5ad0f0a144437287a10b32175c311803d09ba202c4b58e050fc6342a023c04715c6259c1c3404780220c240d28ae3175e011c49786e50f4216643c285ad128a142c2eb88111431011e57183090022011c6308da10a8230841d78879175e06941768391021607a403e404795c60ebc0238e6f0612069417683910022333c044805d00d2361405a8267037e08e40c481070ea61b6411d8373175501f63fb82a280d30044244859915021e843728ae3175e14443c285ad0bae0184667808900ba3a642c98e5b1c1a31d41a38d47071e028c67c83a1148e22c46ad8d4f1ac621bc2c388c91e1a3bb476e8caf007228141d28b9d184e23ac7828a491e023bc47708c0d0282304c2068a250746343c4c18633142a148c51e81ed0681018677e8eff07322794001828102060b4c2e4405d8b5a2aa431c80d1179d011e1848011034a1b9407087f112962b8c5d7827700ba0184023405d834a1b945718baf0c4609dc1768489057e022401e404785f201a201ec6e501c215e43f8894b0b3214442d684dd04fa01a415385570cba103c408825680230044571402b882a0fa2008c01115ca259c617401195c60c240d280110056011c01e85110f0a365c16086e5009e044c407814d008a11fa01ec1a50f0a046402d8c0300e20b1c43b82f700f900ae18481a50dca0044160892f008e14443c2868d12b6044c6d8802b007a016c630865e807b013c0668283110e3684659402b80220b0418481a50dca011c3c2892f0a221a344ad851d150200ac16081a50dca1e1449785110d1a044c4ad839115020ebc02d82ed10222534601865f0f7a062c1188a27152601c4083843d048612b43eb8d07021e34dc637402b809e203c2d08185031613a43bb87a30f2e05e200ec2c10a021b944ad851d0f0a1444497804f0756203c2d0818514ae22dc41c87770f2e00aa008c30900ba1c2400e811900220c3200ece5b18ea0d1c6a3838f1c1a017418481a5003a05cc6c284f91ab604d46578af50b0e169474c805b16fe011c52782bf007200f402e8309034a00740b98d85057e011c02d85a10b3a10a454086e516d6201c2d28e9916fe079c527812d0936351c63a8347042202c453a8f0d1a1e0a1c2be8631070208943768385065a2cec2888d4f0cf209b43d1879714161e244f7881110ee20d4033886701160d843a5829a807b36146a3834718e23c3468783811a9e358c069401d80ba1c24184801d02320044186401d803a00f46ad8d47061231d41a38047034a260c68783811a9e358c78687851cb61d046678e211c1a0e3c09a88b1118a161c02e81e7149e0364384815481b33614339835d195e195401c80d31d320514247829315660ed40a440d39cde164c5028c891dda3b746a381cb02fe3bf477f8e77084a064c731401d8612069410b8e990fe200f478687850a221b945408ccf00ba1c240238a4f1cb6164c0aa8d850efa19cc4b7835d0f46195433780b1003a0ed477e820110f2204463d893107cd00f66ad8d47061231d41a38047034a260c68783811a9e358c78687850a22396c3a08ccf1c4238341c78135116223142c386e51502017438481f1149e04b424d8c89075e318461082e1011219346588107102236144b7835d058e259c32f844f05260a3c20f8caf031e1e8c3378285028a0fa401c814109f60a4446b8e99126624c41298635007a1c5c2bb80d8804333e463a83a31a8e0e846a78d631912034c00c86cb01e2322c010836317ad034e63a83a31a8e0e846a78d63072d017624d8309034a017405b85a10b3a034c08c80111056060c18687e100020a2c4ad827d082215f40ae8c8302623702069c309034a01742d0859d0852016c3728a8119f2011c72d8e0d18ea0d1c6a3838f01460e8452388b102e22bd42c38d5b0612069416b8af706f20dcc49985a10b3a13c42d28e99016e164c786851119123b7415f82c500720b1c466851301a63bf477f8c9313ca1d441c586ad02663bfc77e8423102210f4130806d0c36328c13e8bd91a2104ce0998d85030e258461d841c82673bfc77e84251c423bb470683d30282398c13d813281a7396c0b880391c1a31d41a38d47071e028c1d08a4711622bd42c38d5b0b42167427885a51d32164c77683490396398c05888cf028218c438983d30eb6361202ec30905ae010c1848047034a1b9466782d70b26)))) (q (q (ReplayFast.packedGroup 6 0x227c52a40fb80ba03cc4918ae315ba1b944068deb01f6042a087c79f0c6628544e4410b942a257c54086330f3e37a462c40fb858e20ac715402b9912351c63a818f183200ac60940f98d5e18543278d9a80fb179403e40f3846e0192078c785124627e428889eb1a8903a615f8a9b001d01965718065185d01de4fc8511097a34f427d88ff0fb601dc2dc40e19056020c1c88e2b01661fa206cc9eb15d903163618032811721ac69380e51bfa022a060ceed0d9229b204cc4e509ba155a045cd4719f2356c35680f90dbd01a64f48b6f046501965718baf075e01740328069034a333c6f28a8d05c202243d086e5011616643c289f9018219843e78a3f12b638642b982a718de341a034c06500d20b84021406d8dca1e144fc851102ee19fc4ca89971312183c4c78aed110e24c41ce8aa510221e5c41d840704a62384267406980ba1224032806d034a026415f81f51cb6322467c8c751a1e0e8c0628d85003a0504731817100720ebc6f282e11c1a388460e83471a8e0e3c05183a1148e22c457a8741118e02246ad8e990d9221442c98a93095a3bb44668ce312be016c5ce8f0d07fa239c0708489075e01740fa8de5151a0b840d289f9066e1fc4408818b00d224cc033832910ee0f5406c40e19cde303465d8f0514923c047788ee307f2215c69380e51a42348c00c84750352068c237835081b331bc31a8c40818b017403283af034a026415f8de5151a02244fc80c185ea2044499805b03150266032805d034a2ebc045c7850b4a17fc2608923075e27e428886e5199e0224406840307ce37ac25f895b02da37940a78a8d0e2d01b6032805d0a2206943c2864f15ae1a3c3c2864f13f21444264860f13ee1e6437283ee80cb003c15f8ae280bb2efc008404782c6149c032403d8dde226c401401d98ea0172008c0110a9601b400e804700220c2408483090022007403680991b0a351c63a8cf90742353c32d8d0f074616643c283470146291c657803d1d32396c706838f11622bd42c380c101161982060c0d70b262b8c0608e6f1e1a1e142888e5b0b32149c40882bf007228145ce80651cee398c0a08905003211d4528821f06a1022e184801101ae01b45cd830915c60b5c04581190931022e00e8ae31022252c008806d0f0a144424d859904ee1e84541808b052236cc2f2802e81332b8c1d3849b016a365440881bd05c6019c3e68d93020e035c034843706620d2c1a7833508a6096c5c8823880db0694184406985ce0c92032cedd07b10076571801d18aa004200ec0110612042400e405d841a2d9c034401d8936017403280110612026400e805d093601941848011150601b200ec05d00ca0c2400880c1003902661e38511125e10f404c84831079026616b8391182a034c288892f0f0a1a341d3843d086e20642418ce9052622ec0988c0307c202dc1c680f280db2a94288892f0f0a1a3428e844d074e1f5c06b8811103212046748249106a13a414988b9117622bc4ad813104a60c841f08d890836065c6ac4065861200440328ae5185e07140e6406580220c240848011061211341d387d7087a31d4032809900ba031472d8e0d068e351c1c780a319f20e8452388b11b0a32bc57a85871e1a1b9416b85931cde149c3a08edd102203046678e210086356c1e9818d1d322a0449185a5035901a66a38c7519f20e846a78c1900da01a2069c44d096a03ea062ce5b1c1a31d41a38d47071e028c67c83a1148e22c4184801100ca02646c28caf15ea161c786805d05ae164c73785271dba2aa40608e99057e00e402188cd140a356c2898b9d07a60bf40a082b5181a0c7204cc1871b2901b607480f080cb3c3472d8e0d18ea0d1c6a3838f014633e41d08a47116201946c28caf15ea161c02e82171d32144424d8011061211341d38c890a4e1d0476e859305ae0e4437280c11022026415f83711c4200e402188cd1ab6144c1e981411cc6338c5ce82fd056a0e7c15587b71e0a0bcc7708b7710d6214c49987d701ae301c40c806d106a0a4c433886902562cf414c83f10b4502661848011058a0b5c40880c10b263c3472d8e0d18ea0d1c6a3838f01460e8452388b11b0a32bc57a858700ba1e1424d8c890a4e3b7405b80b3052a0c346878d5b01ae333c1b283d300da00e43988141119a067c731851301ca338c6938b9d10d60262060c2c5068a00340e64065861200442c28074804300840748a2500ca2f5a03ac18710ed019667c8c7500ca0bc2034cd4718ea33e41d08d4f041a077460c405d834a0c22023c009058224bc28887850b5a2d7c28e85490d1a13cc214827d0bd617a44ad8609081e040c3f387d90c7e35ac40489f30e2100b62f3802c807b16b42cc8aa90ce618e2016c51919b9004616b8ae3061200f4008804715ca00b41d883b300b9018672d8e6315ca03140608aa91d3101763fb8499034a16b41c888110dca1e842eb82c705d21e1428887a10b3215043e782a3096d00f601683b30932004418481a50b5a1e142888811008e2b9437287a10b32175c01e892f1622142c50c403d8022011c5728309034a0e4401683b107661fdc4088ccf150216643d086e50f0a16b42eb808b007a1fc410b819506e2174c4998548807b351c63a8cf90742353c6ad8d630e8238847068347071e028c52388b1118a14441da8f0d1dda3b7472d849b0b0e) (q (ReplayFast.packedGroup 6 0x2bb40f2819d0231037e11f881105ea01244fc87850a2201d41438aed043e2a0406f414587060622010cd471912343c0108adc825727e43e8874681d32ec43ba4099813209f2034c06915be02d40748ae282372e741fe810f99760e22075c42905fd029663a8d0d01d501a6611800315ca01a4052810f0a221e3c36a892315be245c2e080b50df2303c117410f80d2248c3c78511025602940018ae50daa14142a78e4b15c903ae110814c814b312c56e4069851203ac6c38e0d18ea0d1c087811b11461eec15d84f9178a3b7435b85110f1e33e456f8ae31e1a02941da8e9900062b946ad83750daa2a0c657817915ea05147108741016a307463488c71a1a0e8c64d8b5b1c2a05041678069021e046c075800315ca2a0c36a878f014a25ac0a482a1062215dc4f44149821e000c0528adf01d602d4634863315ca25b4541817f155e15dc5dc822e80d3396c0708e630a2603cc5ce817b0c3a25ac31981ff01f632242c88d27078234bc7768b670faa105c24d8069170a0f9414981831031051615f8ae281d70a247378d871c1a31d41a3810f0236228c3dd82bb09f22f1476e86b70a221e3c67c8f0d014a3a640018ae51ab60dd436a8caf15ea03ac15f8ae281d738843a08c1d118e31a468683a319362d6c70a814105aa0b6c2898b9d02f602045d980eb181a3224693892f1a5e04d45b382b717ce0e6c77689a917e20aba08dcae30f4e0b1c646410f98d22b72052c289023605243a08e211b0e383463a8347028a029445187bb057613e446286b70a221e3c67c8f0d15c6043c76e8e9915be000c5728d5b06ea1b545418caf075a05e46348c1d1cb6343446380390746038464d851316b6050473180f3173a05ec07d8999142a1fc40ff86331a4e32244e684851a5e2d9c3ea831b087a14d40c1858082370a2473781490e8238846c38e0d18ea0d1c0a280a511461eec15d84f9118a1e3c67c8f0d021e3b7474c8adf00062b941ba86d508ca32bc60e88c7031a322405a8c691a1a0e8c0c88b5b1c2a050416a82db0a262e740bd8c0d1502299c160899b1026054c08d89e9062205fa0c6cae50f5a28543028aaf0129029656f80b5039d025636a8acb0e4e1c8453e856f081e2a04277852304d2029428685e70a8e253c2ec86bd0129052615f8ae2828b31a456e410f821e2f1456f80b5039d043e6258adc81cf23cc59a40978d9e1c8c3158a7a8007000c0a280e715c6043c0a4818f031a022430685ed012e2b74005818a831f051402d8148831b0afc571414995c630ba087c007070e2a9451e8a35175e2b74367879f021e0bb42448404821f043c02d87b10c662854286851b0e4e1c842dc8cc10d46088c4f785c6828b137c001814915c6039c0a28a35147a2b7c1d782370f1e14443098aab1c6e324c032867d087a077c1f141499022063428880030f1e2b8c0738145146a290456f808918d202d41c882ed15ba0a8c09a84e9081e20d450a824515ba1e3c51a8a3d148228bc0a4828114e62bbc28d85470cce27a442c85f70aba091c6bf418d857e2b8a0a4c5ed0e690516571838681cf0514073814900b6260a0a4c1450292039c0018add000e17b40058ae300b602240c5c60d022e256c13e8aaf17c9024e4bb88110656035c69680928313078c56241858db61e7c53e417783c6196436e84dd188637ba073ccd102ee051400186d501ce29f41368be1045d039e0a280e7150205240018c690daa05dc56f82ed0f1e14444088185030604d20c2cadf016a18cc50a840f135e0e54507853d03de0a020c1c93312460bd20bfc5110f1e2a0436a892f198e04d40f7828082f315c43928b6281cf2b8c1dd8aa681bf039c06f8ac713f205b2081c861081e040c701417798d22b720b8c3e908f5058e54586330f3e382a0a2cae3028a26820aece6f0b2618da0a6cc75076e28c464d8c9f193a2d9c2f981aa82930afc57141358ac61c942a8412b8aba138a089c93911a236e2085cd6f1ae21afc535873913dd03ee4358ac081e7164c67140e18b262332001c00315c60eec55340678e661cda001cae300060f14170813280cb2754629400389fa26840798003169e2a34571806505c2017400ac2bf10221b943d0813318ae18d424984b10bbe357a001cae3000626841e2887700ce0052060c95d0751000e1708ae300ba0e4407d810b102203040018deb125e24cc1b882c50fee04741a840c180ba1b247768e0d00ca03cc07d80e1021631846c28a4f15c605145a784fd022604ac6878d4718ea0d1c1c08d4f1ab6358c0158e15026a32bc7108c1d02820b6c2c98e6f0e820e3c4588af5118e232474c8b9d07fa239c25684a31022257c0f88b7d15c6293c6448f0d0d923bb472d8c0d19763c1452480c11dc60fe4083887910ae33145738d2707d2125a095c6e5151a128c256839112be07c4170879f0c660d7c50a8b1f03fa0d2c1258d75086a1f5a085cd7d001d03865718145169e01744af82e101e6019453f810b01c21b94408814906760cdc4978933126204ac19488770526315c31a832d0b72374c50889d111c90526079805d1022016c170848d169e0cdc08c414585c20f14099c87700ce341a095c0af0f8d04662888785133e0cbc2e04113857e2b8a085cd7d001d03ee02e80f300b6019455480fb18c21b943be845707ea2034491851113f22eb4274881b0492) (ReplayFast.packedGroup 6 0x2bb42ae8a5f14b21dec2e0892b02dd00ee15f87411c42000c5728069002a004436d8e0d18ea0d1c56e8d0f000e0e043dd82bb0076293c02085990b3a16840b98c891b0a13e446280b10eb229fc2148c011cb6161c0628add007620ac02140c58c0e052c2158caf183a040c5ad8c9b07d2327c15b8511022e16ec062410395ca042400386db02ea002c7768f0d153e2a9476e8e0d1c2a050403088111dfe237c50e844301ff26ac49c816a818b2bb4557866281630afc01d8069008216842ce80150022000c058803b15ba20ac02140b195ba2b940038429016218c436d85dd14b2297c5418b05018a2b7408440c580160cb450888111942232c2214041802a004403482bf1dba3a640018ae5008203fc5528a9f1e1a040c0b28add018a00ea0b2cd85000601a456e800715ca29fc4cd8e5b18ea0d1c68783810f76181c65780390e82388470682bb116223142c387f100163bb40c581371132202c4b587e30782162404b8e6314b232240a0813902e22d6a089cae514fe14440c5889910161f8c2c48a1d08860a0452c8a0b127219ec2a385f515e1040e56e803b1056010a07fc00300d200540088add000e010400580e795ca183416e80cf0315010e02188f310ed010e1d98876807b2b94142803d076a039a020cadd021200ee2888add002a00440348007057e000c57286db0082002c08b803b016e16742d08aaf05ba2a9454f875907220b5c15184e901fe0b5c56e804281ff05d408984428077000c5728069057e010478680150022045c56e80070fe2002c7768a830e52343c63a8cf907460d1c1c087bb05761d0471087811dba3a64706860d1336062c5578e5b019e2264177896b0f960b744028aa5153e296409b80bf0f5222c44628587027204f404b8c8901fe00ec01c810315ba0b5c02141038782356c73187c317ae050204bc7f10f02025c0818194827b34846918abb1a9a1b344f784bc8273305c3a88a0b0a8902fe63a8191193632241728d4c8083000c5728015002201a456e80071506144415f86db0f020e9c0b28aa5153e02fc2ce85a10eb21d8c09e8add008204e209ec14b0fe2045c214817508562bb455784dd100a236c3f1849f14b20c8414081430cf624e42214061859e164c0304139858a0c3205fc015002201a456e800700062b94306899b0272059454185110f0202fc00a801100062b9403485110db61e043ae881101ae16ac0c183e6817f1fc408b8aaf02f610a413e84dd100a236c09e86ff0b8224cc05f887682732b7413780150022266c034800700062b943068165089a0e9c54185110f021fc408b8aaf02f200bc0bd842904fa137434188db0722020c16b84b91b661aa4616845f066604e20bdc7810caa256419584ea805f001c172894b012e00ba0bccadd000e2b943068117155e2a9422685110f02098c3b380d7157a0114283868104921b34363842909ba0da44024165802a000c008806915ba001c0b2859d0b420b720b2c069000600540088add000e2b9428886db0c1a024c06b8899101629d40d88ba9049213ec41d88650306038c55b8368826f14443c08efd1dfe04dc10089e713ca384c20786c50501055605a8267047e08e20a9cf0d1cde164c46481491b0a0b5c74c8e5b0072281408d8c0d0282304c6b180431ab5052616281548267296c4fa878a821f03ec0a440f9824220ac43b40df8c1a2a0c4af806519ca0f6c31886f1155e384c62240c5816a099c0d3401d95ca29fc4af8a61110a162200ac2d7072201a44fc8511002a02dc38c84bb0189005616b839100d20054327878501f227e40018ae5003a02d43cf84ea818b0b5c5768287026501de54b8ad70d1e003a00ec51106e2204410f401598ea0d1c56e8d0f07021eec15d8e0d01be361427c8069018a001c6a38a47195e2bd47378e99000607d472d85930b0e232400e82bf007228145ce83fd002a2b740a9801c802b3bb43648f0d021e30340a08ae51502001c6c28a4f05ae31d41a383811a8e353c09980430766356c00a8d63005500760628e6f18ea0d1c56e8d0f07021eec15d8e0d01be361427c8069000e351c5238caf15ea07d472d85870b2623246a787851d32000c5728cf907460afc01c8a05173a0ff478686c912be2a0400e82d715ba04f4099401d9dda043c6068141120a007400c84751912166403b893306a104f609e8250818b031416b8add02a6059450b8ce50c6a04cc2178c5682cb031416b864d076604ca0a9c2d702660efc4ab40c5800601a406f82bf1e1a2b9454186e503ea0b5c2c981e31b0a2b744fc87850a223a640a2895f12c61fc4576808b018a2b7416b8042818b0084776844d102204cc4aa813d02622c1c284846902ca0264062408b95da14442d6814c8043356c67c8d0f18ea0e8c64481911ac607d472d834715ba0e043dd82bb1c1a13e47108741118a161c3038caf0072038401081411cc603cc5ce83fd01160dda0a6c94b15ca09f426e8575133a0a9c40988d5093e0d4c1978327126613ea0a4c0f301c22e741fe86c9021d0466572803d0cbd030e30c86e503c62b743c285110c1a256c06184eb03320cac583850717e5024657286e5012228dc68f40d981221e1406c8ae50dca024432f40df95ba01a40018ae504ce02d411c80df15ba034c226806905ae02d440882f500920de40c18267047201d41438955027a))) (q (q (ReplayFast.packedGroup 6 0x7d457180030012259c5724009800600f402e800915c600740e080150fca1fb41aa401580062b8c4b380110b2639bc00a8e5b000600f402e800915c600746c28c75068e351c051800f1a1e0e045238caf007228144af8a8100ca353c3a08e21071e383427c88c50b0e23243648eed1d320704786811b181a05040148a4f0a221e140158ae30d923bb410a81528057356c6b1802b0b321e8403e87cf0cca00b4408803280530b5c67c83a3081a24146b1801908ea356c22f8207164500760dd8074802b0afc571400995c6000c4b38009003a003c084400998aa00f4540804900ba000c0e0851113f201cc0048d0f0f3e18cc1aa8ad50c9e31fc6f485308013004402e81f50b2639bc72d801d0092361463a83471a8e028c67c83a1148e32bc01c8a050e820e3c70684f91c4223142c388c91d322e741fe8d4f000601cc6ad8d63007a003c4b189f90a223c3416b80d318aa04cc1d1840d0282303418380291a4e126c408800900ba07d44fc803d003211d4528801506a1002664a80e50b4632246b7813b001207640ea8015008230cc268404995c6000c0dd81bd10ed00f601e81a5001d00f60018adf037606f415e40299cde032a008cae300ba00a400880030382259c5754021800607140e18c34803b0afc571401195c6000c4b38010802b24cc288878500922bb41f34011807a00a402e800303822b940998a8300d2078c008879f0646196462f8053154a2b8c07c895f0c6628542768acb153a2834129881108810046571803d1b0a31d41a38d47014600a4034800f1a1e0e045238caf00ba01b400e8e5b00722b94541895f00ca3c347768021149e1d04710838f1c1a13e44628c1d118e353c0f181331d32000c0e085110f0a27e44b18aed02322a9400885110fe22b9454185ad05ae0052008cc890022000c0db81b510ed00466ad8d630056050473180111a4e012c50b89d307b61d444e789d10de20fa45e985c30b461afc4f7404b8c9a012c1e68811058e021c10f82df03d501b6034800f00420422020c2d71ade35c408581d903b6086c129829701ba095a010c069007a3614014805d1d32000c0e08ae303ea3c340108069007a00a4007805d000607045718811058e0b143858ae503c6258c576851113f20364571878515060e9c03687550caa0f1c2d5809909ba0f3c1eb840f021a1ac441d40219dda01042c982d7004206d424c406d95ca078c541806c80e706d41e54069857e2b8a029c5110f0a27e432784c900ee31cc27540418fe22b9453f895f03c614443c289f905ae022c32981690b5100f600181bb00ea2b8a01dcae501d2200a014c029057e2b8a014c1a5001d00562ca814c8007000c57140119cb6043a001c00300d200540088ae50f3100960768ae4802b2b74034801100062b945548217000e01744af83f50dca2a04559842d113e00540aa8bac802b03c4288878513f22644674401180e600ec15f8a1500062b94034803d153e2a9432c801500221b6c3c08025000e0e4416b8a810f3e18cc0208053054620440408083007a00941c882d700062b94034801500220afc01d80730f3e010402982a3000e196401480af0b3216743b1831312ca2fb40228208815f0054008806900062b9401d87810db60a52041c9c9030a1ec46f48bd1147225b42148721135e1904062855d04261712040c50d143633043b185c680a718cc3cf8a8105ae2c541c8843b142a196436d80b7015e02cc3f087a7102221dc46b812307c6014c04087f30fce0cfc13c820b13ae117a040c88313822b0c1898a390ab1010616b8b1507220e9c162882d01060e9c21d80af0166235c20587d6804b00ec50a80690cb2000c57280150022009431784dd01d616745b0402580062b9453f801500e610ec034803b0cb2004436d83a70c6600940208072804b13b4214802508360f8c0988401141a137470283d080e7000c5728069002a00443c0803b0a22193c0c08a15007a1b6c07a800707220b5c08f80f505ae00ec034800315ca2c541c880150022001c2a7864f0a22060450a803d153e2a9436d8781105a020416b83910c9e1b6c3c0879f0b9e01cc1b8408195021e7c319808103662bbc3d88de90b9e0c7c022872710220dc4151852901ee0c0c18086630bfa2bb46d9411f8f3e18cc04081b30b9e0c7c0228811054603dc26c8a73081e14f450740f580062b94034801500220afc01d80b18cb2153c26e81810db607fc0b180c50c1a10a40588dee818b1674576842901632abc3f1408f8582365c6f7408386e20c1418183011b4e341a039c2d707220e9c1398083097220b418283030602341c581813f0832104c12f82c9041e196c0398830808304840204043937e327201ec00300d20054008803b15ca1e04638800300d200ec01e8ae50ebe260a014c6330f3e2a0458a8391142a196436d875f04ca2c9440880430052268c04782750ae61c8c38f4029872202d4132804305ae03d408f8027150209d41468b4b08be2f6c014404385ca078407a403d8076285401e806900062b9400a80110db61e040c085110c9e153c1c88b1515021e7c1528c7112e22bbc61f8183164a2bb440881350cc501064158876807b01a401d865900062b9400a8011000e29fc14e8041007a10ec1e3403d8c5e084414f803d0851010657286db0f021444327854f053e13744b5842919da) (ReplayFast.packedGroup 6 0x240bb83a71506000c0e08a150c6613b421480b1153a10ec20d83e3026208f450684dd1c0a1a0c5944001801e1d047108e0d00121ca463a83471ab60b2c56e8d0f07021eec30388b1118a001c5728a83002a000c0e08ae3002233e40a28edd000236146578c1d118e00842ce801d154a2a7c3b18759029600ac776800b0fe2045c0ba8029155e3bfc46f8a1d01fe2172010c00f0e82388470680090e5231d41a38d5b05962b7468783810f76181c45888c5000236146578c1d118e0054572800715c600440a28edd19f20e8c10b8e990c1a266c0718f0d1cb600e400e8a9f00422d6c0a08e63005a001c00a800f15ca085c74c8c75068e2b7468783810f76181c0008d85195e0024541899b1cb600e4571801119f20e8c07181451dba1d047108e0d0e52356c16588b1118a3074463860d0f023c3400e8a9f00422d6c0a08e6301e62e7407085130a4e045c01782fd155e322415a817b073e10a413e84dd055620143f187b714b23c1409e82f31dc203ec6938d2f0ea2009c60b402d9dda002c09b83c0805700240038ae51506000c0e0814b002a16842ce800f028a14443c083a70fe2045c214842b02ea2bb455784dd100a1a0c46d87e314b20c841408143028e19ea014c00f001231d41d180150b3232240c88b5b0282383470a82cf000e3c3405b8ae5042e3a646ad87810782399416b839100c2349c38c88110ad2362453389b91a5e029c021402793e6276c36088651ba1008600380150012000c0e08c751936064405f8d211a46322449d86750f421c9c69c401d800e00540048003038228dc16e4001802a001c00480010b3a16843b482dc80032b740038ae51506005400780090006070400e800915ba005457180110f02035c40880010ece060c201400195ba000c0e08009002a001c5718ae5002218340498001058e287a00ec00b0316039c4b5875d154a2a7c215814b003900460088add149e003c3a08e211c1a00243948c75068e356c1658d0f07021eec30388b1118a001c00a8ae5000607040108d85195e307446380270b3216742d08c89022e0b742148aed155e13743ac83ad0fc610ac3a883e903ae040a013c00f0e82388470680090e5231d41a38d5b05962b7468783810f76181c45888c5004236146578c1d118e004476e8a4f000e005457282171d322a0c306899b01c63c346bb8e5b1dda002c01c87f1022e062c0738aaf113225ac54f80970fc6201409b8c8914b20f0409c8e6307d20aca010cadd002a05cc2888ae5000e00243c0800f000607040108add1aed0086005818b01ce060c4b5875d154a2a7c0af842b003b05d408940118012005456e8ae5001e2b8c0998511000e000c0e0801102922b8a008c091154a004457282d714c62a0c2ce85a10ec62bdc3ac8875102224cc0a588130c162a1a008c0c3142e113400580de800f004400181b9001200540038add004e0044243800f05b2000c0e087810f3e173c3278181003a002400a800700062b7400881c10f021e7c2e7864f00b600841148bc0803b152c50a8633143620443968479151a1ec46f4873f13da26bc3f383950792270a008c01115ca002400a800715ba193c3c080030f3e25440144011801200540038ae5004e2b743cc8e990006003c5718bc51e1a1d047108e0d18ea0d1c1db87bb05761adc6868cf90746326c3d488b1118a055c60e88c70a2239bc3c085931192007470a814104b20b6c0088e771cc6153c0478e5a803b2b7435b83b71a1a33e41d18c9b16b600746c24027804e2b8c4b38002804f002400a800715ba2b94013818515c6000c0db81b510ed00a61028020804f009c57180030f4e0b1c385402795ca002400a800715ba196401588110012003c00a800715ba2b940138ae30cb21d3c3cf8003038218cc5408de900520e9c21d8e6f0b261d047108c75068e0edc3dd82bb1c1a361427c88c50c0e32bc60e88c711923c340428cf305ae285474c8391012a20b464480a516b638540a0825905b6004473b8e631cb604b4185402b805616740048015000e2b7400181c1004e1e0414a402b95ba2854214822b018100a65728a810c662854531895f0a6604340a88611155e0d0a013cae315ca009c00181c7039221da013c811002a003c0048007000608b411480210eca2a0456e86330f3e28540e084ef012a37a41c88085161603bc0c18027008a09d2010cadd0c661e7c50a8b9307221a84022846a802b000c5718adf058a0b1c50f4011973a011a007c2bf15c5002600180090e562b92004cae3002200a43cf80150cb201740048aa902661694406800f1246000c0e08021000606f40dd887680431df45b286570d2e1a2c2478919126a008401d84e70b1a27c4411883b12e625fc3b7401180520174008895f1502019400485a5101a248c02e85110f0a27e41f34011802a0024007802900562aa42d2802d0006070402e844d157e0044095865e805b000c0dd81bd10ed004600a800f00220024406802915521694491839100ba04cc00181c1113e246449a802d0efa14442748b0109ce1e245e3803a805b07040df8079151a00ea015c015001e0024554805d0266169440689231bd614443c284c113f204ac02b8b010bfe100c1f38535097e256c0b68615113e053c2348919032e1b0c421883f0a7628a42c68714805300540d2800e802b0afc571400980ba)) (q (ReplayFast.packedGroup 6 0x40018ae28003000415c8ae2800b001c57182c70066001403782e112ce341a002c01305c212340e180048013090402540078f322b92002cba715c6001401980030209001601c8add000a0414019400595be1b943cf805b155225ba001c015000e001401c88a10dca000a002c00515be2f2c0dd81bd10ed001600a8007000a2a043728aa90076227444f8bce800f00540d286e50012010c58080a102c203f40028a81058e0b141b38e4700de001c0d286e51502026c43b811d04fe21cc1a6804c800f00ec44e889f17590016064800505ae0032002c015001202840218b01000a090411c81bb007d001616b801f1a8e002c67c82b1014632240888a471b0a32bc2708d5b13be0694004801500861b944b7879f1a1e33bc01088bf01422c040b080fd1946001476e80071cde0ae470685ef0032396c5ff80170b260044542828f192a281462d8057074a168c7108d27191e09c4435885702ba0c3c007400d802a010c4a3801500121dac055801b003a003403f8e48803b005400f8009058e21dc0928da300a1006e00a8009008a2034579400f85fa0d6c00740198dca25bc40687970f462a044458af3123a14743ba893514ae2bc445c824c800f002400a8043034a2254567849b127e22545408a43124a0d4c3f88d1b0055001600a803911421b940018a8100320ae400f88a1002a002401c8aa912de09b405083910e1e058404d83af101a1224176837f08da128c256836710ee049408e8c6f000e1aec6f6827f0c6a04046328005010a05f438b84311402019a00cc9670db100565728967070d002600481c1002a1b941c34015801207045e5400980122a345408ae505da0aa41e2809b10ed002648b8911002a200c0048917122200544018ae5003201bc1208041007d006656f85b30b6a10a2004cae500122cb456f85b30851005601c8adf01360b1c16283c300b6372a005c00b15be00a45e581bb037a21da005c01515ca00a400d8add00160db41638019003a005462a401d942a032403d809b07860aa467a8a8d0fda1b8200cc01b0c662b7200ac01b15ba002c064874e8017002c372800b038202141b7836d00522b94016805f104a21da005c029005a006c56e80c90f3e2854042836f06da00a40058029050a21dc00a828510ee054406a80bb01a200a4127801b15ba0324319879f06de0d9c1b682b910222aa456584571502006443b8825005100660128ced0f06127c11383b51b4e0a4c00e8a81123a297400c401d81b600d200ac82515c9002e005801d159600545408159136225744b68460803b2b7450a82c715ca01ec6a4887707860a1c0138cf480333284507400b98aa085c0148c550dca2a04554801b15ba1e7c1b7836d003a2574005803905862cbc4b380188017006c56e801d12ba02141b6836b105a00a462a86e515022aa43cf836f058a0b1c011803b121e392412a8961006e0ef4005402380362b7400e895d00523154372879f06da0b1c011888b008e243a011c01b15ba00740148c550dca2a04554808506da0dac3ba849f121a0e9c16282c7143e00fc01183a7058a0b1c50f803f14460fcc62b40239446315c1fb833c803b02141b6836b18aa1b945408aa9057e2274044803b005e1dd41da849f087610c400e83eb14450076540803b0eea127c19e83ed1445006e00d8ae5003e00a4412809b10ed006e014801d0dca2a0416b849b003e093c037837b014200c40f88327069e0d2c22f812700b2008c0248b371aea006a01ac06f049e00bc3ba803b076a127c511805900d500764c68391005202844458aa9007a00bc1da86e515021dd424f803b0876007c09683df0526093c5a88a2300a603f413f888d0252016401a801d12d601c40638b2f161224744068af3010a283c42284d7035e013a01ec2c70052263415c809b078624bc4068c6b007a24b4507886900aa028407e827f023a21da029c43b025a26b45114051848201140294019850e18b42db8876802f11d400c8016809b126c59f8326807300e457182b9000100e64b482ed037e2b8c1d7847300721b9454080b503422b7411a8a27057212bc3198de9009a0afc571404d90220174026840f135e0e54028405d801206fc12081f880a32b7450a864f141e14f418b404d8c4e1ccc38d4039975e2b8a017cae51502362a011c051009a07ca00fc039005d006e011801f0036093c09381f3043a1ec46d64057857e2b8a029ca1f0725012e04f86008093008c00f819b02b5011e0048bff088a0a2c50f404585162ffa01bc26b006d002e1a7834b0015010e55487c4808306ec61b403f858e0b1450f887705d6018c056400395be2aa4001403d984202346584039801200fc56f403395c60ae4000402f80020ae4571402d80122b7c01f8add0151004608a886d19d5003e0078011073d00260168add00722b8c01982ed020a00bc05e8877058e002201cc969006700b456e8ae5006602f4082403395c60b141638de2805f074c04e402d807e2a62015c815085100a657182b90001004600882aa8043304c05c8020804f1fb44d84021825e26945db88e28013004c0e88008803b2b940668358802b033c06a822a80233c145cb400f9e1a0ad2005c20315c500261be8ae4800f041c571400382ce2b7a000cae30002000c16382c50e150006571800312ce2b8c5728015001e001c00086590422) (ReplayFast.packedGroup 1 0x28187000221dc57140018002027c544800303760022002c0010142000456f8a890007000c56e80048007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4800000a00000802000200000000400002008a008000020040080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4800000a00000802000200000000400002008a008000020040080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4800000a00000802000200000000400002008a008000020040080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 42, 53, 75, 85, 87, 91, 101, 122, 157, 173, 183, 205, 207, 231, 234] 0x4800000a00000802000200000000400002008a008000020040080000000 hsat ?_ (by rfl)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 37 ≠ false
    have hv : Q7.OrbitH7.ext p d 37 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
