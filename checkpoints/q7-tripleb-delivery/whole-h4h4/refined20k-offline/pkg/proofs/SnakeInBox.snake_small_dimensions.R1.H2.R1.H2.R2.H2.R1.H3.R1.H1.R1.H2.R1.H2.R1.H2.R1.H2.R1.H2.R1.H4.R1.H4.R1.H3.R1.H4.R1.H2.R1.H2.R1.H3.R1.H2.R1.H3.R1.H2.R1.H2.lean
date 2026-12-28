import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1622bc568a9)) (.fork (leaf 0x1aa1d42a845) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021fc3783f) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1d232463889)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xba16c2681d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13a2644a893) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xf61cc31853) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17a2d4598a5)) (.fork (leaf 0x1b21642b855) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x19a2b44688b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1a233c4784f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x87)) (.fork (leaf 0x14227c4e821) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xe61ac31823) (leaf 0x12589a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1762744d893) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1be3746d85b)) (.fork (leaf 0x106a0b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xae15429813) (leaf 0xf61cc35863)) (.fork (leaf 0x1da2b45582d) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 90 [89, 94, 82] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xbe15c29817) (leaf 0x11a804))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19224444809) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1be27c4d897) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1be17c2b84f) (leaf 0x123816))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16e27c4b893) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b235c698c7)) (.fork (leaf 0x1ea1d439835) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1762b45582b) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f22e45b899)) (.fork (leaf 0x1b61742d81b) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1d239c728a9)) (.fork (leaf 0x15e27c4780f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ae35469893)) (.fork (leaf 0x1021c436869) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x19222424809)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17a2744d895) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1358ba))) (.fork (.fork (leaf 0xba15429815) (leaf 0x1be36c4f89b)) (leaf 0x15e2ac5388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1822c457831)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x102131) (leaf 0x1be36c6785f)) (.fork (leaf 0x12622c41803) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1d633c668cb)) (.fork (leaf 0x1d61bc3584b) (leaf 0x129822))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17e2844f897) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xc217c2b84f) (leaf 0x122814))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1aa2d44e895) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x7e0dc17827)) (.fork (leaf 0x15e2b4558a3) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x16e2cc4b837)) (.fork (leaf 0xc21642a819) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x15e27c4888f) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c22844e891) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1a631c61883)) (.fork (leaf 0xde1a433863) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x17627c4d88b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfa1ec3985b) (leaf 0x110619268))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1da2b44682d) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 88 [87, 96, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(up h 111 [109, 103, 47] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1962ac45883) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da3346588d)) (.fork (leaf 0xe21b42682d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1021842c821) (leaf 0x124818))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1422644b889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1ee35c4b857)) (.fork (leaf 0xee1cc33857) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1b616c2581b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1a228448889) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1e61ec3a873) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xde14427847) (leaf 0x13a2540e815)) (.fork (leaf 0x10f1a5) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf21a433849) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ba36c6689d)) (.fork (leaf 0x102a03) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x17e2ec578ab)) (leaf 0x1de2bc4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1622bc56831)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x2022043f879) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1d236464889)) (.fork (leaf 0x1d61bc35863) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xba1542681d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1aa2744a893) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1aa34c62855)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1422741081d)) (.fork (leaf 0x1622a453889) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x16a2cc52835)) (.fork (leaf 0x1b21642b849) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1de39c53867)) (.fork (leaf 0x15a2744680d) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1be33c6384f)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xda13425845) (leaf 0x610a212422843084)) (.fork (leaf 0x1822844e899) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x103163) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023c4688b1)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021e434839) (leaf 0x10e615428))) (.fork (.fork (leaf 0xb615429813) (leaf 0x2023fc4087f)) (.fork (leaf 0x17a2b45288d) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 88 [87, 86, 24] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 90 [89, 82, 26] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1ae1dc2b847) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x11e23445883) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1d636c658c3)) (.fork (leaf 0xfa1b43584d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023f4768dd)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1021842e859) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1be35c63857)) (.fork (leaf 0xf21dc39837) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc214427811) (leaf 0xde19c27847)) (.fork (leaf 0x1762bc5588b) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1b617c2d81b) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1d239c54869)) (.fork (leaf 0x14224446889) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1b635469853)) (.fork (leaf 0xee1d439863) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ce1bc33827) (leaf 0x12781e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1f23d4798e5)) (.fork (leaf 0x17a2844e895) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf61cc3583b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1ee39c5b8a7)) (leaf 0x1de2bc5582f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1101b1)) (.fork (leaf 0xb215c23817) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x18624c41803) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d636c668cb)) (.fork (leaf 0x1d61ac3184b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x17a2d45689d)) (.fork (leaf 0xfe17c2d84f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x16e2644b893) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ea3746a855)) (.fork (leaf 0xf21d439835) (leaf 0x105e04406))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1762b4558a3) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1b617c2e85b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19e27c4788b) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e234467851)) (.fork (leaf 0x10a16f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xda14426845) (leaf 0x18620c21803)) (.fork (leaf 0x16629c51883) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ce1dc34867) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1b627c4d81b) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1be35c4f897)) (.fork (leaf 0x1622bc5588f) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(bitC h 23 1 1 (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e62ec59893)) (.fork (leaf 0xc21642b855) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19a2444688b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1da3746684d)) (.fork (leaf 0xe21bc3582f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023f460881)) (.fork (leaf 0x14227c4e899) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x17e2dc5789f)) (.fork (leaf 0xd619c31823) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1de3ac678af)) (.fork (leaf 0x13e2744d88b) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1dc33837) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xee1cc2b853)) (.fork (leaf 0x15a2ac5288d) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xba16c2a84d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1a625c49883) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e635c69893)) (.fork (leaf 0xf61dc39853) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ce35c678c7)) (.fork (leaf 0xf61bc3686b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23d4728d5)) (.fork (leaf 0x17a2744a81d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x17e2ec5b8b3)) (leaf 0x3b8580af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1622bc56891)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1c237c6789f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1d232462889)) (.fork (leaf 0xf61bc35863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1822f45d89d)) (.fork (leaf 0xc21742681d) (leaf 0x121892))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1aa2644a893) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ba35469855)) (.fork (leaf 0x1e61ec39853) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ce2bc53827) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17a2d459835)) (.fork (leaf 0xc21642b819) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d239c638a7)) (.fork (leaf 0x19a2744888d) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1be33c6584f)) (.fork (leaf 0xde1ac2782f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x79072)) (.fork (leaf 0x1822844f891) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x2023045e8b1)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023c4768d1)) (.fork (leaf 0x1762744d88b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1021e43a839) (leaf 0x10de14426))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023e440879)) (.fork (leaf 0x17a2c45682d) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 88 [87, 86, 72] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 90 [89, 94, 26] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1762d459893)) (.fork (leaf 0xae14c23817) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1da3a4728c5)) (.fork (leaf 0x19226444809) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1b633c6588b)) (.fork (leaf 0xe21b43584d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd214424809) (leaf 0x10ea1b)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1822fc5d89f)) (.fork (leaf 0xfe17c2781f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1ae34c63897)) (.fork (leaf 0xfa1d42a835) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe214427849) (leaf 0xba15426845)) (.fork (leaf 0x1762bc558a3) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17e2f45d83b)) (.fork (leaf 0x1b617c2d84b) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14224447889) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ce19c31827) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1ea3945a8a5)) (leaf 0x17e2bc5582f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e22c457831)) (.fork (leaf 0xee17c2c857) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1be36c4f85f)) (.fork (leaf 0x18622c41803) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1b6334658c3)) (.fork (leaf 0xf61ac3184b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1be2844f88f) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1822f45a89d)) (.fork (leaf 0xbe16c2b84f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x10e195) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ba35462855)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x105603262))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x7a0ec1682b)) (.fork (leaf 0x15e2b45588b) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x16e29c4b837)) (.fork (leaf 0x1b21642a849) (leaf 0x11e80c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e2344678cd)) (.fork (leaf 0x10716f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x12620c09803)) (.fork (leaf 0x15629451883) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xde1a433827) (leaf 0x12681c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xfa1ec3585b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1ba3544e895)) (.fork (leaf 0x1622bc558a7) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e62dc59893)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13a2444688b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba3346284d)) (.fork (leaf 0x1da1b42682d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023fc70881)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x17e2ec5783f)) (.fork (leaf 0xe61ac33863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xee1cc2b837) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc214426811) (leaf 0xea1cc2a853)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x120810))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1da3ac658ab)) (.fork (leaf 0x16625449883) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b635c69853)) (.fork (leaf 0x1e61d439853) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16e2a4538a3) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ce33c638c3)) (.fork (leaf 0x102169) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x10817b) (leaf 0x13683c))) (.fork (.fork (leaf 0xb215422815) (leaf 0x17a2ec5a8b3)) (leaf 0x3b85f0b015e2984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e22c4578a9)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x2022043f841) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x19e334658c3)) (.fork (leaf 0xf61bc3582b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x14227c4d897) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x17a2ec5689d)) (.fork (leaf 0xfa1742a81d) (leaf 0xced96242))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16a2744c895) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ea35469855)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x7a0d416825)) (.fork (leaf 0x1622a452889) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17e2dc598a7)) (.fork (leaf 0x1b21642b819) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee39c53867)) (.fork (leaf 0x15e2444788b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1de37c6784f)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x640a813024043084)) (.fork (leaf 0x1422744c821) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x19631461883)) (.fork (leaf 0x107163) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x17627c4d893) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b634c6589b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1da2f45688d) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 88 [87, 84, 120] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1762dc598a3)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x19623445883) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1d636c6584b)) (.fork (leaf 0xda1ac2682d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1021842e821) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1e23bc738af)) (.fork (leaf 0x110197) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe1dc39857) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xda1ac2684b)) (.fork (leaf 0x1762bc5582b) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17e2ec598ab)) (.fork (leaf 0x1b616c2981b) (leaf 0xc758723e))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1d239464869)) (.fork (leaf 0x1a224446889) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e635469893)) (.fork (leaf 0xf61d439863) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7a0d40e815)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf61ac2d83b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x17a2ec568ab)) (leaf 0x17e2bc5382f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x16e2d4598a3)) (.fork (leaf 0xee1642b817) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x2023846f8dd)) (.fork (leaf 0x13224444809) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d63346588b)) (.fork (leaf 0x1d61ec3584b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1be2844f81f) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fa2f45689d)) (.fork (leaf 0xfe17c2b84f) (leaf 0xd259d338))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16e27c4c897) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ea3544a855)) (.fork (leaf 0xfa1d439835) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1762b45588b) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1b61742d84b) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021c437851) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1322240c809)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1aa334628c3)) (.fork (leaf 0xde19c31827) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfe1ec3985b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x17a2ec4e89b)) (leaf 0x1622bc5388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x10d1b3)) (.fork (leaf 0xf21642b855) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x19a2744688b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21bc2782f) (leaf 0x12c828))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x85)) (.fork (leaf 0x1822844f89d) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xe619c31823) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1be3746d8d3)) (.fork (leaf 0xee19c2b837) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xae15429843) (leaf 0x20238440861)) (.fork (leaf 0x17a2b45582d) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xba16c2a81d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1a62cc49883) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61dc39863) (leaf 0x130830))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a232463889)) (.fork (leaf 0xf61b435863) (leaf 0x128820))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17a2744681d) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1da394668c5)) (leaf 0x2f8580af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(bitC h 24 1 0 (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1822c4578ad)) (.fork (leaf 0x1aa15422815) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021fc2f83f) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1a232462889)) (.fork (leaf 0x1d61b43584b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1822f45d8ad)) (.fork (leaf 0xc21742a84d) (leaf 0x121812))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16a2644a893) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b235469855)) (.fork (leaf 0x1e61ec39863) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ea2f45a8b3)) (.fork (leaf 0xc21642b849) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee3a473867)) (.fork (leaf 0x15a2744888d) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x19e32c6384f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x5d03a)) (.fork (leaf 0x1822844f899) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x2023045e8b9)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023c4768e9)) (.fork (leaf 0x1b62744d893) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1021e43a859) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x2023c440871)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 90 [89, 94, 122] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1762d4598a3)) (.fork (leaf 0xee15c29847) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x15226444809) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1d636c678cb)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1be27c4b88f) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1822fc5d8af)) (.fork (leaf 0xfe17c2b81f) (leaf 0x123896))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1be35c698c7)) (.fork (leaf 0xf21d42a835) (leaf 0x1328b4))) (.fork (.fork (leaf 0xc214427849) (leaf 0x20230440841)) (.fork (leaf 0x1d62b45588b) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1822e45a8a9)) (.fork (leaf 0xbe16c2981b) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1d239c72869)) (.fork (leaf 0x12223c46889) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021c436851) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xba1340e80d)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1ca31461845)) (.fork (leaf 0x1ce19c31847) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ba2744d895) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1da394568a5)) (leaf 0x15e2ac5382f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1622bc48831)) (.fork (leaf 0xb215c29817) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x14622c41803) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x19e3346588b)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1be2844f897) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x17a2ec4e83d)) (.fork (leaf 0xc217c2b81f) (leaf 0x122894))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ba35462895)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x131832))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x620bc1682b)) (.fork (leaf 0x1762bc568ab) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ee2dc59837)) (.fork (leaf 0xf21642a849) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19e27c4888f) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1c2344678cd)) (.fork (leaf 0x10116f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x11620c05803)) (.fork (leaf 0x14227448821) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1a632c61883)) (.fork (leaf 0x1ce1a433863) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1b627c4d88b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1b632c4d85b)) (.fork (leaf 0xfa1ec3983b) (leaf 0x110619430))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1e62dc598a3)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xb8569236))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1da344668c5)) (.fork (leaf 0xfa1b42682d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x124898))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1de3ac738af)) (.fork (leaf 0x1422644a889) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xee1cc33837) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xb215c2a853)) (.fork (leaf 0x1d62ec558a3) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1762cc5583b)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1de3b47586b)) (.fork (leaf 0x340580a012223846010) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61d439863) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xea1541a815)) (.fork (leaf 0x15e2a4538a3) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ae33c638c3)) (.fork (leaf 0x2d03a03c0700d219832028) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17a2844e81d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fa3746d89d)) (.fork (leaf 0x104a07) (leaf 0x115623444))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1de3ac578ab)) (leaf 0x3b85f0af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 52 [51, 50, 56, 60, 20, 116] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1822c4578a9)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be36c6b89f)) (.fork (leaf 0x2022043f861) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf61bc3584b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ba1742a84d) (leaf 0xce595242))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea35469895)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x14227c1081f)) (.fork (leaf 0x1d22a453889) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ea2d452835)) (.fork (leaf 0xf21642b819) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee39c638a7)) (.fork (leaf 0x13e2444788b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x19e31c4784f)) (.fork (leaf 0xde19c2782f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x2402803004003004)) (.fork (leaf 0x1c22844e899) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x18e31461883)) (.fork (leaf 0x105163) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b62744d81b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021e42c839) (leaf 0x134838))) (.fork (.fork (leaf 0xe615429843) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17a2b45282d) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 88 [87, 84, 96] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(bitC h 48 0 2 (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e62d459893)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xb6565234))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x13623445883) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1d636c6588b)) (.fork (leaf 0xfa1b43582d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023f4768bd)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1822fc5789f)) (.fork (leaf 0x1021842e851) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1e23bc758af)) (.fork (leaf 0x10d197) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ee37c6b897)) (.fork (leaf 0xf21dc2b837) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xe214427811) (leaf 0xa213c2684b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1b61ec2d853) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1e23a4728c9)) (.fork (leaf 0x16224446889) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xde13c1780f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x19e324638c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ba2844e895) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf61cc2d83b) (leaf 0x114621440))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1622bc568ab)) (leaf 0x17e2bc5388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x1ae1642b847) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1fe37c6789f)) (.fork (leaf 0x18628c41803) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b63346588b)) (.fork (leaf 0x1d61ac3182b) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17e2844f81f) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xbe16c2781f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ae2644b893) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1aa3144a855)) (.fork (leaf 0xfa1d439855) (leaf 0x106605262))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1622b41882d)) (.fork (leaf 0x1d62b4558a3) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1722dc5a839)) (.fork (leaf 0xba16c2981b) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13e23c4580f) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021c43786d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x12222408809)) (.fork (leaf 0x1662ac51883) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ca324628c3)) (.fork (leaf 0xde19c31847) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1e634c59873)) (.fork (leaf 0x1b62ec4d893) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfe1ec3986b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x14227c4e89b)) (leaf 0x1de2c4578ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3643c85d0b61682cc51032)) (.fork (leaf 0xb215c2a849) (leaf 0xba56d236))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15a2744688b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x14210410811) (leaf 0x1da3344684d)) (.fork (leaf 0xe21bc3384f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x5)) (.fork (leaf 0x14227c4e891) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xe619c31843) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x17627c4e89b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xf61cc2d853)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xfa1742d855) (leaf 0xca58d240))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1de3ac6586b)) (.fork (leaf 0x16626c49883) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e636c698c3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xee15c1b817)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x19231c62889)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021fc3d877) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1ee3cc5b8b3)) (leaf 0x3b85f0b015e2a85302e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 89 [90, 91, 93, 81, 121, 25] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [8, 32, 80] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e22c4578ad)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x2022043f87d) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d234464889)) (.fork (leaf 0xde1ac3184b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xfa1742a84d) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x16a2744a893) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1aa34c62895)) (.fork (leaf 0x1e61cc31853) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xf616c1d81b)) (.fork (leaf 0x15229c52889) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x16a2cc52895)) (.fork (leaf 0xf21642b849) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee3bc73867)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x19e32c4784f)) (.fork (leaf 0x1de1bc3584f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2102202402803004)) (.fork (leaf 0x1c22844f891) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x2023045e8a1)) (.fork (leaf 0x2c43883906a0cc19031842) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023c4768b1)) (.fork (leaf 0x1b62744d88b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1be36c698cb)) (.fork (leaf 0x1021e434859) (leaf 0x10e615266))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x2023f44087d)) (.fork (leaf 0x1da2c45682d) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 88 [87, 86, 120] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(low h 49 [50, 51, 53, 57, 33, 113] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1ae17c2b817) (leaf 0xb5563234))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1922a444809) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1d633c6588b)) (.fork (leaf 0xe21b43582d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd216424809) (leaf 0x110a1f)) (.fork (leaf 0x1be27c4781f) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1822fc5b8af)) (.fork (leaf 0x10aa13) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1da394668ad)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1be35c63897)) (.fork (leaf 0xf21dc39857) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xbe15c27847)) (.fork (leaf 0x1d62bc558a3) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17a2ec598ab)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x11f88e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1d239c64869)) (.fork (leaf 0x16224447889) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1b635469893)) (.fork (leaf 0xf61dc3a873) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xda1341680d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ce1dc37867) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17a2744d81d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1c23746d89d)) (.fork (leaf 0xf61cc3585b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1de39c578a7)) (leaf 0x15e2ac4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3603c0600b11582a048030)) (.fork (leaf 0xee1642b847) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1be35c6789f)) (.fork (leaf 0x14624c41803) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d61ec35863) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14227c4781f) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1822f45689d)) (.fork (leaf 0xbe16c2b81f) (leaf 0xd159b244))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1da3ac728cd)) (.fork (leaf 0x13e2644b893) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea3746a895)) (.fork (leaf 0xf21d439855) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xf21642a819) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15e27c4788b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c234467851)) (.fork (leaf 0x108a0f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x14620c11803)) (.fork (leaf 0x16629451883) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x19a324628c3)) (.fork (leaf 0x1ce1bc34867) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ee3cc69873)) (.fork (leaf 0x17627c4d81b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfa1ec3583b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x17e2dc4f897)) (.fork (leaf 0x17e2c4578ab) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xb956b236))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x15a2444688b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x19a3144684d)) (.fork (leaf 0xe21bc3584f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023f470881)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xd619c31843) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x13e2744d893) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe214426811) (leaf 0xbe16c2b853)) (.fork (leaf 0x1d62ec5582b) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xc21742d84d) (leaf 0x120890))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x16625c49883) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e635c698c3)) (.fork (leaf 0xf61dc39863) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ce35c638c3)) (.fork (leaf 0xde1b435863) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ba2f44e895) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23746a89d)) (.fork (leaf 0x1021f43d875) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1ea3cc5a8b3)) (leaf 0x3b85f0b015e2a84702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1622bc54831)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1be36c6789f)) (.fork (leaf 0x20220438861) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x14227c4b88f) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xfa1742681d) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1aa2744c895) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x15a29416825)) (.fork (leaf 0x1d22c454889) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17e2dc59837)) (.fork (leaf 0xc21642a849) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x19e2444788b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1be33c4784f)) (.fork (leaf 0x1de1bc2782f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822844e891) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x19631c61883)) (.fork (leaf 0x10a163) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1b627c4d893) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b634c6585b)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1da2f45682d) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 88 [87, 84, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1762dc59893)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x11b806))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x15626c45883) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x19a32c6288d)) (.fork (leaf 0x1da1b43584d) (leaf 0x12b826))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1021842c851) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x13225c4a889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ae31c4b857)) (.fork (leaf 0xfe1dc39837) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc214426849) (leaf 0xde1ac2784b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1d239454869)) (.fork (leaf 0x16228448889) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b635c698c3)) (.fork (leaf 0xf61d439853) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xba1540e815)) (.fork (leaf 0x10e1a5) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe21a433849) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1422744681d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x114e22442))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1da3ac568ab)) (leaf 0x15e29c4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x16e2d459893)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023846e8a1)) (.fork (leaf 0x15224444809) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d61ec3582b) (leaf 0x12a824))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x13e26c4b88f) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17a2b44e83d)) (.fork (leaf 0xbe15c2781f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xea1cc2a835) (leaf 0x107607262))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d62ec568ab) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1d239c728c9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021c437831) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x15222414809)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1422744d895) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13583a))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1ba36c4e89b)) (leaf 0x17e2bc558a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1722d4598a5)) (.fork (leaf 0xb215c2a819) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x13a2344580d) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1a233c658c7)) (.fork (leaf 0xde1ac3384f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x7)) (.fork (leaf 0x1c22844f89d) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xe61ac31843) (leaf 0x12581a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1de39c678af)) (.fork (leaf 0x13e2744d81b) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xee1cc33863)) (.fork (leaf 0x1da2b45588d) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xfa1742d84d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1d632c5586b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b2354698c5)) (.fork (leaf 0x1e61dc39853) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b232463889)) (.fork (leaf 0x1d61b435863) (leaf 0x1288a0))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ba2744681d) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1021fc3d83f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1ea3946a8c5)) (leaf 0x3b85f0b015e2a85308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 90 [89, 92, 82] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf92309c77f0eb918463fe8be70fed183e08c811b07d518362da80a30485182e2ff85948c1316d42c4460791ce180e52f8a328c0316242ffc3d707aa0f922fec2f906c517ee1e683cb07c914364ad850c8bef256c4ed45f587320e7c1f545ef9f923f6226cc4d91c59176e26c8e2a8bb3136471445cb89b2389a2e4c4d91c4912362468d488b8f12346a345c5891a35122e1c48d1a8517062468d40895f12bc69d45af895e34e22bfc4af1a6d15ee2578d348af312bc69944b1896234722bac4b11a35158e2588d188ac312c468b455f896234522aec00b1a19156e2648cba8aaf132465c4555899232da295c4c91969149e1308c988987130c64445218986321a262c4c518f5132e2628c78895331ac26584a918b9147e2658c588a3b2cf43b64057967e015a28bc9d71812276a28ac8f9149d143650389d48a170f4c1f245078a8e14163bc87fa8a0314fc188838a89fb1d143a38b5089f3108c34589670cfd13ae71f83131c81136671080011c451346042807a899f0d8c02f836a898f32440488c92896334442148d12895f34bc3c28d308957347c5c78d20894b352c0c88d4c891b34f422b8d3e88fb33fc67e8b8919a90a2e07f8ce88017002c67c8ce908f6002c25684c919f20a2c6558cbb199a002c264826119f20a2c67d8ce119c633546648cb9099e32a223dccbf170a3302145cce919422de4651400b89a20a2c2648cbd095a32bc2638c9f0986323c246847d094a12ac257847b00163f5c7ea8c1e8017002c616447b88f630ea257c4af188912ae2558c52894b1294631447d88fa31ca246c4b119010a2e26484ad04c2130c2628cd119a6330465d8cab195a328c64d8c8918f61364254848d18b6317462b8c4b0516312226ccc6b0e3e319a268c4c9095a09846728ce719aa13346668cbb195a133e64c8c9116e2324a266ccd5197e2dfc66044cb8996311c20a8c488997123462544c99962114465944ad84c2131c64e42618992132c25684a9091a31b46378c6718b6317462b8c4b04c23122265c4c518f913262618c8a898f131c26284b118fd131e2618c8c898b31d40018c768987320c2118c84896311f42568c7088fb129423e8c60894b12ac2528c50895712bc2558c42895f12bc2588fd51fa63072258c00b185512be23d8c38895b11f42548c5e88fb129423e8c4e894b12ac2528c40895712ac2568fd31fa2306a256c00b185112ae23d8c36895311f42468c4c88fb129423e8c3e894b12942548fd11f9e3062254c00b184d129623d8c34891b11f461e848d094a3f347e58c14894b002c611448d88f630c223ec47d091a3f3c7e68c16891b002c612447d986611ee59f8c2e80172cec610400980122f24005446b80122f1c005446780122f14005446580122f0c005445b80122ef4005400780122e8c0054005800a2d840034457800a2d7c0034451800a2d740034003800a2d6c003400180022d64001442980022d5c001442380022d54001441580022d4c001440596822cf45a643eb967e2cec5a543e7967a2d045a443e596762cfc5a343e19656002a1efcac900150f66563800a878b2b0c00543ab9212001a1d4c907000d0e8e4828006872f2404003437791fe001a193c8fd000d0c9647d8006864723440014321919e000a18fc8cd00050c7646580028637230c00543198f1e001a18bc78d000d0c563c5800685ef1e2400342f18f0e001a177c75b00050bb63ac800285d71acc00342e98d62001a173c6af000d0b8e33e800285c319e400142df8cee000a16ec67500050b6e337800685b319b400342d78cd6001a16ac667000d0b4e3328006859f198c00342b18c5a000a145c62b00050986314800284bb001c313800484b7001c31280048473001c3118004846b001c31080048467001c30f80048437001c30e8004842f000c30d80008427000c30c800083d7000c30b800083cb000c30a800083b3000c3098000838b000c308800083870024307800a837b0024306800a836b0024305800a83530024304800a834b0024303800a8347180c004418b8c0200220c3c5fd001105ee2e5800882f3172400441778ac600220bac55f001105ce2ae800882e312c4004416f895a00220b6c4ab001105ae254800882d30c9c0024167864a00120b2c32300090516190800482870c7c0024141863a001209fc319000904f618a800482770bc4000413985de000209ac2ed000104c61758000825f0b8c004412385c20022090c2df0011045616b800881f70b5400440f782f60012077c1770009039e0b98004819705c400240bb82de001205cc16d000902de0b58004816b050c00040b3827e0002058c13d000102be05d8004815b02e400240ab816e0012054c0b5000901f6059800480f302c40024077815e001203ac0ad000901ce055800480df02a4002406d80f20002035c077000101a603a800080cf01cc000406580de0012031c06d00090186035800480bf01a4002405d80ce001202dc0650009011e031800480870184002402f80be0012016c05d000900ae0178000805300b4000402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x25de211807a92c310540184329800a0ca20bec45702f92566232856480e3000c038475d88521d72172c00705c924de2358b2c8ac700245994555884619fa278c0090c09131627784f1169d031e2b180c71a0e33f43a08cfe88f732fc36c8cc0818f24dc2aa8ce908f615546748937018e131466d8cc30a56231426385210996238c28f8c5516ca315a23dccd519b211ec26240c7997e031c660495785820a4a4aac9ed0d92145a06dc341068e0f9206bc0db01ae0f924a9c9d5180a276a404cd7d101235fa4a6c8010a0924fe30883b9100a101249ecab312772a246038a8091c7238c63445558aaa33c2466c8cd1f3924e64668f9a926f155467944c7898e3252462c8c5194924d601f806506c9248605282cd0485243e06f890e922f152429d8b4e922b3ddc55a8f7892273a441d08e92921f108c1e488c290b7372c42d8dcc921b3b7c4dc8ee0921327c43b889d712360f9a0a0c36302820d92483c8130416101400283ea920b381c1628e049207375c6ec8dcb1b9a36fc5cf8db692030dac5b1836691ff0f6c2ca48fd8b7a027412148fb81ba17ac14948f38b7a090a475c24f04911e8e0c7829b051d1c362a281850a451b7e3cd87a307cd18ce15082888abb1a9c39545578f061fca293c18f05111336559861a8993054415481c88963197c3308390895f1ecc3da83e6895b105431944ab8f5e1e9c1f3448d92ce258c1f343ad887a10e45a7428b9d220eb4749426193b230344ea400b895623ac24684af098634b425885570a4e002c13084ad0992343467e8d0f197e13341458cc119fe1b7c649428b993232b41458cc119fe1c34651428b997632a465c8ccf19c20a2c67a45278a4e33242ae847d19b9155e2ae847d0aae338467b800b1a1d23ae2528d56895735a46b388eb09563562475c4c31a5216bc2e38575894a3552261c57511d6155467b84c30aae338a475cd0b0aaa33c46748d0919fe2e2c67e45558986337c66e84cd098b12a466244c38952149c66544a98aaa23ac47984c3098a238c25448f3898e325a475c8c5194d238e633866118c9237670980071c29235e72680051c9d234e72d892d1cb9234678684a11e1d233e7b685351edd23367cc85a11f2d232e7dc846b1f75156e7e080091f85155e2938ccf0ab623142568caa8a4f155c46584c70a4d232e4628ca8918f189c1f3891f13a9231665080a71945230e043807a91830ef417c840e916b0c2c1a082f291430094071489f9512302c541488f95322a1a445c6b90c7618ca441c96d0d1219fa43fc785014e2154121487d909e1ade35b86b907cd21ee4888a97150d21e630d83e690ef28d45ff8a3690eb08345a743b98fe60bdc3fb43b387720ecc1f5486d8a6a133a433c5bd02b6218e3df8861813a0faa0adc15b0f81142e1e7850a90bf2a0c5f98a8a90bb22c4395413f885604fc2184851831e14b40e544f394c613ca427c72f05d2213639d8404909714942948b4e903312044f78708902f2dcc112480b830a201e0a781f7039d200e128814f044d1ff602080fc8c1f183c1f5803d01f91fe60b082428fd7248449383e68f9b032406683e48f97130425f83e48f9312841ca4179800a05ec0bc832885d31cbc174872a8f8f17d41b247c385120a4c5d088808f83094412447bf8486091c05d875184a60faa3a7c74f0ea22d423a4ca6114ba296c52f84050e921d2c5a847bb9e9e298c7a847b98bea0e4a3dbc22116da08923d6c2c70f430604148479d8f8e07345ca81c68f1f16d42ca46db92fa1b6c4ea478d8d121c0a3c5c0b907d5189e4be86268f1324541f3477192f61dc23c3cf9f0b7e3e823b8c91513ad1db635e89e08ec31b0c4be89d68eb7217c42e8b508eb31fec5e787f88d8b22c4362472594261c923abcd831b2d095e6e582571b991d5639e873f0d551d4e50789e08e431c4c39087088e9b1a04314474794a2300452a47458a960e423a1c7990e5b1d8c3ae4725917e2cca38fc77f149d141e2a2850685d70b9c17587308e3b3e042328f828e231de420246b593e21ad2220cedf08823b82387cf4f1ea2299c53484048c5b223431646f9877e1632379c3bf0b1d1bbe3cb8a868dd73ad476446e99e32116c78d46e595722a32358cfa30d611b8e25a85888dc32ed42c846dd91ea294a362c88d0d761e7c33188808d6b243c31746b38a8a0e3a334c6691f591ac63348faa8d5f297452d8b508d5b1af4382461f8f221dfc30f46ab96162c045a846a99162230414346938d261cc234ac6e30dd619e4349cbcf0e6519f658588b7166519ee3cf8a888cf31b8c37587308cef1adc33f46758ece1012339c59f0b1d19c6411875c8cdf167c2c7466d8d92276a335c803100e2d42334cfa708ce3ea2333c9f10d7a285432d46658cbe1922331c839106e0f9a32dc91913b118c64bc86308c9f1b9437887308c9b1cac5ed872c8c9322c435d872a8c8f20d441983e68c83223435d87028c731e7c54446358f2e2a32318c97707cd18be35e8a0f13b118b644f82888c571fcc5f587f48c5325f441a86c30cfd189e4bd83e68c4b0e4c5d4838e8b9b119c2e64623858e0a42310c33106560f9219ac33d0669187e21488290ec21d7230ec29d0519186e3bf87f28c3310a43b0879b0eb9185e21f843b07d518562f4819f050d0f764da861487b70f6c1ee83e48c2b26dc2024335866a) (ReplayFast.packedGroup 6 0x2c9e1f387a909592c9644387938f262202591c1411522072a590c5b50b112c3e2da8672961b2bc42d0858e96171a7439c8736960b2afc2ab4af58c7a12b2577c25102b22b023d4c7a90f4a0f9a575c725158a190c4c84ae5814e02943954ae3857e0a4a0afc14d02be051a570c14d02fe051a56fc7ab15722a023ccc253013a0912396c7990e592b7634787390e0d2b5636a89ed0d1e1ce4446870695a728e451b88e515a31da42024acf946e0e8c5184acb910e2b263cf8880958f03445394ac594be2984202467f8d2e19fa561c1fb007e2322560c24916f6092a55dc79f15322a32461c8e11185060e17c82f2819f00d4067818312c12ad618782f2954f167c2c74aa38b3e021c2034aa183ee07ec30b4a9d82ba051a54dc4bd09760f92549c1c717260722548c1f703f60faa53dc0dd092e11d2539c2bf05420604149474f8146020c3a74a6f855205340e446cd8d9a15524fac92b13a927060a6821e937b110477448c59ea623124ddcf311e8926e67988f408b973c9c78285ca936f3b8c77949b39d7a3b524d8cebd1d9d269e74b8eac933739b474048dd9cda3a1a469c8dd11a525e66e88de4920f37446f549058b8236ea46bcda71b75233e6d38dc08af315e46cb4031806235d2466cd5d1ae9232e0188d6e8b9335746b7457b8a42270476845218a4226f475f45218a4226ec75745218a42241474c452189d6235c74144eb89d614842bd85c91c6d13ae2758e6e8a431dbc29089b91bf91dbe3a689b71bcd1d363a189b31ba51d0e2e089b11b7917062e089a71b5117062bc899b1b3115e626885c11b09134601885791ae1129621180130bf61342018c55f094a357a007c00f001a10540288621006101ee21180c9010a01ea34cc80f0406241a338c7a508521dfc3b286708cef25e4343842310561a8c33b45f388461a643a645f1885220dc3a144a7964a1dba074c4a701d101662f9805889eb17c427a42118be20842254c4a913e9132e2548ced0996233c682455f8952157c4658cee8e3b1c7446649d193a223324f2c71d13c929b64e889e494d73d347ae4a699e963d72533cf4d1eb529367a58f5a94933cb479e4a479e5a3cea522cefd0bb5290676e8eee947f3b6c7774a3d9dba3bb2517cedb1dd928b675a8eca94573adc7654a299d1a3a8a511ce8f1d4528867478ea4943f171473c44d99be2136250ecdf309b1286e6e48dda942b371c6ed4a119b923772502cd9f1b6527fe6d08db48017002c6c849fb8016363a4facced0abd12a64fa84a9198d27d66618cda8ab73ec42ad45c79f5e156a2d7cfb11f6915d67d78fb4818f031c6bc451f818e35da005c0c7001635ea261c51f1ac1031e4fa85750b8e16bc06384c31a5527d628f8d6493d7147c6b1455b9f66156a334cfa50cd123367ca88cc93cb3e4c46649399f2224e24f1cf8f12711c767b5871c93a33da438e48e39ece238a4e4cf6511c523167b188c491a33d8446245db9e16176a2eccf090bb11ba678386e911a23c4a374c6e91e3d270675d89bd9d5626ee74a89059cfe235e2758e6a8b8b38f42e245c39c76170a2bfce390afd234e71a857a89d7172446988d71c6613ac72148d791ae3942469c8d31cbd136670184d88ac338042b0452b9bfe14aa46ecdfb0a4117264dc85c911ba37e44828e0891bb237470b49b99bc626de6e789b39b7226c66d289a79b2a266e6c085c19ada15e62528d5a8abf340c26544a5919e12942e085791a4634042af44a5894a353a467cceb1197330c66b44c798ae131a2f7cc55098d156e2f7855b11963efa2adc55b1f8d17be2f788cf11963ef2467c55b1f891c7638e8f7f119e3dd238ec71d1f11238e4718f7d119e3dca471c71d1f0d23164628f7b119e3dc2462c71d1f09176e2ed88d11e2d176e3748f228bb317644688f148bb31ba479045cb8b96234478845cb8dd23c722e2c5c50b9613ac72545cb91ae39622e2c8d31ccd170e2e185c509d639222e2c8d71cad170e4698e648aff15fc2e184eb1c8d170e46b8e548aff234c731457b8af615fc2758e448aff235c729457b91a6398226cc4d90af62414708457b91ba387a2b0c5db0ac22414707456191ba3872295c5d90a562414706452b91ba386a290c5cb0a422414705452191ba386228fc51f0b8a031c693857e8a3f12946a944cb8996170c2bd85611a49132e2528d50898f14ac46284c70a42132c28f88e293331d94414875c932f3c042458f02932b06ac0d680ef0f8d18062d88600923f16d430048d58846027c03d48c38002247c47a88d48d0b063c319467f88461a1433f48b58846020c03d488b800222d2441c423017e027c03d48178846220a401c251029e205c40147c1882a222a396c4290e591e3621180a300f51d3e211807a8e9305643e0472594b629743a7874888b7116c4dd8a208013002459946c18d821e3233ec0090e4918a621186768c27108c3144565801219f2277c29d052111962148612874b14ec23284ef074a1592302c0d5084602841e088c28bc3150400484990bc218124c9c43516ee10ba4c8c70517aa1c2a2fcc9d717c2277a2eac289172e0a32235c47f08d614a42ea85f89193072c5c681cc817b114405e4007800e23224c7c00111a926162328aca9307119c591490b800a242a4c0c46b0bf10bce00082f292ff116c51041478852051a259c45b0965))) (q (q (ReplayFast.packedGroup 6 0x2a22669ccc307ce24a44ea451595621452660c6c30d0e207c6604cd1831206341f24ccf956633362558a80999705941f54c6f843e01f41124bdf9b7e3752365c6cb18dd277e4ef8bdf13a93326494898e801322fc004475184a21d42663c3c7198b167c2ca4cc392de25cc1f34cc192e61a942aa4cbf879632f617c832b061932ee5798c22997300dc1b14cb7851e2df41434cb5958a2952659c9711416254a658c391174e0e3a609c965182532be17c836c995b0f943e689608f2b19743ca863b095932ae4b28ca993da275a653c7950f8132962de87f883a705340e94ca39bc20a12650c2a1039508261b38ba506c908161028209169d327e05f80c107c932762428b4e926b050449a83ea9937122c4ed4c9998923cda64bc311132532560528c8899270bec1f548939126223463f4c91974a102a647c831191b2c545734c8b8626264a644c431174e10ba5b7c40f16de1022359c0550d65321e189831117cf295c5f38a50990b02942184c8395e22f8a640c5f506cd31fe2968c788a8f0e3c1c985470626293a63ec9db0a2e1f225f1ca3317c628e263dc83116262b9a63cc04103911f1e19787c698ef050c0b2890098eb23dc4c74c7394c62562638c14d0552087a637c9f113ad31b64ea89f518d131ae1028209075931a6494866298cf24645d64c658c4e2b9a631cb1115cd31860a881cc98bf102c207808705f20f92599c6cf1665082e6be8d7f0406082c1f54c5d893e0294215484d8e72213262dc1c90196072a5ebc72f17ae1cca62cc9f113b1315e10f80e70445315617d836a823f197c397411d823a047c5a74c538296055c0a3430f877a0c3c0c14c5182d20faa592c8b11649313e16282c10e612d2635f8706948b00e40c681c893d7291426089ea948b167c2c849eb8bf62a9a4e8c59f080d116624584a108b2277a48ac9151691265e48a89d091a7265c52245cb9e4a265c2e548c5922a2312468c91511a11ba64cb86e88bdf17bc4f544eb96b2234a263c5ef16b2131c2758e868aff2d642bf474d8bde131c3a68dea8b872d642e14a1f96b2287a28fc5ef0a3d130e2f784c28063131c2f78030818f17bc0634521898e2d642f785211d9d24162f784c712091d0e2f784c70e8515ee2638b590bde15ea465c4c70bde232a3b7c5ef098e1dba626c4c70bde1d346f245798bde131c2bc44d18bde131c268455f8bde131c2af447d8bde131c23e45c18bde131c2e08dc0940b002c50249ff801627fa536c91514d91c7648a871c93cb24544f248e3922a238a4e4c915139129267928a48948f3c9452345d9932e17622edc9971dfe176a625cf251e5131267928f2a988f05840a34c45858213ba621c6cf12fa2752620c3e50a160c3c2154199911230ba02ec1c900ba073a0cac19503320f9261fc28f170e0a4235cc6b90f5e12b261ec6b90f5e2bd261dc19f03420f9261cc2571bad30de5478a9516a130d611a8651109d30ce2508a0b062210aa618c2a1031e0722617c8b10f5622024b5c96b12da0f9a616c44502860faa225c2c51172091a222c44508962d3a615c39f007a0da219ccab315110cce199833907c930a62da858e984f33fc3a08cfc89973ae422084ca984b2b143a34c23958a28da51dc8e1147530860cd8c1f857e0a3a60ec7bb1ead306e473840498330b04061828c982f0e6c1ce8b4e982b17d41838394982727a44eb46378c9618dc2564c0f92263a7a606c66913c61ac460045d581a20a742f585d4981712541dd842a98131284507838a8a9f15142a78919180f2a5c54549fb86261f22005c5ef13f6002c0ff8d6a8017147c00545ef9a3e054469044c78bde01142634c019f6e156a5ffc6cf0d4215525fdc0c3031a2f1a5fcc18f17ef14fc2914bf5901235625f9c18d17892fc6024803312c12d160618b448e8b0c443a24bed814e1a9c2174beb96262b9a5f0c3e709562f525edc4a1141610d25eac6d30cae12b25e7c3090876264a5cacb9514a9034e06980d113ad2f2636786d307cd18661f387810c312f1e0288bc5806a258259dc73105a61caa16cc73b05b21c22322c73b0c8a2cec5e1cbd30e092ef639e873f16a12eee2028653109d2ede39c869d0e612ed63508628975b2a7c31a4ba983360b1c1434ba38e7a2254385430d861a0bca5d0c03912c12e5e353864c972b0e5c5274b93888e2d3a1d3c3a707d52e3e2d9859496af0afc5ab48019002101246cc8d9131d2e2e35084aa89973b04254ced31dc911f6254847d09952e260458a90970b3a6c5c1ce711d0907fe6be81ff1afd113676f844d1dc12dfe3bc8a5506321fea5bccf331e852dde2ba85c696c3155c3c18b6096eb35f44098d7e96e3368c6d54b6d862216c421a413382660faa5b2cd7d101e35fa5b1c7831566155c5b0c2d50ff52d7e053842a96bb1d741f34b5b9dae3ba25acce2f05fa38c25abc19b050d033e02980ce96ab0b041434b538eca0f9a5a6cab30aad2d2e7a38f56969329b44e4866913c615d435885c6968f2adc2b14b4585421eb25a1cdab1b7d2d063438554967f0a1c5ca828c967b1cd45ec872e9677191439d870896732a5c5694b378e721a7c3984b358b3e162a599c6a30aa91c0e34888990e052cc63d8863285330a6415b8290965f0ad41464793911a1e4a569cac515a52cb64f389f30d5d2cae296804106c52ca61228b91048d) (ReplayFast.packedGroup 6 0xa242f54e159b7a2d042da8b5e8c9b108c14d828f1a460b14161864d15ca1a842da8bb3086204fc185843f1c2a1d441f283eb02aa091270ec933199a25f470e86d901ba339a70ecadf05822ae454087b11c2d386e05a82429c332f246734bb388562ecc2164e1785360a42629cc5b18a600e41f24e15807e31ac4644e138f062962708c4070152103a295cb590a5513ae5ac84ea8ac32d642b04a1d96b2287226ccb5909b1382e5898d609267217c507897b13be1af44f0848b11ea24ca66dcae9177932fe35e8cda9267197c29a82131572254465f898f1266382a707c3eb0c2e0bec2064e0d8d7a27c44f04e0b8cbe2ae44a8832d07420daa704c1eb1999381e3d588b10fed0c0618082f29c0b2ac45454e038926049c08b4e01817202dc0e747738ee61d7418b87fe9713103c20582fb171137fe14e8a1a9bfb0bf451c85a10b2926062cd898096af17a45ab467d957a19f2666cab9199937ee2508bdb00ee332a646c971191937e60b184ec9bef01ac036842a80ef10d403b842a9beb11e41dd84749be70a6c5714c0f9d16303a6f8c041186137ae35d88891101308610b81eb0cbe35b25bec3d7014222d2486c90d1d992dc66eb890310b62dc25abcc2116fa2d5a6f3c2571ba937962ce8980874f22e43c1885885173a44749828b074d03965788c6280b301640724b25904e2c926f1c08901f9377e16082470176090a6eec6a30e55376e3318c629bb30b141474dd38cae35526e8cac511e2295a6e7c2c104851e460ec81eb0f221d8c3be8b5c9b9b0a6c6374dcb84aa093c5a74dc9802e00442ff40f3925603ca6e3c82b09f137063d8829b14352da61ca8b69072136f6414882b07cd36ee2478c9c9b731df43ae4d8b8f021d72609c91918251b4e4108bea81e71b4c6a440f181e603c41b44c83956613ec544450d924614325e5c2530112344a56ecac104a2218a3a5cc8317962b7222dc74b08b52d666fb82ad1be9031e5ac80c7173a35ca063c0c71b152e766be8d7f173a35aa6d9cea907863a9a6d4c29b01ba063c4ab4da7860a10d40b283929b4b010c01681d09b431a9c59d430386060bca6ccc9191b2f2acc54b8a8c9b2b327c2524d9194662ff451b4d8f83fa07e45a74d8d8cc62b9a6c2c6890aa9360e1f58751011a360603c8cf319fa02f25f7ca8b17de2a026bdcd590d4a361c6c481ff1ad61722654c48d195135e658c85629aef2c4c4108af315cd35d61df83ad086535c60a78203039d35be36c862713a935b625587f29ad3197c6aa4ac9915e1aec5644d678d7622026b2c29d0f9a0a22400cab310021e5c3ff4d63956618aa6b0c7831566293a6afc04509593576047821e8f8307943e04d5b88fe2d3a6abc29d01a20a224b5c96b1761355645c855699071a3c39c870898372bc45628c2319061d9c60d4d53896e12e468e4b97942e2e5a6a8c22516e72dcc1134d4f816634726a6c6171a8d352e22b884c9a9325c450589d48f831b7c3e042699b9609a46e64d47881a2dcc2074d458b4a2602323c9291256191a6a1ca99173f2acc31a4a1b85122e041474a11943628446e58dcd1b862e7c6db4d4195e628c2675c29d0525312600880170a160c2c24a842a949333a423d847c948f246467548d391a629222edc5db149115fe2ed8a468a5714ac2bf451f8a3e362a5acc0c71b1929266248a488dd3312479c45c58dd23b8c77b45c38b862d642e28e7a9a7f170c73b4c4b8b8639d2374c6e91895176677d85d89a3b037c68e45478c4a151a68dc2331a35347e00a8d1e91b723b446d4d3d83ca07144958cce997f085c3f582fd131d2eb65598bac83331aec0cc46dd91ea1b745f48a56986b12542508d3a80132adc0044bc7846630d2060c0c1178d2cc63d58b30958f17ac563417f904a1a2c366415f82fe057a252c00d09492bd648e8af48c33085c30c4ca7897632fa5f9c657194d2cce4b98b32919b03345f943d381be0f4c3c648c392c6230a352c5ef1199184e35286129a7727b435e89da9a73007c00c86169a6f24ac49483e682e705cc5a74d35896e12e41f24d338f96162a698c5e90b1534be3648d2d915a20c43c94d2b9df21762694c65f0fe5349e55983b89a4b014c4b04d238a662602690c3e709561df440e8c3c9a3f2a6c1864d1d81c20f9268dcac50ed228ca61ec7650eb92bd632b8c3c8c7f195c35c8af50c7e0d8a35cc6570d7134665ca840492bb257447b8bb09a2f305c1b54d158bd6163a689c29d044534462f589de9a1f18641f3449b893611d2686c0df12ed342e1f382c505820afc32b84ab077221f2684c29b044518660f581d9103a18622fbc9ed0bed341e06a80d907c934164698a469a0713442bc875703fe35aa680c52d182e082267fc9ed13b533f60378075044533ee4958929183933e65588aba99ef3b9467acc4b1dea1ba204cc02100321d4404c8b2899e702a4057822280f301e4055822299e31c1c5e58708900320144004cef8f3e223460e888099db22bc4404ceb925a305c1b54c1d905e20b41f34a6b9e5e3ccc7a48a6b14da19a460086b113c630744e44ce79246283c4ea4ce595f624da671c92313bd236e46d898e976323844c749b79d222ec474945cb936e172a48dc929095d1e2648d878899c3162c5dc859099bf283c3954cdd8f662a0266dca0f13da278266cc1d116ce073a66bc7a71566)) (q (ReplayFast.packedGroup 6 0xad414747158e2a213438c8d269c9f11141f54e47949e0c4c1794db5903e2ed26d9c7a71951367e01c896106f20d9a6c9c65d1abd2cae2ff888a93c703e4595417393c61ac20b6c36306ce05b40b94d038d7a282c4ee4b5992b6282c69d4a6b85e637dc1f2447b9b2611ec68147878f0e29aa48ac7871229269e6d989a6898f364c23d8b59098d1d3623d8d930e9928b66d98a2c8dd736cc375403188f600c2290cdb308f6364c5ac8520920b11ec6c989048e8711ec6c987428af736cc6c9847b16b215ea465c47b11951dbe23d8d930edd313623d8d93189915e623d8d930af1134623d84d088fb11ec23e47579b261d5a2e0cd9308f61702502cd931409002e6c9800b1b3e36d2334c7870cd11ac63c386b09c5f36cc7584d9d9b2636726cdcd931b35381e6d98eb28fa301143e881c89be30a940fc81ce9a2f1eac54b89110dc932e641b88390fd612bc5464c798ef229846014c6188ee345a61cc9ed0d92275a606c039001d30062458362979b2c746b04bab8d92220250bc6bb142e2cdc5dd4b3989022caa56dc78713ca3032565c14f19b203bc112499f850a267c2de83bf0b3e165254fc6511026381a515c151146527fe54c879f150526de29a81ca933f03340648a9a930714d454c8c78927b283c49189d89213241c29549038a6a2a0a424cbab06c1211e2508a0b085920fe1f585f505ea0da241eca99151105a60738ac0823f283c08f40f782d203dc1f5483b915e206c56540ad815a018c66547e1893a13c20abc1570292051a3efca8112461ee23eac9b71cf91f1e6c98d9d13fd1c3e6e289028ddf1ea445888808c071c1c5e6870a8bc316c458f8d60895b36dc6e18c38894f00fc1b243a38e5e1bb42564377807e0e7c1044327807e1f1a176c3bb0bd62c3a171cc991e8d001e17180071c590b8e003837705da395449184a715662e543c183a3064e3a4c7d0825b046a1bbc1df85b505c63aa473e82dd1cd236dc7af8ee11b26096c11a870f1e7e0c4c4788c5d1d9a29242f780c71b3a27fc7288d7b1b3636c45088dc31872287450f8a291e5e180c2658def0ac2312c7448e9f1d6628ac51785e11d720efc1718ea91f1a37bc2b08c4b1d123a7c7598ec51dae3ba42bf8a4d14da19a460086b113c627247ab8f47193234ac778859f1a291bbe5628be68a3b122465c44cb90923922176c3a31ca2129c7348ab3172a1e0c6db82ed1ebe001c7c683271d260ddc7708d931f42096c11a870f1e7e356426180c71b3a27fc7978a5f17ce0c4c47888ef11da3b3473e8db30b6a0efc62e8a49179235ec6cd8db11422370c61c8a1d143e28a45408e570f561f7c3f087d505be37843958e391bda2f6c6f485610a56312c7388c0f1d0a3acc74d8a2b1d6228bc7638ed71dd215fc5268a6d0cd2300435889e313923d5c7a38c991a56176477884cb07f63452253cab312321bbc1018ab3172a1e0c17683a3000e096c11a8b391c9e097441d883d094e147430146ef953e1bba101c7ab1279001e101800715662464603467d94be28e2003c3a3000e39440028e4f0a5a19f2101c0070746297c10180051c5d080e52f8be70746394451c853511da180c0a880071cae108c14d859f04060e7c02e803f19a20cac104467d831e0a6c02e88031ca517864f6899e84db25e42754203800a1d447238224806700cc104400795b60e8c0038dbd11da332203dc0a3078201ea090c2c11a0e2cfa003cadb0b6a0e8c41581e51cae17a441483bf0c06394452f8151107e21044238be70a5a321c51c8df1130623c447786c70cfa001c022870b17461cfc61b400782a21b1c0c7832f03ca31840e481210546001c1978479092a11d421a826d087a10e42f04007921208241cf89f51a6e2f845478a95140237ec2fc86ed16a2080c00348ab87ca1f342ff878c800f22ac00345e18bc2396e1978c17169e14dc1ca49258a6e0eb23cac6c7124a1e5272cc9b10b95395e6678e55956634dc1768b949ca71d441f5808d044d394652f8be29c9f05443014e4d88662dec21a43a98ea2089a193c32707522f9a3f4c617077e10423f1c30b07151f563ea8d7f0eae17246b587e90fc62e52725c0190ea139266d182571b562f7a3edc2c101ba2cfa3eac7db0faa2e521d5c2c1031e0a8406185e905250dde1bb83ab17cd391e12d823502a22b145194e4594262d1a721c49f00aa38fa4c7c3e71986263a720c5b5124138fe2a2832f071538f62a28343071538ee23d8ce9184e1342125c7510495157e23d855e9c7336b46df8de687470c941d18be68de716d43794e3793d238d624685f89c67283c4a84dcf814a373a718cc4b1d1138be2cf8be3146628e40a8852f031e0a6c112805d0ea138b62da83bf0b3e16345e086729c57028c2154e29904620941f342658bea099460b455f984e157a532cd1d092a37d24c1ca6517ce0ddc4c14ae383362b8a543cab3150d389e3d9875c9807294c6018a549c4b05445184e238536149a710c127076a12ca6adc7090e0e33c402282ad039111de23b8d5a9c3f0c442de8c5c9c3b1d4411243b39d220ecc7494e09814a2eca5f7c52b1baa37a25c3c585051124ce2f58a1a8c9b24cc666897d15722a043d88adf1c12386470f885f126633344be8e1d141e382455c8a8115be2f244f08e1901c211b42348b870916197c3d88bef0a6a19342cf4e1f8536) (ReplayFast.packedGroup 6 0x34dc6148e1504492d1e2fa80770ad2169c6918c1690270dac5b383688edf166403b8e1515960faa388ca95186e1abc5848a5487b31dbc27543d3968e1ec4559818d03122a2454080078b6a14d435e83d115660cec48c89cb151e2a54586867307a61ce43aa8ae7000e1cec562871114a90f4e24a8693014e312421583e506e20f4c048881285ab2a2435e83d10f06355445c87fb05aa0f6454089cb163222e45db8a95158a30f2627cb7f1a3130f63c18a5514a62c7c584831308562ef45a5c0a70d252d1e3d88ab315020cec24a80dd1be924565268c991696245258ccb19168d308e06e8495065a37d25afc0a514f124ce14d8932854f3b0c76984411dc904ce15381ca825b0b94096813296572cac1f246d395ee1b4a564caf118f529ae1e8848101a211d24f1c2af091e37924b0c9e9123227820bfc6a302fd253606886d913b924fe4cd89a69203034436c8ce691b3207440f83e681f70a1c07d8288916722cc2b148a38cc22582449caef10c5222e69b8caa902f198c61747c38c861cec4c8472391da23621dcc83115910bbe17783b88e2b1df43ae468f929a1014328893e8c172d44289c8a31755144615b8295051d0ea6456888085a70b1465b42cf885234da115c5130a1e08ac35f86c91cc108ae5af822b195629dc57885130a1e142428884fb13da259433e870d14fe276c6098ab3059e2d7c1158cab14ee2bc428785090a2213ec4f689650cfa1c34494892b14fe276c6098ab30cc60b4c4f183a90e46205a1d4c22b16be2594655892b1252198c289850f0a12144427d89ed15e2376c53f829b1b1a16fc53b867d0e1a276c2508c131566278c3918d37085211940a887630392017401285ff111629ac1f2830500d20ea2169c22b16be2594655892b1252144c28785090a2213ec5788d8d0b7e304c6cf82d304562d7c655892b1252198c289896514fe0a6c28787c3111a144427d8c1313da367c5788d8d0b7e14246ed8a770cfa1c344ed8ab30e46224c020890114de053c2ff8371073e37ea169cd370852167c30542cf85360a2414789e3058a3a0c38a82cf0d121a3c7288d36859f356c38482cf029e011420282d306cd205e3388d368e471a2440b88b10e4619fc1678d27080923864708a38970b167c67047eb9ad61faa5afc5090a1e0efc30449dd9246283c4ee43b987720dea115c22b0a22143c24a8df494f304fc3df4a199cfa39a44898b8492bf1e9c3be8c3c92bb0d7c46447eb91961faa115c22b07a1206634486a30d99204e1b5881906cd08ae115881315e225744b28ae692bb143c28485bf198d251e3308da688933b7c2248ee081cb257c07248138a12143c59047eb8eae2fd423d463f9432158a1dcc23504b639b21bdcbb717750bbe11982391cd908f63448bb4847719fc562422b88da08ac1bd850f0f460b1414d854501c2037c068853f0a1213ec2888513156608ec1bd850f0f460ee406e853f1cc62bc435f85090a222acc5888c7912ba001c72382ee8477222c24a83e5029a051c3c287f30ff6198432f8651028e1e1411d823d08560c4c5298a610c7d0bbe4268ab305de1a8c5058c4e85df0b141f38d0b0cae2f62115ce6305de1ebc578853f14f219f43cb837b0a1e1e8c14d83b901c2037c35f850909f61444289822b156631e44ae884d09561a8c5058c4e8457222c24a83e5029a051c02e8e010b6a3954115831312d636f2115c5b51caa08ec11583050862089c05483ea88c705341f243b98a8a0dec06e8e6315e21afc28484fb0a22144c2878ab314fe29dc33e83b90fd6118c578867d01c2034435f87a305360b14741884d0a1605340a3878502aa1fcc3fd86610ca21014228868f1cbe1f1402e83eb060a0e641c947eb94ee29fc2a2837b01c2037c068853f1cc62bc428484fb0a22144c2878ab30f460a6c1628e830fd62bc435f85090a222acc58880071c8e213469b86a31416313a3f5c88b092a0f940a681470f0a1fcc3fd8661128e194431f4769846608e43b48c22877329fc2878ab30cbe1e8c16283b9099a21343f582df0e6919f6473867c8c7f051c3c286bf0b6a39540aa8da70626294c52f8ac5109a114434783eb1cbe1f1402e437b81ba0eec2888e6309f61afc1bd89650c7d0dee3d58839106e0dec3f588131a2e364c1b34b398ca2101231fcab31cc615143d58e871d021254289851111621afc27d863f1cc620e441b8d368c7f365c59c8e8d16be118431f4b5f906e198c4b588db0626213439a85b516bd3a3641b86610ca2195c331896b11b60c4c42684050726114434785f5029e27b46ad4e8791622bc453083b90a0e195c18b866311c228ca741c2330472141c18b8c229d03398c41c88370d7e13ec2888d370f56257433184790c7d39fe6e58ac0902720dc41c87eb0cc623d44b5480f901e204c2024e7b855a22345654bd184b608e4426873517a22eda73cc84d178e19445eccbd90e6939de69b8e7594162782737ce6b07c939b65628a570e8e23bc3bd84049cd705340a34e6787a21622169c4510be90b3e1698709059e0b5c3fb4e638a1e142473142d385a60b6c3fb4e65878e2cd2731c3d11641398614d8288997f248c65f4e5f93220114600c60318021c1a72ec89b112a2d4272bc5f506e201da72aca6b085608ec0a34e51880a194430d4819808a2062723c4290efe391c68e4719852e)))) (q (q (ReplayFast.packedGroup 6 0x185c4304847858a218a3b7c76f046d05ae5788d8d0d9228040b588168ab30b045af416b910a1aaa074c00713da17e40038ef11e7e2acc7af892d124603a429a85330a622a2479787b10f7615642da8847029e0efc0b548479cd2356426180c70f8e367466a855f1af6366c6d88a111bc2136450f89231cfa244c5148559095a37b42b08c4b1d123a7c7038a2d0b6a24a455980e90a6a2a2425586c30f761ec479785310a6624b469e829b1ad617240038ef11e7e3d7c66c88471b6e0a6c6f08f3f1ebe02e40778269048a37a4053852b1b0a286471782371f1a36f44014847877e05ae6b588471cd2356426180c70f8e367466a855f1af6366c6d88a111bc2136450f8e7d122628a42568ded0ac2312c7448e9f1c0e28b412b8db7053617247668019003a0e7c10588130eae38e46f4852b143238bc7638ed7148226f46828d2b149a32647a38f5713921c7433485af0ab61ac449c88d11eaa3d0c7998cf5054e269c4cd84eb12f22b241608c95014a286c123816b030e372a423cc350c2e21822acc929156603a429a8a8909561a243dd8f2f1cd2356426180c70f8e367466a855f1af6366c6d88a111bc2136450f89231cfa244c5148d6b0b92001c7788f3f1ebe2ddc7c68559037235f43ab8dad0e1e37b42b08c4b1d123a7c7038a2d046e38bc50c852b1bd2095c6ea88cf1b6a368a2acc3bf156603a429a8a890f6224a425586c3124624b469e8ba3186a0a6c2ac8da5073e0e4c1898d6110ae214c6c245598b6a2d9a11bcecd1d8e24ca074cc35125a001c4f68b47046e16d4074814f029a185c43085ff1b3e00e435f836713b60dc42fa809d108d03a614d8237039200e466c81751cd2356426180c70f8e367466a855f1af6366c6d88a111bc2136450f89231cfa244c5148c23095a37b42b08c4b1d123a7c7038a2d0b6a095c6db892d1ad617240038ef11e7e3b345598f5f0f76314400f802304a23804134820b1582373c1228de91592062c051852b12f2154435e8a1909d61564717899b01d23b1c4d388a11dae0a9c1448a41137a33d469586e90bb63d1c5338f5713922b6c7c685850b06291a628c92d077e2d1c2da8c350c2e218261eced319ed308e4968b47125234f45d183bf0b6a30d430b886097470a6c40186911b6a3482430c43508620c144304b779626191c5788ae696cf167c30b843508620c1405383eb1b0a207c6374a4785e6051c1f249479bd214aa134c01f004609a41058dd50eae36b46df407f80fe25da13ac43500ee314211bc237031a06242ff8ab3125a248c5a38c35125234f42da8b6704ea19cc2da818d031217fc3d8827f128e16d40c681890bfe0a6c128859f044a348421186c3103e2d0466880a70da5251e5238cd1061601dc1f589471aa909d62da818d031217fc33985b5031a06242ff829b04ee29e40518cd105e60c2c2b6843508760ff413a4a4781461e3409f807f07d51b4e185842a84eb1d441144237831a06242ff8923186a24b414d80071de23d7c2da8b6704ea382c58986d30c8e0c4c573842b0b4208dc1124275986a2d1c13a85b5031a06242ff81870ba609dc2c182f319a2028c1238a79049e095452342758b6a06340c485ff186a09d47348d590986031c3e38d9d19aa157c6bd8d9b1b6228446f084d9143e39f44898a29095a37b42b08c4b1d123a7c7038a2d1b6e16d412b8d6b0b923cfc766801f0046082c3ab8e391bd214ac50c8e2f1d8e3b5c52089bd1a56176c79787bb193229347a38f5713921c743348b770d6224e44688f551e863ccc67a82a7134e266c2758979163e2b2213acba3014629e409f8c8904ea0fac054878c97473344185861708692d9e0d7814f1cae0d9a5a3c03f073e0d9a58fc0a51bbd2b2666a8ce9184e2412523c03f02d924ce76b8a41137a34146958a4d19323d1c7ab89c915b521b612987510bea153e182839288ef14d4544412b82562d3a04bc07f012e25da003c0070bd511d6491864c80af198402b42f386160bca0f4c47503d21e641f58cbf1b4d11d64318cbf1b4d0f4e2d385990b1d0dae1968c60867701dc2fa42d585563792003c2d5000e0f4c2a78cbf05362dac2a6853d0d920f4424a89ed15660cb419d836b125224ac1968cbf05362dac2a683d1092a2acc60e8ac9047a34dc2578d8b0f022a240a88a270a6a37c40e78a5514a6201c0ed8b1f06260a4c2c4839308c22d1a1b5ca81151627844398535047a201c56184af00022ec418983931bf6169c1b5829308c234746f2814d1be2305a19dc32d07a212542da8df3057e369c2308aef0676218a1b5c27d056e11dc23a433b807e0e7c1b442d59566001c3d58a8112320cec1e98a890a6a0b542da89330536118413e886d06d60e6456e8e0110c524ce55980070f562a0424a833b1be91dbe2958467943238ba16ac7ab1566125461182d4800f001c1e9829b051211842388c3f03160f4424a8ab30e32119c48c8c0688cf16d43d387af0d7a119c2da89291a6e19cc499853316ce0da41b8839f07321dbc60b4933925216d46f284cf06d6291c1b883990edd119e42f86bd13da14d44368de506d60d8c4f08371182e01145008a131bf6119c2cc8acb186e1a445d1400795662a2454083d30e320a6c14484610a6a37940708471187e062c49986bd07a2125448c892b1252001c523836b085205342cc825506e2) (q (ReplayFast.packedGroup 6 0x1ec454b8a8881a724644f480d30c6503c655980f10f622a044968007156603c43d88a890a6a0104244836281e3001c0208049156618cc0648237000e012465b82bf000e01246ab86330db20e1c06685b501e2053c0a68d650bfe0c2c03b85f50912204a078c007009232dc15a85b51aae34f431986d903163bc46ff80411bc20aa4559898319b207245458cd702ea14cc4948d3703aa001c0248d5715660aa44c18a8b19ae34dc02081c90a6632dc15a86330db2062c7788dff1bc208c45bb86a11f1a313c3eb82270b32305c07841d583aa166412a87b70fae083c7c680b91b7a076c122420f9566001c1548cd902ea15442a9821113062a2c66b8d37125201040e485331a7a1edc3eb8aff1f1a19f46de87690cfe10144078003041d076e05384f883ab305c62840499566012448c8c068093001c02082a9156601240c081d51246240454582910a6a076a0eac007008217ac559838900922dac0038181119a07542c085ff029a2a720eac04916d606042f58007055216d415f82910db20e1c0ea823b029e05343e6830b08b1076e0ed81ca88b301dc3dc438789420dcc4ed848b102501262f58ab30092248c4618a810f4e3862024c00700822acc02483d707aa334411b80490b0a3e341eb83d519a215bc5dc8007008217ac77885d3030e37841548c450fae05440a7814d0bfe1f346568bf11b3e0a441bc85350a620ad44098877090a298c6e58b4f0b9a111c72742698d8632a211bc92d0c422a2c29a8a6e8093001c0208ab300921ec45408a89125a14d424483628093001c02085eb15660e2400385b50ba6061c3ec82f3046e053c0a687cd09de0ad41c38048846f39f44898e691bc2356426180c70f8e36740038c45149235ec6cd8db11422136450f8a29046e1f6417980070b6a01042e98187156609a40a7814d08b21f342c684ef0b320ad40b68c170a623142134c2a913062a2c5bb859f0b1908de2568ded0ac2312c7448e9f1c0e28b46db87d91ad617242da85eb1a7a3bc42e9818705522acc7af898319b22a2c66b8175125234dc5e485510aa613d45c985a10b3215c433e8f8d046e38bc50c852b1bd209a471c84f30eae35fc2ac8207060a0e64630832897270aa466c858d0f6e36f427c80a717a2094405c8244871324b41b78a8b0bf214d42458360870f028c45a40498f9a010465683e5071201241bc83871b3e10d403b88130a620fac2428b9298c3110c5a74c51993a204a3eccde1000e31142f58ef10ba6061c2b685831f1a1f5c0a78bd08faf39f44898e691ab2130c06387c71b3a29246bd8d9b1b62284426c8a1f145235ac2e4800705522acc7af898319b22a245458cd702ea24a469b87b715fe1a2c33e8bc9103e36dc2568ded0ac2312c7448e9f1c0e28b411b8e2f143214ac6f48e390eae35fc5b287d7101e1f6434b884d0e69207e40f8bfe988b030c62247b785521edc5658c6f1b9617d42428812989f207c27c445996ee382c54583130a6a0d8c1b384590675308e1cc832897a3023c2448c2b0fd12e8e050842a96cf20bc11e492182ba24825afca8f1779086610c858e95b708845c68222948f053411d49558eae36b249ccb29123704fc3a8490782de0faa468c75711ad22861dd88798c2e218211bcf3f1e5e1eec11b469d8d3a2f4242bc8d10d6324e435848539ce63a123b7cbbd0e11153e255887883d33a6c7178ec082d7094412240e996c2313a003c00702d6255461c89ed0d92276c07481e884770a6c0c08cd8824f2b0c1278255024e14cc5a741d583b607520f4c92d09422dac0b786c90b6a2acc14d8181057e075466c8151029e214c431818100062b0c29a8a8910ee246c439823a82df0c141cc839282d727b400380e90536060415f828f0bf224642da8cbf125a0a4435f89db0942075466c8f2f029a356426180c70f8e367466a855f1af6366c6d88a111bc213647348a1f1cfa244c51485d303fe3bc479f8f5f0f7605ac3dd89ed000e03a42fc8f3f16ee3e341df89ed0536060415f828f0bf2246465f82910d7e276c2508f2f1ab2130c06387c71b3a33542af8d7b1b3636c45088de109b239a450f8e7d122628a4494892b04ae07fc7788f5f0ede1d5c6d6870f1bda15846258e891d3e381c51682371c5e28642958de91baa233c6d186911b6a34820b5cdb7095a37b42b08c4b1d123a7c7038a2d02de0f542c28d071f1a38ec11b875702d505be0c0829b057e075466c814f0a7a2dac147818703d20e7c01f881300e207bc0b78e7e82d738bc71c816a83ab2dac0fd81d503ee21b4126809d0bea153c1f54853925624a460e86c9115e284c500823d095e34dc54488810f022214388476f83020a6c66a8d591c761eb40f086bf021233644eb814d125a341c17981350aee10aa2accd7d1afe082c228880e82d7251c50c40e9956603a448c8c0681d3001c0748955187224b455987ab151214d45a3892913da1b244ed8d3d1de205ac494892d077e34f460e87ab115a2eac44487830fe6198414d84a10b6a369c3a8855902a2389c11e83e68ab3167c112416b877e244c73e8e691ab2130c06387c71b3a33542af8d7b1b3636c450884ad143a287c51485b504ae36dc5478a950f7612846b58f3f1ebe15646748c270fd605ac71c8f8d1bde15846258e891d3e381c5168853003e008c10589051e5e241c3b748538b6a) (ReplayFast.packedGroup 6 0x1eac5598a81104a208c69b4819981a17ac2ec80070536308440c874c98a308d473c474d956622c45058b77166e2f1c3bf8ac5180514ae3a6852a989f0b0447d4c2181ba255a606cb59000d23a654b88e914612f6650589da97a30a6c61f4bc595662a04564892d06c51dee3538b1d176e1cc459d8ac51806295c3bd8ba391e221325c9c8030b3e360a363c6c30d8e0f9a5c7ca0719c52e1e14d828e92c3282c4b049998efe26625c2c84d17b2213a48acd2b1e7e3cbc3dd891496cf1d5c4674ad185822cfa4bcc90504ae25e22eccab3134e17623b6c91914161db23edc5eb0fb526d65058bc913b517665b38ad10bd61f6c00389ed14161af44f089290d7a001c5888ab318f211e42ec89b50efe26bc5274b7793da1af473b4b6796b2001a568c2ed16b2001a564c53519052a1e5838c36935b0cac17949a9935a26a452746b78d461a4a2ecc00716b211e435b85d90d4626d44f68a0b13c1242e47888e7121526d6496881314161a4c42683a1136a23c44738a5f1215176625586b707ce195c69b8a871abe14d40ed44a98952176255ac87f0fe529266bd8d9a94333a7471747698bd61da21d4c7ab075127a643d8dd48a3b147421a433b86220cea4dec5f5102511fe45c847e934f246460343af893e0eba4a6c92b1252348249fccd1143509a60f58268920f036460648eb858e0a4a095c1fb00e104a6094812a90f7216c6db486d952e2a2240fc1d102a228c23ecccd105111f5e52f88ef14ad1f1e5e384048f732b4443b47b780720d9a3c6c923150104ce0fc81328f0f1ba47a34769892a0cb453546f99cd239f4489893e8ca7194c5eb468b909a1a4a326c5a70b191876524855f168a33522c2c7cd0c65154e1608e1689fb095c6ea44db93d224644eb447f8efa30821c2c5b11ccd0306524855f018233521b9c4bd09760e121b8c4ab12750ae615c8290800f2acc0038919180d0aee15d88ea846f37b42b040d39e9e298c7a84007800e152c06942018ba211fc16a40d39566001c10087ab1502034c61a8311125a16c40c6818906e608da069cab3000e154c10087ab1502136c49680d3125224ac60e88ad12460c4449687ab0b622acc14d86c9186a0dc427e8c1d148a05445b38db907cd13f62ff842916ce34da1b8c42b00ee029c6c283e70efa1fcc3fd86611ae21ee2069c389168e0c442d8829b186a0dcc27e837101a6008413e886689b72acc003855304021eac54084dd125a16c42c28923125624a449687ab156622b460e861d0efa389c3f987fb02a219845a384bd09b616c414d8a451ae217fc61a8077120d18765b38d368b0b1e6425d84bd09b616c414d8c3506e60f9401c83670adf316c2fa45538a6a080455987ab15111546491864c8a3b01dc22cc06519950de66c38d9a83b7076c1b14201800e08041bc818d0312116400a808311550de610080070a3a08040668331178a0de424488128a3b13f41eb808301921e3227eca9b0712116227cc4ab1511080665f820089eb14d4544433386662ad2279c39918a911663108236882716642ca43af87ae2e8a1c4c14d188d0e1e2cf86f886df038406942a78d3235fa100c00709ce30d41888ab304021ec40c68189150217fc496842b014608da100c00709d2137c14d8e6b04020f442f5832d061a0e12100c00709d2137c73584e7186a0c4414d820113da17e4496892916ee1e64153800709ce13a43cc84df1cd630d4188829b156614d42998a890956108c11b836f09d2137c7358423046e139c26b85490a760c4414d82b5070e0ad4188827b004e0e4c0b7839f182e1d442cc85cd048a104c5c74387970e0eb4726436f8522056c01387b8854f0dcc1b842018402001c1888c3509ce13a426f8e6b13da17e44968b4705360dbc00384e709d2137c73582a701a609ec5c2436f852237dc11b80110072009c629836710da0dbc2fa43859a3a0a221b9c3d71c550dc611b80110072314c640436f813a0932194c68b103d0a9e2ff859f0b1908067978f8d1de2001c27484df1cd6139c26b854b1ad6244c7348de11ab2130c06387c71b3a33542af8d7b1b3636c450884d9143e39f451485490a760c447668ab31ebe14d42998a8b19ae24b469b8423046e0a9c34484e909ce30d42a4831105360dbc1488027072605bc1cf87511b6a093404e85f5029e2b2c66c859904010a9e6db84ad1b9e1e6412b8ded19d215846138c4b0fd63a2471c8e9f1bd2381c2958a2d143238bc7638ed7148226f46828d2b19321e1c67a82a7134e266c2758979159235f46bf820b040e0e641d683288403080460b436f8a9214ec18882b5047e35d211bc5ff1a3e0f92118ce9b1c5d08460208ca0841f1b6460941db86de0d820eaca5d14b622c432f872f05d205d627e8ac482db023c2084049875e372a003c00700922acc48c87ab150103c603a80af1911001e559816d0f6203c40b687b1000e2acc54480410a6a12241b1416d800e012455987ab01e21eac02082a915662a2429a8c5b06ce17d41b8816d0a6a14720b6ca6f06e617fc2da807681e324b454040d38662367a024c0071566012406980f102da1ec443d416d8c6627a44a640f181a6001c024804101e21ec45598a890a6a06340c485ff08ea0f4c1c289e306c6122c0ba818b056a05b20bac94d0c3903c600380d30092240431940d38092001c0788ab301a6))) (q (q (ReplayFast.packedGroup 6 0x2fe2133c32f04cd2b562d9858c91e7058c479479391621e4a4fcc95b1ce920ee189894907151d9e36a883a88d7169423543cf909a33c219fc3cf067d099e2f482668e5b028c6cb4641873236e2210ca990ecd099e13385b50c82375456a89ed13f21304364888d0f8615146c28a991b121d9c33a84051b3600142ff875100a6108459442678c823754364872d115e22343e1879f15322204133882f1b51375632086c9111a1f0c1e88ad51b362a6433a4b9592ca2e52552c6eb145d27e632086c9111a1f0c54c88eb15aa19d24f1caa513f119062f4870d097e13043204421884a108471f45cf8b9e278a60fc76314610f6e24083db183d098e1cc839f04c51d9e3b38a6110ed19060cd87cd057e33aa133cad50c8219d2131c26704c536e618283948ceb2b1451b867d0ce92aee69b8aba9b031d446c083ea9b6b16f41888df89acf22346b34d87809a0e3a135c0f107d5096612c8c16833b06746c3426784d6099c1f54da9911a1e7c61c8bab105a34da320c9ed091a262c31d86409b4b16845184d818112360231bc63707cd33e64918cf89b3f050c3a84d9d8b5a2d3a52ec661196105d652d8a5d02e91f862d687e09b3716d45864d978b66058c1214bdf9b562f7c4a3470d8a5a1c324f1c52913c53656352880906f13626026839f1961361e0cb83e49b0b1b5449e4d7b9baa1582499cf2f0f7624ca6b0c53515150cce19983e48c9b16643264be994ae2fa452947758eea1d7c5ae4d5f90d62a026abce9f1459349e71c89468d3b1afc34e485b84da216c1da4989931a2624712433f867e0bca690c0d5167d347e4a68a808f6f0cc43db4d1b8bd60a6c1b94c5198a21012684c041031229ba58dc8ad0f5634222b1ca09163622ec2b14d198536286a2d7c65f19bd156e2d7855a9a1322245d54c9d87a2327243dc4c1097e3422295c90910f614aa68bc65f05d1342668e8e22993b125c5bb4c8f846631423a9c6d50ea5137606184dc990b0efc59a4bd1857e2f4260fc0c509352cae69f8e8884571f2c59540078456001a2dbc7a916b9019e2ce8066861b2c442db830c81af035c24d4bbf958a29525cacaf118f51e3e2cf83bf0f1d2e1e14d821e922b341448a4b81814e10ca5bbc5b5190926ae1f38765146124860c78e2317022e1a475c5a115e233823aec5b512410fc63af875c87c70f8c1f884308b8f1e0c5ca45758aea171a337c3bf0cdd1dee63c8a0b1806314459b8ac48b17282c3bd453b9cca2efc1864513977e162a287c32d09351376150818111d50e1623e85c886df3a7c629436b813e25da186c3c70cdd076e0c08c1e82ff16742478d22823b167c047822280cf166408e4007800e2acc4d54007870a2acc18681db0f5613d429d8549000e144c5788c8f0b6608041b5850f09ba15cc122817f06de019c684450f83b60e1418680070b66144c2878cc693572464603436b84aa093c1b5451395e22acc61c89ed0d9224ac494866d1b1a198c50489fd160626ac6c287ab09f230dc4428512870b0e1426f81da870b32740ed850f070905fe45887ab02fe37ac4118b769a1720b43af87751c4d339640d8dea972f197c45c8b9699c706045c34c9d96b2001a287c50f1939332e1df83ad086124ce630893289fb368c6d588cf09f90876154821d18fd32fe76c8ee8995335f41038d7e876b368c3a1825704d9099650586d513b501266e583b50091098e1328263182d019e0338a9a993b17ac5ac8006854f0a9c6be4c8d83120e22641ccd105212c5658a8ae69903191c6464b8989122e2250ec013002a36524b5c1e5042e25aa1dcc88d077109a60e282688f23085c41987908b8728742e144d989b2170a50fca1d143d19a626c8a1e8b5f19a42d745758cd215d2516ce07145931867038ec698a7381c762451f8a3e3672063c0c71b3915866f7856097c336246cd4a65865a29925beca0b1bf52cbe69b8be08ffb0ab43fe465d8f6a197258cc8bb16312c964b28cbe8fa314d43e84ac98bda36a24fbc6d516491f060e287c092bf08e468d432992ce0ca2100c5330401207640e895e91ff008472548bf917e391222dc9f708b502fe05f8b7c8f0314d464141038cc20b14081872e8e5b20b43c0872c81ef02bc07b430d9902076c26f8c530a9214ec27384e915923274196829b04020dbc63081890bfe23fc18685991a3a2cbc1b54c6185360a247358c611a390dbe0c6836e993b2d640034c8198a61ec40ed84df09d23204196829b1cd60a2468e80e118c132065ac800698c311b468f4c53800e17ac5ac497987e2204a483c18d120d13ae4bc84ea8cbb19744568b4c92ff194439745d98106220a0edc5d90406076a46ac72512fe1aba049c08711a901fe049807e93f327e46724c4d830237ca610cc4d09d530367448e9e978b023405e4b479122221435749e992462a024aec14d19b1242e121807504910d761ae895c91672c5c45942719b962b6a0edc5d90d9209c42ec87ab159201040ed8481000e27bc50589da8e9b375448446c193d238e2024c0490ea10f761ee8ac512161012138c5d90d92001c2ec8c0d0d821d34138818d03120f6c14085eb065a11e424d427184e222c43d58ab314162b241968b37178e2d1c63c8819880a00145c9474d8bb2314c0cc46c18bb21eac40c8c0d000e17ac14d8c2110d227b43a686c1008a11e45e24c538bb2) (ReplayFast.packedGroup 6 0x2ac44f448a1892a228274cc32d1d313b8e24a86171c993b763cf8d669db704e401583e49db3185c2044ed58f562acc54046cb93e21b5c3658c1113b11b2e48c86ca82d305640b44ed192e22f62600ce1918013b3e4ec89db12fa34da765c30b1cc53b264128d369d8f0bf451c4d75820e35d2762c52d065e0dda75fc3130622382a743c08b1d0d389671281ca9d7b02746444ebb8a5a07dc4644eb785f60da255ecbc90f122762490c3bf0c2e10da371c5e912410cf62d886e28327064c19e8ba08acb2af42b240ed8ca2201430840eb81da03ac2034c918f2e292201bc0cd006e324275ac92915153ace3538a0b115e1b543984ced906233b2758c5df0fc106f65598a88836b06f40da89170fc13abe0c082109d5b2ac43eb4309861210ec2174eab8f220f9a754c3e50852189a73bc08f1ca12f3e2d883bf179d150e29c8543169d33d632b83a299371dac54c8ace84930b1445c8248848b029c3538244982b30541f546e592461b92520c479193524567978ed9148239dc48a4c4595622a0260cccf508823b925e2c09d17892b764318e0115b92e6660c8b991889144e289858e9d4b1eac6f84e9d8f2e37c2748c29b0525186e32f8abf0c352d7610b81eb02a22d7270cc0450e1536762d38d9c8d1316d4430468393da1a241e745558d061a5c2aa4b9b804200644334b278d7a282c349485d87ce195c593452b9cea217228fc51f1afa031c2618d59173635fa071c6bf01c513f629584fc8b83076470c43db865a0f6a199c50b066515e62bc85c0992300446484e7b911239ea725c5791c950bce00b82f292c3256c4b04b1592e22c52535c5eb14d537ce41381989b6b063c6f94d618a9636d2672c6bb0f251c36197870c855f14b46b0417f855e05fa43dcbc110f52c6e40d8b1a91672af44594bff915e339227ac52d09e926e625e8c468dc31b842c44883879a220a4a1c92d12851e963d289b893c725f45ff483b894220ea067c345019d227644e89e2999325ec6644d959b2a29226ecccf31683023420449cf803a006410549c58046007c105488f8f2e223a48dc04114dd1a6e17d843b1a8d1a064be8b40849b246c12644738c2e3932023c395008e0e2a19fcac5080a23c45f342df8d021a6a078c2df01e234dc2148d1d05f20cfa16fc09105be11cc16f842905f23472239cd370d0e0a6c17c859f1382347216fc46105be34dc2148d1d01be11b417942df81221a2474840f19232037c23689cf08e611a4230892d138a029c35082df0d4618242da8595189232242d08d1d19a22b9c07883f31025271606f8ea91a3a33441c48ab301ba1b6423989c51396273c2aa80df08da3a947548cd11bb21cec39c8ac51a3a29543c28e6a81e303c41cf80b11d3903c60a38245029203c42fa4dd98e0e1cc415688691bb13aa617c833e9d4f2bcc569446b853e11aa5f1c3ad1a8d0c7e18f832117c62b345f34ea58b7e2b642c44ea3814e23ca74ec5bf028e2c440aa887899b72bb466d433b86760c441ca4afb95f22bec5a84e9b953237c274cc5f516d70e4c5b583948ceb2a6433a4301925a1c3217ac2f506012a1e5438a569d2f167c04784070816315c0a18d809d2b05443b2822482fb09440fb817c9ba3096c11a8ab31ba11cce42684050d3e1cca42ec29b06ee360a368c6570da221720b2c2fb18aa05946a34e9385f2101a748c59f078e101a747cdcb04493a3650782609d0f10fc2054e0f8a5a0842441c085110500f6244803d1c1d06561f2819500a607d24a1c31312860e2a741c5f504c63a060468ada9cff25cc5c74e799db229046828a4d14da156c0b989c91eae3d1c64c8d2b1cef11047744e758536200a733c017002217fc2da842a9cc712843e48b6b07251c164c8870b0e0a024424584069cc3128424b89d89cbf2a5c42f4e5786f220245244e55897e13042c24d5d853a167c6ae4e518b3e315a38fcab30e3d2ffe41a8bfe8c8b27c43224c679566319a727cabf149d26e641b846486070bd418148c593722312725c5c1128d1e2e7738cf4876f0bec1b64033866a00cc1f243b180ca1e2a024c25104a601241d883b707d5391e1f28087081137160468dc515b534ee4b28d3a864f14b400c801b064d103e24586170812103c0468c929c8b0e641828e45141e1f22722c9d90916315271fc1af04112e1e0a88b869c6b10ec1828bda9c5f0aa46ae4e2b80fa3712712caa1171128763138d768143028450e4c6395e625c46314e198efe16da70ac2fb0fd1381e0f081df071537fe0a68263044937ee2da8c5c9bf316c454d858c85e718841794411811a33cc2084df38f6237c65598a8881531f3459f406f815201bc2184de59a6e38d23d0c2a10f4134961f28621192306546924409992210226e2c0af192237925b8cdab095a37145b84c5992323162641c2a1190537be3c28783048537b600f80190136185c2184de98d2227b43834de5815e01f4204483d832220f25ecc6bd17b1337e45c86bd0cbe337a3bac1d90ee91b0618880768b83157c2f78d7306f236b42e086c109f9290e5218f3e8a571d0c2954c219b6e308234dc69b0aa9376e1c68baf0725375600685fb1b73021c4bb4da98bea08226cdc3c3077617e2319c8270c651db64f889710ed9361636f8a8c98330a7460c44fd8abe17bc6b983790b921d5c27e8da30e86095c4844bf98a5a)) (q (ReplayFast.packedGroup 6 0x8ee2d986e082f316946914165983a0ea2094c15d15c103e63bb83f081eb13fc48140698bea152c6c38c1480671b5c17881650f6a0ce416e80f905e2059429e854d0ce617dc36584690bea21ac2848ab3047621bc2cf8069006603d414282810dae09cc16f848b1a46204c4968edb07020df454580b3148e089410f87d1152205e4048870b1b1e04a416742df85ba03e417881650f6a1ecc6618b8f0a7a153433985f70d9611a42fa823b10de167c36b82731822276c4968e63102604d424384831a0e02cc74742cf889e12ca0b2c2f108d203e43c0850915662a0449686730bee1b2c2fa828110de00cc16e8ac307d6315424184870a7a15342cf827305be3a3a07cc59f0bee01a436580330ce60bc416e86d704e603e454d84b5082a00ac06c802706720b7c2088a4507d614d444f839081f30bc436b816512e625bc25780f905e205944b78973095e08ec2cf85f700d21b2c33984690dae03643e589e90bea1fbc4098b69091604d460882cf1a0d0e462fa8307072108ee2fb86cb00660b7417d8a9105be08ea0b2c5f70d9619cc178846905ba0a0436b85f502ca1b5c4968a0b13a90596505870513aa0bec0b283eb15563a92382ca0b0e091fbe49680d90f963b52382ca41102517de17886d7141617da019c79f15320b74019826715662a22019c03315320594752406990de09cc03482df043d1b2e437859f04e60b7c637416590de167c178892d0ce611a413984ff05be31bc10f85f500d2082401287ca80671e7c54c867305e211a443786d704e63044541848b13da146427f84bf0982167c1df82df02ca31bc10f83eb0bea01a4019467390de0bc4139802300362d642cf82df1c391456011801f029e2a4411d446992321b2a178c86f04e6200c178441f8a6a2a64403441183f608ea178c86f04e6167c1e382f118de02cc68e813108f21042178c0df01c22a6c142830d1ba22acc23480df01c22a6c43783c70b3e1f2c139851514c2300c178832d0fde2a5c51a887705fa107a28ac0df01ea0a0436b8273109a19cc07a886f0dae09cc28a86030122087c0a882df133a23a2339c2fb0ce624b476d8a8b1abe02cc3e887048fdf11e417d8eed102519ce23c85f505f6204a28ac86b127511a61f586d705020b7406e80df01c22a6c3e58003156619cc23480dd0dae1454562467390e22aac544451594162cda234cab3180622c463c87ef1709107e13982df10de167c637841f08f226f220fc0df01c21f2c1014315829e26f216fc0b305ba21bc1408273062a0b7c06e80d901aa042407f810f1a0e3b6c000813b026a167c3e580bd083e39fc230441f96d6107c2fa4461895e27a205eccf3011a38ac05e431594161b5c62c891901c2037c68e8e0d0f9600044b984af18010b7e05982dd10de0a1414082730b3e0b7c07080df08c211b42348d1d15361f2c098813508220c343398ead156227a447c851510e2295c18a8a168ce7107c74c42df85be122c768859f050a1bca20fcacb15323a9216fc86f0b3e054416e828104e60b7c036806915463944111840905fa0bec71583eb155628d40368285083e000c50586d71149107e768841f0b1d0b7e43780b305ba0a0413e82731db619cc0088025077e167c6ec82de8ce702cc2cf82850dae17ec1f28a9b000204c47498d4701222bb45998839083e19ca576c4af01f1229631f8b2d158a229459b4aab8a6a2a6456146a387323ada16fc2df09fe14d475242df81660d9459185f51532032c05b82df0a12065219cca0b10e221cc3d98cd319861a8c599867904c90b7e3d5833881f322c416f40f590de033406880c901f203d45ac859f1aba02cc1f285ff1d252a1e29a804106c5280e047859f1d25268e54a889113e62bb449b481995562a3c544428b9cfa0a2c51447259cfa0a2c606461b92462b7a16ec61b0f560b7427184df156621bc1408273096a2a04544892d1a6e24a454c859f0efe22c45658d6d1dda12c230dc7ab1b320b74559886f04e6108c4b98a9b096a00ac0708a890a6a22da16ecab30f5621bc36b827318f20b746cc861b0846268c28c84ff0f96036440c461b91620b743d586d705be035406c8ab30f561c94087810d01aa1eac559828104e610a43bf861b099a341c76d87fb1806194409a84bf158a0e2c1c98a8908a21e042fa8a991ae1268e3d58d9912e62acc5408a89125a14d445bcbd909160ddc2cf8b931cea22da40cc8b11416323c59b8377103122de7768c548e4b34dc54087ca85bf2acc3bd877f1a9d0b7606e86d71162323c06f80e1156631e43d5863f05ba037436b88b115661dfc3bd42dd94061a8c16e88690f960b7c39889a285bb18fc45880df01c22acc63c87ab0dae220416e87cb15022a24496853515322a5445b873d0e49280e06f80e115661eac3e58d3715011cc639f8a030e61268e4428b47150d0b7e4788405109a268c16f486f8332208c412886f1a6e3b52392c73f109a1c944788a86947328e45f28a34950f2a1c5444c1193b230444eb486f8dae066443788731046209426084bf1a3a341c6a747d38ed61f4a6a7ca0b19a634dc32b83a313b1300648c8a97150526964588c8e9213330c5c74905920a095c48449a3934a268c39848b781a20a0436b82731c3230040e481311a9d18fe58b88b7155e18fa776c399073e360a774cab318f13b9e70d8d1c93d3) (ReplayFast.packedGroup 6 0x3b5409d88f511da1b5c13e803300ca038406f80dd0002347407c832306261eac1a184950aca22c44408891110a0554330838b0b6a0bac39f884d09ca203428342eb8d26029c60541558e5e213c39f877902aa1392158c77902ab2ab440687fe81f30c7419088b1178e0c4c43988310d1623b447a8ed5092a0d0c07c86610e5e213c22b82eb008e11ca07cc343092a2f1c6ed838b1c7a0ac434980a701f211440b7839f0bea055412542eb8a8a0ac207ccab3158a03e420242b195661ce44268ac501f3141c5bf8317159a28ca032c13b05021b5c1398065056224b4190892b0cc61b146f98c590f563a9429a837704320efc2cf8acb0c2e103c20489db0122023c046862707d61e9407c800502a22122158ced500cb09cc36b827d050204ec4f180650a5a0ac40a88397125a0c84175883912fa33944a98a410ce201746f984f31ca50bae69b892d02a214b44588bc7106e1d943af87630dde27a463f805d0ea20014426840505d6356c2458c0506490e5e45886db13aa2764191848b13e21ea467a86270cc61d9419786ef064a27a2158c6d70276278c4588397056220e441b8d36856304ec19082b112fa170469b42b1925a04ec19086d704fa278c458895313b629042da82b10822278c13986d704fa0a0409d8065014e091c1928c2e882319e431443978db627544ec83230f5233d43d28626864b22241298410856322c4377864f0de221fc4ff872e80cb22c45e388311a5a2edc42a8831065e34b429688b1176e2f1c191897d0dde1ea444488030562270c42e815100ca1ea441887751a6d01962028005064a0e5c4de803f10a201941048715157926f66c185a114650ac6696821912fa20c419186ef1112200c1e1852d13b20ac4245805d0d36394a42ac9d513b60c844de86ef1112193c378885d10aa2f5c0a889ff8cae16da42ec8030f5214b4418805d1ca6001420287751a6d0ac60a88831064625f43d486ef10ba1bec4ec82b10c4e1df45ae485d8e2a21724f4c15116e63a524f3c491087239324f1c13b062600cc052849f176616d24decbb50d4219e24bfc7cb0f1d11ce1dd847292770efc2cf8408920700fc03848a5892a3a621eccda304ae0f62438ca91148d21264268d5a8f27167c28a8aab081d1c2e28a8e988d0f1a1c4f146cb93fe33ec76e468b865a20c42de870a8ce303bc7008ac089cb1aac5a88ae915cd042e2438d44820f041c0858bb28433259467f413b82761b2c142827d04e619c43458a5f09ca2acc5f386e109c212d425e84bb1582183475284b307ca0efc29a821914891cf613089ed125612344ed46e58b6a373a272c78509ca2942370cab31c251a2e37286e10ce21b2c13e86d715662f9c52c84e10f061de46f78dcf0d151b96370827d0dae298442686e502760a142f0866e8dcb16d46e78b4b04851b8633886cb0f0a13945598a4e8da32edc366cac517d119ee17e8a2a8ce316fc09d82850cdd18e676a81990ce23b22271c919180d12ce54c8638893b0ddc43c4465953219ea037c61707d601bc20443a987522b2a1b3c61705f6308a18fc9651091075617e836682eb12745a7415b82620f9209dc6cb04fa1b5c18f813b0f0a1e0c0ad817503aa16fc2708be683ab1b5c13e86cb063e04ec3c287830efe056c43f86d10d2635bc313892913b61bc440b417591621dfc55987ab0afa21fc3688b3b0c4e21c45628c6d05d61b320adcdcf0af904ee55986cb006609f40ad80d901aa029454d8e0b149e16fc70d8d07027604d462e415b8f562acc365827d0dae22c40ea84df09c2138c27284b30fde056c4d18565116229840ba8bb708c9056e52c8b131736056c12185f509622b920eac56515661b5c52986e10f561b9454a81d48dc32acc52785bf0d96382c52986e104fa1b5c232469788a20ba42fa8a5c88cb1eac55987ef14be159445889a3109a213c0ba86930cc2195c22880a70d2e091c4388251106e11942fa8a2719621424752431f95661b2c019827d0dae037418f873d01be03843658a9a8e7b1b847058a4f14a616fc52f884d0d26029c6248ee6896722c43328d2909663a8a18fc0dd01be0384365803304fa1b5c3c1831f1aa6138476a892d0e150c7e3c180dd04fa1e1456082510d9617dc36b88b1178e037c07088a50cc2197c24a832d063e02cc1f281350bea0e4a18fc0dd0dae09f436587830f0a2b041408273063e1ce4349887f0af90c7e36b88b1178e229432b87790aca2acc3d58405158a00145f387510b7e2c0443f86930e7a1cfc61b8a89151a13fc02e8793063e1b12452c2e90e562b1443f85bf17cd21c669b83e7151a2894664486f8cfe306a424c9ed13b5201e4f389da8fdf24b41978a808eef1eac1c0470b892a22c45cd815b0e16029c57286650cc217d4312470b994a3102382c5b119891b86530877914a51a2e053868a81e303440784175958a05d44bf46cb850a1e3a1d4caef111a0ea2339c2fd1461060e18581828667037c07083331a3917de1298ac089672c4c45784b314b10cce17c83328b4b259c11e44b394be29841bd42dd808214d416e4471809a07ec0fa41cf807e07ec0e540ef81ce03bc0e74033850a00cc3c744698a6a14b4544441190060fc6296832709e60faa1c0c28505020344078847115020ce6546853517ed0bc63cf8baa85bf012c1c642dd90922a1a167c7b51985))))) (q (q (q (ReplayFast.packedGroup 6 0x21a406d8ad900b219845308a5f109a1cd42be8a6114be213453c8003158a0b9c5a4860309160c9a02ccc87086610ec21f805907d60cbc02340bb8dae09f4004805700ca01ac2508423140202ec50784a10a322acc604883b071e0c141cf80f101c61efa083c00914262804035805704fa041c1898139110a2d1c4488be70d5616fc5568def14a504e636b8c2e820f002425080331bee16d207cc88511222d42071c7850b7e293a05dced51d4a036c4d184fb12862a3c44286ab0e3d019602b8009094209f436b8065062604d418280e307ca3b6c0138a0f1402284c1c780f901c63b6c00484a100ca04d41f28027141e284c500831300ae00cc140827304fa1b5c05d8b130f06293c5288b4714fa33b205dc38f060a03c42be85870ae6041c05d80750be9041e1cf8305048e106404e8689076202dc66c89f7044903e670580f11566036c3c28b4714a503c61cf87511581038e26080b3016a0194182831300ae0a04139827d08ee382c5598ac10bee12cc02e80ef07d50196032857c80b3006c12880590495019603280090942283c01586d70f96036e6178ed51a7a31a2032c58710d22194435828104e6002413e8033094210d4507802b0dae15cc3e580651daa283c250892d138e30240238d770cc2185c1d48b4c80cb10d476a8df108ee24b454c80470ce2185a02cc0b7044a0fe411340578012015c02c832b09be0c3a02bca0f00b2267c18880090942019406d8139096e04ec023838b1daa272c02b40db80ca16f40198059133e0c4400484a101c60cac023838b020e015e008801500ad01962de82850066016400a831100121284140827307aa12ec03b8d6114c62acc3d587ef05e6362460a841f1bf900ae01580f080b30a04004828501b601644a28adf065e03e202cc0db05020a1402c8065065e03e655987ab0671019602c853f01b600cc1888009094209f44968ab30a021eac02383950cc2009c458806501f2057c2ab40f990ce16f40b0816709d901961f285bd1bed016607c87ab15662a2429a84b31daa24b406d803306220024250828104e609f445884d509ce13a46fb8e6b07ca01944e3805918f623f226ac009094200cc13e8641008e0e2c4338661004e155c0af83e50b7a37da06dc03306220024250827d09be13846fb88b101b6283c00440db81b63b5455987ab125a12cc32080470716219c33080270aae0f947038a4681f30024250803309aa12d426f80f9128a3b5226ac5b1050a0efc2c44381925a14d4281885e81c71eac559838080b30c446fb8ab30a7e269c2d08af315962ecc1bb8cfd07d61f7c1b3802709aa39ba02bc05700b2038a39bc7ab1b311c5647b898e8de329246488e9a85470a8c2e9853313011bbe1e68aa28db712f40af46d3865227b46f246c59442288c3ea8e888d5b0f942ff86d28d172afc6b44679893e02941858e668ccb157c2e4464f8232026c08b447795661eac23b4649891a001a314c8e514be28e22e0cde7128d15ae1898be8827b04f40a184348acb35cc1bc455d95662a3228ec3ad16dd01be1df806e89f734dc76a44e58042008c4524367804600741b343198412315401f8b9285ef0bdc18c874689732134356446b856a0b0c5a7446590620a3a208cab912462a121cbcd370852329c1f243438dda2cba199c53106c10c9649683f712f10c8e55c878c8643253442f431d9b86375a13ac04704e90c5e2d883bf0b190bae376873685d330444ed89731a6d0b8648c8c1081f30c442d88df701f10ac648c8e5e84ab25bc255424f877e37e20f6ca9705b9055645c855c8277036406a8a9a80eb01d4057843081f312f454d8edb01e3009c1c540db897234d406d80270a01019650784a1004e0094604839315661e042fa846518b5002600482850b6a19ba02fcab314a9002600480f900ca22c409d831300660a0413e86d704e61eac07884951566017c2df8b131496055419684950626198432b838b0d8a13ec33884950626376c1cf88a082ab1fcc57281ed1c79017e0aa8ab300ca1eac078832d0066125406e8df3001203e4458813b06260a0413e86d704e60bac2a284fb16fe017c03280f1065a00cc24a8df3001203e409d8313050209cc12786610cae376c1c586c509f60f442b58b7b086633cc40182b11dc5093e0aa8ab300ca03c41968033092a037400486d711622f1c09d831304fa192417480a7196a1e143c187791582213c12a824f0b76001412580470a6e0eec4f3846b169d017e17086610cae376c36283d10856369c0538693109a171c4018add0a3a017a175c8b1178e0e2c02386610c920ba40538cb50f0a1e0c3bf87790496001443e41ed83da090a170c8b1156a1922158c45900bf017c0e54155801201946a9815481e31eac07c806501ba1b5c4588bc70276197c55c872f05d203c418b8cb9185e224432f88ef0eaa0ac420240f180ca037436b88b10cbe0ba455c80f9178e03c461287d70efe1de443e40f1957200240328d530eed002607c806501ba22c436b87ab01e22b7c332865f1572227c493872f05d22a3c33183170012336c6c682e107ce10a43b98d1d17763ab425d833281e33b5407880651be62acc232832d006604ec18982810dae09cc24a88b107a215cc2be8acb085601dc2fa82eb15c903c60788064862f2a3c54a875485d719841c9415595661dda07cc13b0642) (q (ReplayFast.packedGroup 6 0x6ac1d08d591afa17243ab8e39128e39c46078c53051a329c2338f3f1d823cbc3dd8e78851b2acc491865f11f238ca109c2c1055a084c04f86fb0fb60d044f886f714161af4156842919a6330c5998d11125a211445b42139a0e0a440c68cd10bfe024a0e3c5b30ff106f63ed82c1055a0bf417c815f037a0ab4160815f04fe06240c68cd10bfe024a0dec2911a0e10a437b89f10df6282c35e82ad0682334c6618b331a2224b445b8895108621045198b2d034f2c5c45f415f9a4224fa04fc7db0d7a282c1748cd70fb61af449e8a0b18b2241c1748429182224b45ec897300ce0ab41f0853514e20ddc04f810f021a035468383970efe300c1e281bd0fb61af45058c59120e30445ec8973013e03541cb8a7105d21dfc6018109125a14d41bb83e1055a0e841cc8b93112a057c2df871f117e069a0dec2090726011418982ff0e3e2e4c5838b1717a61dba0d3c9a111a9057e1608ddf048e23fc2fa409f8f9e35643ed8b590d7a30444968a0b18b224f429a8a7117b225bc4b984ab1d72244c73e803500ce33542af85ef018e36c42568de1046e39a46258e891d3e314c0058a110b8628a4375890705d23d7c77882c11b6e3e3415687ad052235ac2e481bd034e1c2402282090732027c79f877f18063cbc3dd8a5f1cf2156476087571a4e119a04fc92d0b660e5c04f8ddf02bd06f61bb82ad01222f4c5c9859f073238fc10f41a78e361c5c266411b81860b046fd80a50b6a127c1828ddf00ae03141f54101932a071a05fc2d109e1019e05f80c30582019c44487db190619e46e48b59019d019e06182c1055a019c06182ad03120634668867902020a0c2ff83db16b2122420f410181861f6c5ac83bf1cea167c04782f30239019e627810101862d641df80668203127c05285b51bbe031401240cf8912280a062c11b0096045a033c489083d00d601a8d590f7a1f3c446806705ce17bc23e855f19d233545cc81bc80cf019c01a8d59111a22643e787bd055a03140678c27055a00d46ac87bd0f9e22644468067018a33a43e28d7f06f211f42f7803119aa06042f48289019203343e5870c819f33a423e86f0818b060450d80c5125a0cbc54140c5893e01540de85e30bae151435983270762341c0a6826316e637fa060c7830ffd019e01a8d590f8a35fc1bc888d0f9e1ef46138067006a356444687bd0f8a0ab438086e70cbe2ae449e80d10bd6175414682c50fed019e66a855f0bde00c467486e3082100d66ca821308fa33a401a88890fb500d610983d10426365423e8ce90986157c66a83f90bba00d406288b50106040421a403585ba00d40678345018235ac6b983791afa069c6be8d7f041a11f4674855f19aa03141568481011e019a16ec213065a167c6ca855f19aa084c15686e707aa0fe42f387ab05ba010422f85d10bba37fc39b83650a6a37c2033c21f00ce03f221ac4810ff90b761f285e71b2a11f4674855f19aa031422f8679083e36542af8cd512c23a9417c82dc883f3a5c047811b007603f21fcc2131b2a11f4674855f07f2335220ccd950abe3354109847d19d20f442f583f9818a0cb4240849a87ab11f43ed8ce88763060431141ad830206b46b58d7d0ac90ea608c8de286831ebc4958bd4861f22e4187432786160c9a19cc18f05110c9e1a0838a861f197c5078b0a8427084c6ca847d19d2130c1df830f111218746b58d7306f216d4193430f855a0c3c2cf8d950abe33540478c56861f167c6ca855f19aa023c23e8ce909120c3c00c81190fd21ff417c8c71193d0c3e6ca855f19aa12242cf808f08fa33a4156830f05f60be43078c9f029a087a187cd950abe3354244859f011e0ab43f4801d061d0c9e4e289cf0c2e264c5d383051bda082a18dc01d1c290c3e2af8cd50912023c23e8ce9018639dc30742139b2a157c66a870117b225bc4ba8b5909861b9c1098a0b0dfa11f467482ad165e10a44ec8c59125a0104244830f168a030c6b58d7306f235f416088830522320c0d685fc85e7122471582f3080d0c3e2af8cd5091211f467482ad11120474047859f140638ac62b8407193e0bce17d860e842725cc10981eb0abe335438089b485cf35ac404856485032dc411b427385361f620b3c9750b3e04ea0afc3cd041225dc04085f48277163c5e0858c827307940e28460820f24b41968caa81e3283c62140ef93e21d82071c97d0aa9036e4168e2680db053c077822480130024142878e808700640108d82805b00b402181ca80cb185c5a083ea80b31fac46b4009801216d4142866e804b16d40124057813a01d41234025877e21e2004c02500b20a04139827d0012015c33884f708ed015e0368ce48013019455980bb00660024250805681773b143d584770fde0dda02bc61700ad01b60328025156600242508033050209cc13e88730fde01b427a86710afa161c24e406d956620dc41c8aba80cb01645598509134d015e2c38688804b15f402b8b1304e60a04142827d08ca00cc1df8ab30012128436b8783149e0c4c21580a7074e28045098065001212842be8057162609cc1408033077e01645598783149e0c4c03b8df712921b5c5d784f70f96009401385471a5a15ba032cea501b60c6c388405980ca01641398281050a09f4232810680b3002403280d5141e0324036806b094200cc139827d0dae22c405d8107104e) (ReplayFast.packedGroup 6 0x20944118d37077e046c5058c1119a61bfc1a043a78bd623ec0c483da85e31a9c58e83a683672c6c0d6c1910986031c1ea8de10cd2104c6ca847d19d20a7406181b305e20ec40c481ad1ad635cc1bc8d7d138a1f6c2ff85d9075233445ac86788753010414e80c309120ea42ec8cd105f232bc22c8d4685e311f4674832b19a217641df41919ab20644496832f087506466ac81910bde031c00583f905e20fe400484110bd229ca178c2e71b62284450f84ad16e2368c40d8d59110e22b4178443b8f2e2a6454144359b6e002c12b8a14883f029c3a08b268827002c6d88a1088230fe46ac81910bde031c00586f11b62284450f8b71095a1d9c6d143f9832217bc063800b1ab237843348a111b620b9c3788b5683070ef40c14191832211f467481b31ab21e7c1fc851f1ad611f467484dd0bd2356454c8df087f3356423e8ce919ca0eac00583211b6e095c50a8a1f1bae370c6d78da31046209427d4321905a20bc27d42838ca220020d9c0c3058213ba0c8c3d5031e06040c48d6b0a3e002c19081891ab206cc0c8847d19d2030c14183f90902142c24d43f9911a11f44588bab07f220946ae43f98d7633a42ff8d5d17fe208c08d8d3714162fcc66943219bc219a45088daf1b46095c50a8db708fa33a46ac85ff0bb20f9433c8cc115320c821f0c83711150f5619883d507c20f542f780c700160cc40068de1006e35ac6b98e571b62284450f8b71095a2c6c6d143e18cd217bc063800b001a28446d88a4905ce00da1eac33108fa33a45fd43c99a6e2a321e2c29b05110e5e5588c0686b3169c20942ff8e860bfa1a2c0131ba90c9e3bf85f08633023c2cf8c7085ff216c61042f3952e35020c6c02303190b7646286b085a30eec34d406383022f4401980628103020404a83c91a19054e2dc84f0829717ec59a41478296054c2608146859f085c3188c7485672bcc753840517fa257a157c253087e2f12146c3d11a290a2e2cf85e9096a1652138c23114321f544cd424f891e0acc691423d89123a4a11dc0011875084e36786a10b5d055650581548403167c12741c787ca00e469241bd93de17e20dbc8350479069e4fe880682bf296c4c2411788a6113c6c74109896a17a403340f597861c22049c0d50125019e1df870480c717ac626405b891611e449e4057896a08ea01ac06719aa157c02b8889111a36dc01a8e490bde031c6d884ad0ac2002c50885c300c604240d3805a80fb39f44898a2880b73b3424f85b5014a3e3415683bf0b3e200c0218e2d0cde0e1c6448e1f10f20a2c79f815f0096127c05282ad19460b0443582830ba6177c08b8c6b00fa016c49680f50395057e7af8803128e34fc0af8725145a24ca0d3c05711122f740d380570b6a222415683d1065a38b40db82ad00ae22245ee832d093e16d44b082010b3e200c021866f08f23bb42ee881306320bec1fb84030a620fac7108270836f200c337845f0b3e1a6c03e8064834f2d6450583bf18b238b40d3892d13be25bc4b984af15662a020d3c2ad100602942da849f031a0ab4401859f1c5a019423b8376831b0074182892082bf080c233410980ae38b430d40af982e32c204fc20d0889018e778805711120ab4401809f0bce11bc05788891de2179c22f846f055a167c4018ab300c6246477683190a6a3a92057cc9d00fa185a04fcef1078e2c3a03ec20308ee0dda031c0631006167c77682af0631018e5058919180238343d982ce80af0ab402b818f0bd2286a02bc2c1055a01f408485d30bbe018c2ef85d30b6a2c7c160810f0b6a02bc18283bf16ee015c1f5810d01fe31ac04f40af877e37ea031c7ad052206240c687b1093e1f6c35e85ff0b6a0b0405282470dca1e1458f8b77027e015c0bd83eb0096380c5598117024a018c02d8b4f015e31642988a81125a0822084c2c10cf2057a057c7270e521fca04fc5f5120501f63ed8b591d72019c66a855f0bde031c00580351b6228442568de1046e170c04f89f11cd2312c36286eb0dee3d7c77882c11b6e3e3415680af0a6a3cbc3dd8db50522043c08681ab1cfa244c7448e9f18a601f417e834905f20d64683862508523cfc5598e7915163b0469b84671666251c2658e49108628c203ec7db16b23ae404f89f1015e14d41568db5143606ac489803500ce33542af85ef018e36c42568de1046e39a46258e7d1d123a7c62982c10522035408487bb1e5e002c50885c30d8a1bac24586f70df6282c7af86bd1de236dc7c681a705820f2c03e80170c42204c2fa85b51bbd069e6838cd7038e3cfc73c8ec108ce069c1a08cd3128e2ccc2658e49108628dc44a8b2c8357248c70240af8fb62d6475c806719aa157c2f780c7001600d46d88a11095a378411b85c3013e27c47348c4b0d8a1bac2458f5f1de20b046db8f8d055a06f4057809f037a1f6c4f8848b16b23ae40338cd50abe00d41568213036e04240d585b51bbd06ae3ed809f091627c40de821303560cac26741ab96b2185c6e4848b1a8d02be0ed8d211436057c6b581891566244c3108ca7107a0d8c4098d5903560e842e48d7d051a1d5c73e8e391d12251c74f846718a63b0448a407d9c2201f42b3824680fb02bc03e840c836f005c00a85ef018e002c6d88a11095a378411b85c31cd2312c36286eb1ebe1f6c77882c11b6e3e343d682911ad618841b18813036e))) (q (q (ReplayFast.packedGroup 6 0x2a440e8815101660a6413d87cd026203ac28e80e700990a6624483bf05320eb420688c11a4916360c982a103b515c61df81930eaa24b439782a103021d5c48c80410912060c351858d15e615c425d8e870a6a2a443a181d1103e1f340a482fd01d601322c6c59f077e16d42c6475783260a840ed47558e5e1d543ab83bf054206042f48571097614d442f475783260a840ed47558eaa1cbc1df818105421d5c2f4856d097614d442f475783260a840ed47558b3e32142f4872f03020efc15084bb0a6a217a37ec2e31ebe1bf2073c0e705c91d0e1df8181054212ec298804105460a643d082c90a3a0eb417e8b89103d0dee50786bd06f5103624483ad010a103420582fd1b491cbe0c98b570e491ca63678dc68e4f282c6d0472595323a72285c8bd1426142a38fc9630bf1166e2e9859b0b1d1c6e17e836c8e2f3d7c4e446df92463112229cd370dbe114a38acf5711c51c161f5832912151c0635e8c588c6f3cbc5bc4453979218da227cc23089e114c5a746ff82e6156a018c1ff00611bf62e48f570aea27240b946f79e661bda2e2cee50b891ba63748f488df7326453346f799323d22378ced7147d1b9e76b8eea8017002c50a4681801628422e4cf8d14d916ee7c689e482e73e340b9447b953211ea19cc6bd067113c638a83e6817b33f403c80bc882320842e4436b8d861a0200ec023003906a606a836a82cf25c40b341a5835206921a3c34709e102fe2dd80be87b70de420840e39056038a0c1c32b030500de006803686f30f541ed403180620de236bcab30f562a22362c2f903d91b063758a3c876f0e641db457b8af611042e546b194163772125c6d514161ecc53f87b51986275204ac0950495064e0c9863917820afc0cd80091d21064e31c870d0c7217a2027c04f03251a966168ebc8d13157c1b24683939e27142f1467195fe19f456287b88cd319f4202465985f208aa12cc2590be918ce2f586248c630c4479f4625892a0cb46fa46239566171a30ec4bd02ad17f615089828bef027421f8c888be310945b5404d8bea01341f544e5860a13920afc2d702bd17be4db881e8977010471244458d12111425d43b3804600841d9401b8032006c1d945e79d72110472c45e3877e185c644415f95522a3c0af45dd8fce1fc454445d98b5216522ebc62713ad17565b385788ba309c476044739ae611ca2d3cdb70b4d11961188464867327c448c83388b932bcc58a40d788f20cb406b45af965616ba233ce7108cd169e4aa85a68b2725545b3445588aa082a247cdab091d119e22c8466866f0cdc23c8a7a856702942da8b2884bb2ac466e42398b6212d42c94233846608e412e82b28b7b378400445b992ca2b9a287c3c708f2143a2d7c91306dd16ae12b8bde8b4f36fc2bcc25717dd13566d184d48adf023c4e8409f9afa35fc654809f0415159e3d98a8288bb24b4245845d13ad01360fd804d00e110d67388434896f198425b442d885a2ee421944af87ce12bc6c545618d7a32ca2afc5f504be305a2abce7311b9155616288af050d073605c80b70399147e50586d5115e3682285caaf1af10fe661383f880ff035403f4503830a14b456145018b621b02173c3d505ce356227ec3110b7a127c704425384a63a02240cd6b0901119e1b784670faa3a1227dc03707c913de0c7829b05250f0605183c11b71097e04e85ab04be091a27ac2c511620a1a278c1a117e113be35e89f113b113b64f88d0289cf362c69b44e18e6a2cf45c043d587aa0de45f08b9d0cc913762df85b314ad13565b3825717dd133e6748c27119511ce0ff8378803b125400e830508e513360ff88d0899706045e840cb9c1e032c63f44bb9522110c2238d8e896f01543f943af8b620c441d743098b620c22251c0090525126e20984ac851716cc14540bf894602fa247cdbf1af507ae0f5837917c22e741c24481836635cc5f082e71ab20e1223ec3db12aa20246ac4281940a0a021d3c00b0826284425683a688f70efc3c9446f92da21ba018c1b30061119e7508c5288cb3a8463044619d4228b222fcd3f0d89116669f8e8a8877312c362443598963a2a20cc51f1b61031e0638dae8827031c6d8400b818e002a208c47b119d0fe623d88d687b711ec6d643d58abe1a921dec55f0bdd07ae23e86a483b3076410b81eb1566153a0dac579120906960d281b4861f1b3c34141978af213f20a3c197028d010e35e830e803f007c02140e38d9e038a01bc331006d0eae4198d8a859f079416743a98b6a0f5c09d41138cc20b14089872e836f25b40db4111858a029c08887348547121c1514367860a0d9a19cca0b1986278210ec91913e2189c2fc420f823639a415883ab0752063c19c852d031e010408d8e6901a20024107808f043a29bc2c283bd04790ce619c863311621eac6f543ab823639a448c8bac8753046c73482b10bd10a06508828086730a8419c43a7846e1362140c28109b10c763d58322835b249c0d641b388fa17ba0d6c6590f8106466db82570639046e0d68191075206b40c884c3018e0f5414e811b035a064426180c7001606cc6d18daf1422287c5b8841907561af461787ab105a20bc69b8ab31501046e6db84350582095c50f8dd71b8636bc6d186bd074e046a1d4c4c3018e33a423e8d950826287c6d88b711b462c6c25641198232022c07e411b8332) (ReplayFast.packedGroup 6 0x3b0a0e5c1dd0395097e23e825e89ab11f426a44af983a12ba0d2c5df034911fe2f4847e8a7f14fc32440dd8bd60372266c7ab1b810166266805886d720ac1b5447d806211f221fc5eb0a75069e2f5826081f31b244d18663034e1ddc07c41a5859606921d7c19f1876341c1a2438d920e329c5e783af192e127c1888cd107ca10fc21c843d0c3a17d41f58205009600fc038838d024a245a3bbcae916062b9a231c907191a0f9203fc29b00fe118c6374563956e158a3b2c32f058e1acc25d829284e7167c13983cd0a251ae64f98a95126d0ae640e8cc1129a0ae232bc5b3093e0c440528b1f12410bae0b1854b08e10ae650588b90d7a1a9c6088cd30cae0bac35c4297852e0ae23aac929125622b43648cee85c327c417040db8efa036a112c2631d06053c11242558bd217ac73f8b8f04aa0c8a049c3cd01251c0e37c875e88ff12d423f460b9afa35fc654887481f31eac07c860a85a30b4403246ed810e1d52321c8990c85113e17d844e8d1b18ec38143e18d9220e41f04031806204d223fc32f17f1013e06c804e86831af445c8ab9141e11fc109811f127a231c3768340853316bc14c84668c87201432187d285330a6473e44339e5e1eec16e409b877e34e46f6809b08660c4c2f04645903a28722f3cecd08822d6a26ac1ff09a905f676685e682b305640be40bf8a8202fa2e0cdb719aa33a41bc85c08c7b0de46df46298b4e2e0a120c23f048210aa277c7a7133108ce24f8b1f10f107463228af315a607443b284ee83a328045098645046627c4579862915a621340e880e301ea225444d863d0d5e36443468a388cb7246432d8d9b17b51dd663583ea8d1b237c5a941d18d1a07423b9c2c90fc11dbe55f8c7889533b3422084a8872f24441cb476593e2038c39c878901ea1d94498892f1a8117066df85c08bb3165c2ec4767856217a23b0c7b5123a2a0a3afc9b318311d5e2208cbe82fb053c0be475595b6102c6cf84068e87159c246470585361c12397c5bd18991c160048ae28dd30a6c01989568d4b2edc65a469d9ab20de46d1825e8d13282c59b4649956631e231ac4bf0982192200cc0190c69194e68e862c82a7054c61246499876341c5aa43ab8ec60eaa31ac0210f322e44449460380720db22f8c6bb111a1f0a2f7cd0717510eae3cd83aa878b060467183c5058a1a722f6c73b0ca512ee14a84ba812b02541f5439187220faa2f2c34f0ddd0a0e3c188b9050517561b380648b1b0e7c5b54581854a305a2bbc6bd182515c6505870087630a6c1d8455f877e01922a9c16f00c9149e279852a8a3b031c34044db8d92136a287c7b10f56154a273c69f0d25133e1da86f889770a7c60b40dd81ba143a24cc4ab1ba50fe666a83f8888b3354267443799d20bd2206cbb3060a1efa1fccce9184e01621ddc2571af50dd655f87830c550cde1dd85ed066d0bd612b8db71b4633541fc826c85cf3cd437442998d6a39a213dcab912462a6431a425f8af217545fa83da83ef2a643cb8a8883eb1eec37d41d58f2a3aaa0e8c7390c05054e3c8815282d30a6c293415d92e22e3a0a9c5f307cd04d61de82e681d7010468040e7883212b2060ca991b0902b60568812813b12642f28152809b0304496809d009a1cbc0c982a103022bfc491892b0082039c2f485df0ba615dc2c082bf05221b640ae81cb19b217bc05982fd0f9a04d43b482a103023abc66c853502d2335c3248d8901d61cf20e5c1f903ee07840ef855f19610576060804d06522532075cb7d1cc5039e0c982a103b5030604e804d03261cbc150818100820afc5ab8ac703b60a442ef85d30b021b6413084a114160a640e5853510bd02c6558865f095622e4060409d809a064c39782a10302039c2ef85d301d624b448c89291256010401b8aff057e16d414881d5016227bc0ae81f903ee02740fb81f9123224b42148a9d1a6e06e41948688813b17fc3e6809d0a6a29d42fe836502a2157c19488d909cd02760fd81f703fa07e457f830b135a20fc17e8c2d013a26ac21b83290922097c6c7415d809a064c39780e70bbe174c075892d1256246457f818105420afc14881d5016227bc01b8041039617bc29a82fd03a2001c4098c2b07320dd413d81f502ba17fa0eac5b500820a840c0895b12d2123421487cd135a0bd417e85ef03f207f40fb81fb0d4a2a42058c19301ce17ac397818105420afc14886d90b6a03ac4968923006e01042e985df009a276c2508a0b03aa14d42fe8c5b0266084414c85ff085202c469b83290abe17c412141d5857e03ac49680e71232013457f80370082174c2ef818103a207e40fb82990bfe10a454e8d3702a206e41948a310abe075214cc1fb03ee07f40fc844483a316d415f872f01d624b4491804d15fe00dc02082a1030207442f782fd000e3624320827b0bfe10a40a480b10e0a34da13dc72f0326039c2f480eb0082013457f8181054217bc17e81d1057e0a442da8929135a2acc3e684f9029202c438240eb8326039c2f5804d0e5e060415082bf05221b641308a0b0bbe174c2f485b501d609ec0fb84a103f607f40fc89ef019a217c2fe81ed185a21840a685fe84f701041508181039614d442f40eb8bf2258c4b38cce81cf064c15081da809b064c39782a103020efc3aa892d0ae216342ef85d30ada2464020848909761a8c74385350a62)) (q (ReplayFast.packedGroup 6 0x38406f8c6315e613bc6de8d3711ee0b3c75a8a2517ce02740ab40359246230c268401d92261af42208ecd1ad633546ac86651bc20ef409a849b046e0e9c55982a3077e16d42fb801d0bd6177c077821d09fa029462e8ddf046600d424f8c951e7e17d44e7803f009631ac2d3807108be1d040928de919963ae42988aa509c63bc42208ecd1cd2127426d837f0bce06ea10ec0ef003a309c6ac8de1156633a42e084e3021906ee73e8d2b1706176c0f48ed319ee0bfa086ccd5077a04d41d3849b046e117c2f58ef10bbe0efc2da85f70546244c61384411d9a3564734843509b61c3c2f38d2b0bb639a477884411d9a35ac6db8cd51e5e1eec37d85c90ab605cc3c482e30dee3cfc67b83111da6279c11484eb0aae17441388eb90df2230c49184d081df00742ef85eb077e16d42fb82a30d7a2acc077810d09fa0b040528c5d1bbe08cc24f8c951bde0c4c2fa803f009631ac5298071024a332c298849d06fa31ca086cde119aa0ef409a83a7093608dc23a807d12263b342208e7d184e35642e08b2b0e1e33a400e85eb1de239a426d8b830bce34ac2ed801d1a7a11d42f58ef1077e16d42fb89130d7a309c2208ecd1ab235ac6db8de119aa3cbc3dd84ef0df6189c086801d1a7a13bc3138af30f763cbc23a85eb1de20efc2da85f712261af46138d591ad636dc6f08cd51056038c57382a702be13ac75c86f903d205f43af87810dee0c7a086cd371116277c75c8e3503d2082c76984eb19ee1be437b817d01fd03be48c89f10ee203bc1b840ff8f121e043b0401d877e2c3c1df85b50bee34f400e82c10fb62b4469080a50cf2377c1198c950242043407f8cd11c3617d401f80710852286c2ca81bb043a0fcc1f68360803b00747788de119aa0ef409a83a7093608dc2da83bf08ea01f44898ecd088239f46138d590b822cac3878ce91a7a17dc35e8d6b1b6e3cbc3dd82b109de3414734862709b62e0c2f38d2b0df6090c69e84ef0c4e2bcc15887bb1e5e3bc448986bd184e35646b58db71bc2335441580e315ce0a9c0af84eb1d721be40f4817d0ebe12f2121cd371116277c75c8e3503d2082c76984eb19ee1be437b817d094d05262358242803b378466a83bd026a0e9c24d82370b6a0efc23a807d12263b342208e7d184e35642e08b2b0e1e33a469e85f70d7a2acc6b58db7065a125400e86250416037c27588531e5e11943dd82b109de179c73486f90c4e15fc1388ed309521bec1fd83e71a6e000475a88db14ca334429a849d08ae18740a4884d1e7e0b8c3c486cb1eaa2de42e289b11d720a6c34889ed0fa21c221fdc62501be0efc2da80e10f763cbc24a832d08f20a8c2208ecd06d6029c6058c4908621ab41888cd1087a3cfc38c82e30f121b2c7aa8b790b8a26c475c83fb07ee16544098e1b0586305a124c73909cd055e1e382a3065a11e42d98a9b197a09240ab85d91a3a334464782b5182e26e4562867b102518a62ab85d0879f1af41e746198c5207a2230c649121a11822c4c61913da1b1c3468d0e8a9323d44a5854e824319e409044d184d2333a263ca0d16310b5e16b87fe863f1e243b042d99e5e1eec263415f96020c7c5008a1313da1a44277888b01c60dac38987210e0e226c44a86ab186e19c416c815e897b1bdc253c781094d11b640e86d286e724b41968caa864b223440b41c18a9207020dac4d11b6e00c42d381b51bc2064c6b5422d8d7a34ec1928bda845332a410584c506cd07061618eb0837f331c65384bd14c906be15f8d9682c317ac23680e101be2a6c2c44157865a2cfc06f8d1d19a205846238157187e242c0e081bf1b51020665385eb065a16cc2cf829b198e0dcc25e8cd11a3a243c0408087167e08b411481b1029e06bc6d446fd9a561d7c171825996f23d5437e42498546329c23c83c7013a17ac19685b3058a2cfc06f80e11a3a334454d8161188e30fc2ec8249121607040df825906c903e64b887ab103203e237eca690e2e1d0a155c46503d218dc3ab82aa8d733b4c75c81e8894f1e247aa86ca86732bf435c4197952e0ce2069c441032e3b342e884a91da60b8c2e28a6916f21c5c3bc857501a61bf2024c7510092129a192c32519551d1625588188e03110476686bd1de20c7c3808eb91cd20a645c185e703d234ac76982e319ee1e245bc876084eb152c1888d8904ea1d142508399063e01923b0c7791eaa1df42ad47458a960c446c487c90e8a185c18f80531c8d1d0e3be87790ab51bfe35e81b711151bf67aa877c8d971de43be85748d831af44f68c8113f118de22086c08b771b6c0e344c7949a1bf21edc51500d10eee6138ce919aa08dc6f08b1b1b460eec2638d5887770f6c1dd4567854e082c71a8bb689b71af421a846708ca3ae45c189ed127a39f2263c8af0d950aae6828d2b05550ce63b089190ace0ce2243ca9709b624643b0874285ff1e1c53485c90ab605cc31b871684bf368c12f42ab85c61bec2dd87890dfd065e0cb82ff1ce6131a0bcc487055605e204ec549058602723c6c1891cd511ce24081b308e51c5e7ac87168b773d5c2dd471d9eae1c723c4cf570e2d1e0679989ba88b339cc22c477d9ebe215a2e4cf5f0b911de67af89968de3355c378446188c21bc2375c6eb0de11c3e6ab8a2e8cc7355c51e464988c228f21bcc3790e1d11f64aa870e84e309c476142318462) (ReplayFast.packedGroup 6 0x2acc00e859f0102149c7748dd10a6a213435b84f8825724b449180e11566138c79789231cfa24b406940e19bc22acc00e84e31de2037c73a829b0b6a167c1df8eed1566138c07080a5093e32541f183f71025038600e82571b4636dc66a813516862fbc1de80c7032235ec55984e31cd210d44898e7d170611942f38ef11a5614742e1845f1d9a11043878f2f0afe35643dd8ce905ea1be41188ed319ee06d437b822d0c6207d206fc01d04ae368c6db8cd5026a2d0c5f783bd018e06446bd8e69086a244c73e8b8308ca179c695851d0b86117c76684410e1e3cbc2bf8d591d7207a47698cf70dee03fc0fa817d1e7e1be427e843681a7007424a847904ae33541de8da3018e06446db8135168635ec28e85c31bc22fbc22f8ecd0882244c73484350e1e2e0c23285e70afe39d414d8d591ad6167c01280dd0bd6020477689cf19d2189479f8c2710260f6406f80e10a420be41f280d3029a3ae4201821e80870e7c01f812a801736dc12b800a803b00743d58ab3150224ac4948e2903310076021801d198220744a68b1d1a7a333c42f84f111ee289437040438e4a010c0d281bb0bbe16d405ac29b0c0a241c24f82a3077e0b040528679192a02d43568cd118d6257205ac3bf070e1ab405a824c82e73cbc2208ecd0e1e05ca0ddc3bf0b3e30a20b9cd0508ca05ca0d2c1cb003905ce2f381ba82c316c415183bf034a0e32021c043003a104435e8ab3117216d415c858b02c218ca021c725043a3cbc0fb85eb1de20efc2208ecd19aa0ef46748c270062104c340801d1bc235641bc82370b86244c0218e7d00fa05cc0fb85eb046505ce75c8aa51a0a05cc2da85f70b3e0e1c12a8181057e14540d48e691c620dbc2f38d2b04523cfc26982eb0ba905ce4898c2719d233541de8031082635641bc82370f763cbc2f58ef108823b342d785e71a561bec2e4855b02e61e2437b8cf71da607a45c182b11cd1095635e8c2719d233546b588b90ace392a121c36707d508ce00e8d3d08d9010e00e81f70bd61af44918a0f008606ac31781a7030211ea10ec1cb003902c62df88b90bc2084c05841ff91320ce43b58a990a161af44f68aff065216243a58aeb147502c655985c711720dec47a82f7016107de0fb85b50cdd010e35e8a0f0bda248c558850b0d161e0c66f80430cbe22e43d786a1158a2f5c3fa85490e7e1b844a88b0907be397419c8bbc83ef072c00e41ef80ca134c1b341cb9a7a19120dac6fb0dee08720d7c73b0c962f5a092cf3f05b1048668d8066803b007455984e280e32acc038401d8e4a0072087c49f01aa341c310830b0b1a248200ec125003a04840da8255035e043c06a80550dca1d740f78d070c421f8a0d7c181057e385a092c121036a17ac0d781251cf906be7348de119aa0ef46ac83d5093608dc09081b50bd62d6475c801d03fe38ec2d38435074e10ec0c081cb0f763cbc7788913057e2e0c1558f3f0a9606bc12a83110e5a109c70b802b0401072e09081b50bd6318c414882b12e234dc50589de83833cfc11441bb9a5608a20dac01d057e338a090c1210353246472f41218e4a04820cac49f18ba0dfc24e4121803a244c0fb8ef11bc233541de8d5907aa126c11b81ff1cd2309c0908ce9036a065469584db0bcd06566f08cd5077a35641ea83a71cd2126c11b843b12263b34220801d03fe309c0908ce9036a10d438781f71de208cc4698e69032a197c507892315661af41148f3f035e2b943f28a80832b39f45c182a3077e244c77884411d9a3cbc11487bb0df63cfc2e48ca70ab605cc3c486f719ee3b4c0f48eb915661af469e8195125a36cc3f74195857e1cb40e081630a9616d40c081cb032a10a430e873d09420cea090c2a30b6a0efc0c086790eba241c0dd8c951a0e04841f2803f073e10e421e82970bbe06a45a783f507de0cca119c44103ee3bc47668e69003a11d473e8cd503fe309c6ac8ce9036a2e0c48982331d7207a47698cf71bc20ef41ea83a7093608dc21d8e310e1e234c69e8ab3003a16d41df86bd03020afc79784ef0dee189c0fa8f3f035e0bac053836b1a6e0f9c54089df11b61f9c3f284a10e6a352c43c42338d7a2bdc655892b125236f40af85b884533cbc3dd86fb05c608762e4878902e6156a0facf2f0f76096207fc2e71e5e1eec0fa80fe83ef132c00e409d88f2027200ec725003906ee1df85b5046503be55981f6813b122c1744071925a1fbc07789de803b007404e87db156601c457a891909da03bc43641578dd62a942338edf1dc2113422a85a680e3378466a83bd026a0e9c24d82371cd210ec3dd8f2f003a02743ed8b591d723bc403889131ad6356433281251cfa38c40ab801d013a1f6c09286e5093e0c4432b84e9073e0b7a0abcf3f05562e0c2d389cf138a167c1df85b5014a127c0c68064808f1b9424f83110cae13a4023409d8f763cbc00e809d16b23ae47788de119aa0ef409a83a7093608dc6138d590b82117c35e8a0b049233a403889131ad636dc1708e6909b6049473e8b8303d218dc3ab8d051a561bec2e4855b02e61e2437b875f0df213ac4e789c5054e02342cf83bf1db1049669e86df0f4e2422077c7a7198502761768071803a282c35e86771a7a01c43ed84ef19a501c600e8a0b0d7a34f433b807109de334a038c5eb0d7a282c1248d3d0cee1db45888ab30c4a)))) (q (q (ReplayFast.packedGroup 6 0x10e2da8081012a016402382b300863902040c0950d92167c04c804700b20b345588923140e1b7c0d588f9077e04ac09c825d0f622aac0408909013a0b4204ac04700b2025402c8047059a338c26583b101321afc0c089230356043423d8c10812b0b3457780a50b6a1d7404a4099808e016405282cd0b6a1d741598e4115de02641df804700b20b3457785b503560e5c29a819481330254021892d1da9025608783b080c73b3422089130e1d0166392801d0132037c0cb8e6904ae33541de8da3018e06446db8ce9184e00c45a18d7b01a601643a684350a3a170c21d8913016a3bc45ac84db1d7203e43ab8d2b00c6176c220866280c7037c05a8b591d723bc4031801d1b4633546db8ce9184e02640698059032e011c12b87bb024e3cfc07085b302c60aec2a58ca70b3e1cbc2de82bf0a2a0a8c0c085bb0bbe11c41e680870dda02542048483060e1314227811701e503860708f2f0369049e031822881f307a45c1861b1cf903ce29883a481c300c45a1874d1cd209b4314875f0c361be205ac09901be065c00e84770169018e04c80df141625c431f80e1008e037c03140e193be03cc49480f881331c9400e825719aa0ef46d180c7032236dc6748c2700622d0c6bd8de117de034c02c826d08b2244c06f80e116b23ae41b786bd05c239a431487570a3a170c22f86371de234ac2ed8047057e14540c081271de21eec04c8703020d049e00e859f04a617d45ac8eb90d7a0b8477880470f7605746a48ed10df224b424588131e5e0bec37e83eb05d63cfa070c4cb008d037e06f801d0b3e049c3798da31b6e33546748c2700622d0c12b80d300b21d341de80c7032235ec0048633013239f4595851d0b86117c48981a91cd2136c070412781be002402383c1189a160c0c18129038d037e39280de820f3cbc0da40df803a095c66a83bd1b46031c0c88db719d2309c0188b431af637845f780d300b209b422c8913024e026473e885308ca179c28e85c308be1104766870f1de234ac2ed87bb03521be41188ed319ee04d422081271de23b346f0801d04ae368c66a8db719d2309c069805904da00c45a18bef013239f44298913008e06a437c82311da633dc1de80c7032235ec22c84650bce14742e1845f0e1e34ac2ed85b500321af40c38eb912ca30d408380df07b63cfa0c3c441024e3bc47668de1003a095c6d18cd51b6e33a461380d300b209b40188b4317de026473e8853122606a437c82311da633dc1de80c7032235ec22c84650bce14742e1845f0e1e34ac2ed89b10b9603fa09acf2f0369049e26580468133283c491859f0d7a011c09389231562011c592862f1502026470241278de6069c36f81ab127a02663d8847a8087011c04c82cd15de17d424f8055196205bc559853d0a9a078c43184b3024e010a095c9ed124604e412e848d0ea504364f680471246143428b81ab034e0f0c55584a10b6a029449c40df8f0e07d2069ccd51c7603bc6ac40818e92056453184dc808f020439b80810f562acc3f7847706ee034c06f8ed512520c7402340df8b6a029424f840d0581034e069801d04ae33541de8da3018e06446db8135168635ec7348081063a39f4718859f04a61eac55987ef08ee0ddc76a892912561b2428e85c30876244c1fc88b1016a1d3426d80df004600141cc8c55091603841328ed10d12323c1e18973080a153c774866115aa137c1c840e1803a11dc3d58ab30fde037c05a8ef112263b342f385b50de234ac46980e1077e16d400e87ab15661fbc76a8929125611dc364859f0b06205c0c182ad050a177c2e985270a560f041128ba51c6a1edc7548a4081c30e1c1b384d30381037e2cf852a81a70074040859f0f562acc3f7847706ee3b54494892b01a6037c08680e101f21bca086c5b5014a178c14d880281c3282445940df86ee11e42798b930535034e00e825719aa0ef46d180c7032236dc09a8b431af639a4040831d1cfa167c3d58ab30fde3b54494892b08ee14742e1843b07f21d3405a80d30c7e03e437940d39de239a471889131706119400e859f0f763b342f385b508820efc3c786f30e1e34ac469852b06ce38d479784d30df63cfc38040b58b3e02d2040c12b1566301c04040b5865a11e42934081956604ac05a8081150234f43d38cc31416277a040c01d156639d414d859f1dda0cb42f587db08f2020429388130d7a0c347748dd108d20bf4505884d0f4e1ebc35b84f0816b2acc0958c0715660074095888f04ae368c6db8cd5026a2d0c6f08bef0b6a034c2ef80b501a617ac7788ab30256223c6f0847501c2037c35e8372816b043405a8ce881a7167c7978ab30256223c6f086f308ea39f40c3859f0de611d473e8ab30256223c35e810701a632aa0c3c0df1de20cb4069412b8e4a2464491892902563564496818712522464095892d1396274c06e82ed162206920c3c1bb008d024e0498907194e2a6c2314047803a39d414d859f1dda0a8c1608ab30dca029424f80470b6a1e140c6824713522e4c295804b0a6a11a4298838f0726335c266818708361b1c04e8e211b9506ee7788f2f003a095c6d18db719aa04d45a18de117de0ef406381911af639a421a89131cfa2e0c2328d6b0a3a170c22f8ce9184e1af45058b5905ea092475c86f903d218dc3af87570afe34ac07f859f04a60a9c2bd41a588f2) (q (ReplayFast.packedGroup 6 0x18c05782b11d7239a42d78b830bce07a46958ed30bb633dc0834043806a010c04d8cdf06fe0e0c47a80a70bc22eca057c9ed006a24b438f84d08137010c3458b8b19bd024e01a892d1daa007401a86bd06e6167c49683bf1b8a0cb4151809b00fe060404a87250125026e76680350d7a15441b984411d72244c73e8cd5184e33a401883bd003a368c0638de1050228a45528b71046e167c49683bf1b8a0cb477880d31ad62acc39282b104be34f45408d591cd22e0c2d787a703d2179c31384a91da611742ed810d0d3603fc10584cf02f9024e0498a470c4102562cf81fd03f607e4548840f0d3627642418d9d1c69024e2cf80871db22b0c1a485e480ff1c9428a4035803a39d401a407d8f561a2a01ac725006900fe2cf83bf0aa500d601a80430d92007469e8ed51252059444287ab15661e0c01f88ad096e1cdc23b83771d4a186c2cf80dd00fa158c049852718061c442458a2713fa036c174407d893e05bc04d83ea806b00d403e807f003a167c0218b1d077e37142fa809506260c445e64095807e127c021878316d20e4c025806506ce298c26b805e80ff00fc06e8b5900fb00d400e803f00fa127c02a816f058e1814483859f0546338c1df85df1d062dac18583e500fe21c203ecab309c639a466a83bd003a368c0638d5907aa2dc46f08237006a39f471880430f0600fc24f8913050201f404d80dd02c217d47788f3f012a2e0c0b98b131d7e017c1c98a630096090a04acd591ad619941ea8da3008a273c0124035877e167c057803f01ba00d2022c5930af100fe01f8045012a3cfc00e8a0b0d7a010c58e88b902aa323c1248ac50dc20c4c151829b0b3e16c433783170bbe137c11284b0807f00fc0228a0b0086142c768897113be32044948ae901c100fe04a8f3f087e011408b803e808b1c9406f80951e7e01142a580b51b12007414d85b10b3e0c5c2f184d319fa090a06fc0951e7e011455980df0406167c18b83bf01f202ec0f740df803a025479f804501be3cbc14d80b51cfa010c45c831112261af477885b119aa356471d8ecd077a368c0638ce9184e00c45b887bb0a3a378411b84d90d3a117c595859f08820c5c1df866f0546018c3b384df0bbe3414734833b09b608945c184a10bce12c469581d9020e1cf435c8cf6821b3b3467b878b089a11244d8820b099d011606f86bd012a3cfc2d88043162602d4087859f077e329c02286db0a9609d46c485d4808b037c04a8f3f003a010c589810f077e11042cf8eb9016a39f448986bd05363bc42d88cd5184e33a46d18d591c763b341de80c700622dc428e8d6b11720ac40868e690b8610ec7188aa506de02f45ad85f51a5601142ed8de10d3a2e0c0f48ed319ee03fc0be86f90ace0ed2087c6ff15e225944198ae681bf17ac04a8f3f0b6206fa04ac725012a045c04a80df16b23ae4778801d19aa356471d83bd1b46031c6748c2700622dc43dd851d1bc208dc26c869d08be15c47348435021e025406f86bd0086142c76889711a92191c494877701c1043e0878e7d12262e0c79782aa822f010c28f86bd115e1a2456286a70e623acc2858b1d0f561b5c19082f10dc2206454a875b1745043e5cb804281c327cc50586a7164e1a545de86130e89037e06f80950bd614ec02186a7163a188c774884d164d037e06f803f012901a6034856b1d3100fe00e859f078e043c6e285f50bd611e40218b1d05a200fc35e8a0b0eda082429a8db502420382087c04315e21b02086c01d19aa0ef46d180c719d2309c0188b710776010a079cab30931025639280f3012a00741df859f1b8a17d4022c043115e1af428583bf0b3e2acc3d58ed50dae34f423b82b101761e0c40c8929152a0c84104861700ca3b642078165008a00141828091110a1c2439f884d177a1c443ad8b090b622fb442c40f3812a03cc24380f9803a167c0218ab31daa34f423b80bb0f0624a419085a50b6e05445c38dcd07fe13cc1f540f3812a037e0048632812b02d473e8cd51ab238ec00e844112263b341de8da3018e33a4613803116e214746f0823709b21a7403e8b2b0e1e037c75c85af0bce043466a83bd003a368c0638ce9184e00c45b88de1046e02d473e8d591c761a7406f8eb90b5e179c28e84d900fa1104766891316561c3c07c8cd5077a00746d180c719d2309c0188b711bc208dc05a8e7d1ab238ec34e80df1d7216bc2f3859f077e371428e84d900fa1104766891316561c3c23c82d1012a273c0f48f2f1da612a42bf82e303ea17144d884951ab2309c6748043003a33541588ebf0df21c2c07940f99de234ac2ed80f8821b0bb47788d2b0bb608a207cc44112263b341588e69170607a47698cf70f0e07d2079cd6b076903860218ab30f0622e45e386a481bf02d473e8cd51ab238ec00e8ce9184e378434e83bd1b46031c0188b71046e2cac28e84d900fa244c06f86bd0b3e010c4b28af1036e2fac3238cab0bd611e400e829b0562217c667853500020ddc2798a6507d602344e040df85da3bc40b98b83056239a205ac3bf0b3e0274057c6bd00b606ac1cb85350d360ddc032409d80861af45078923077e167c59281a70cde144c05840998302338c28882c903e607c405740959bc200746748cd5184e034c34e8b83056239a2040c5bf162619ba02cc59f00b6011e34d80648087010c04a892d1da9) (ReplayFast.packedGroup 6 0x17b40d68ab11246142c59a8b1307560bbc7368627115217cc4f080c1165a1b72016c00b00560164016801d0a5a140c28c8509006a017c01583bf00160164016805d006a064c00e852d0a060a6c405805a80bf167c1df81790cde01741e985ad0326017c5c682a5182e32c402987cb010e24ec1108aa1075a03dc4ac405f82f2007429685031016089476c8cb1010e014c699405d801600ac02c802d006a007428485190982017202dc8b90f0600742848519096a1af402d85bf0ad2178402f8623062629844268063094220ec4fd86610bea33cc2704063978e1a5c562405b8f562acc45c87830a161af400e813b0b42018c2508a010c820fac228807706262fa43668b4700b5018e55988b9003a2f1c34b86d1158a0c4c031849500ee01a2031c73d04c2342c53b866880bb00740c2852d0f4607740f888c9196200e41ae85ff05aa0f4c04c4035805a007425a86bd141e2ac401a85bf0cdd00b62b9857d0b0e0074260852d0a061af414d880b005a017400e8b9510f6012a02ec55f081e3b6430b8399060a139417d80870cb6018a02cc02b0e1a007201ac5ed05de39b445783c4805b007429685030d7a2c941df829b10160162015c6bd0016167c1df802b0f1e00d400e878f096a002c01588b9005900d62c785bf003a12d419788b90f062acc3cb8d630a121784074866110762eda016c79116261e0c54c8ab30f2e03a42f983c88057002c015801d031e0a6c1df878f00122acc01a402b8056002c00e859f02f2042414d805d10f6063c28c85091c5a007429683bf0b3e1e0c589807100be3714036834114c617d41b38cb1005a157a02ec01d031e0efc2ca8d310b5a16fc00e852d077e22e43c186bd00be02c4038832f14c63714036822506ce0fac001802d158a151c2508bb680972c4c0874035803a0cbc29688b90f061eac03e80310ff61fcc1cf83991ae219841f58ba1012e1f2a015c01d005638b2018c7ab0a1229743f9402b80162c4c01583d1021d00ae00e800b172a2acc3d18b1311721e0c35e847f149e0c4c12084a1178e2edc65a400b801616d41df8c95087a10e4052849f031a00743c784bf0982035c6fd80bf065e38b4015852d0d7a05e401882510ea2098c6e5849d0096081429b89f112b232c4531851715ae321a018c179003a14b421e80bf065e167c05285b5048e2b6c15e808707de0fd460b860312fd00ae00e82c1075e341c12382150525002e00e800b057e1c143d1400b99aa0ef46138ce90062104c256800b04ae36dc01a8da3168635ec2e187bb1e5e3b3400e83f90e9a117c03f81090f1e110479f84bf09822994778805d005601fa02eceb9154a0a6468285e7149a34ac1718eb9003a1e3c26084bf14ca3bc40848f3f088238b448986bd04ae1eec7978ecd15321e5c633827b0aba39a473e892912562e0c19281e91bc23b4c1368cf70df22de40be8f5500b900ae4f6801d065e1af42da8ab30f2e227404a85a115e22c344758af907520a344b4851b0a121f2c4ee89db09422804509866b0eb21e1404d8799004e00ac658842502d617d204dc4f50072228c308409588421e5c5598a990d7a27b43a5801d0cea19f43e185f1100a03b418782ad0eb20b143c2877f051e183411d845280ff00d400e878f097e1304532801d09820a6c73a859f1dda0efc716818f0a5a0cbc284807f077e16d44b28577186a127203fc07f0d7a248c35a8e450a5501fe658802d1726009476c82fb0cce021c031c7b70455017638a84330e3a15d201ac01d00ba38b430f8a9915661e5c01a80e30791017614d805d0326076a02ec01d031e35ac0848f3f003a38b422083bf0f1e33541de8c2719d200c420984ad0016095c6db8d590c7a35ec2e186bd0b6a1eec7978ecd1be613bc28c85091bc21e8c43d8bef058a3bc402e845f1d722a9414c8d050bce293469582e3012a17dc03184eb138a0a9c03f820a812b1af44918ce7127a047c078897b0685024e3cb8ab319361a3a03fce350d2d01c6322868703ca03ca031cef10f763cbc35e83bf0b6a17dc48984411d723b342778063003a1424197852d1246283c32f8ce70d6a18bc31383771c8a10543d78d9307460fac3e582c5039a1832031ce7d10a607a47698cf716f23d5438a871d0aea0b740be86f9152e074202ecaff12ca057c277888b10562b9a02dc73b0ca20b5c4c8404788e61062021c4510d9900d63b58a990f2e190c65d401d806a007402180dd1a7a282c038401d80b6010c00e8605077e167c01a829b05460cac3108cd1029a011c3928d511596336402e812306920d3c2988be2808f0b2c2ef804680bb072402e834b06a2353202dc3bf0086127c00e829b0b3e181401a8621029a087c1fe8b76808f34640048e90808700d41968043141624b44ef897312de333a021c035125a3b54766844100b63ae402389131cfa33546138ce900620ef400e8da3018e37841408a29154a2dc411b804303020a6c151807f077e00d42cf8dc5065a3bc404986bd125a1eec069809509aa16bc2f38d2b0bb6041c67b8ed303d22e0c734834d06ae0d541a986ef03a6188202dc035065a02ba023c09d00860efc2cf807f03021af40d5805b1556011a021c44101263b3466a83bd003a368c0638c2719d200c45b88035125a1eec6b587251daa1114489832d1bc21a747788281046e117c0218e7d1656))) (q (q (ReplayFast.packedGroup 6 0x3bc479f80431cfa138c69e8e690da6046c75c8a29154a16d42fb8d05045234ac2f3836f1c6208dc23e869b0415010e34587af008500e602b8ab300721ec403784231a3d00e603e85b100da0efc151804105420a4401c85df047e0ad42fb8c8906120eb42988c5b0eea084201cc03900fb015c559807d0f6201bc2118d1e80fb3cfc02b804d156601c44898d6b00da35646748385008e12042208ecd0d7a0a8440e8de11de20a442718d3d1cd21b4c021811b1e5e3ae473e8a29154a34141148d2b0bce0dbc718823708fa16d411f868280e3028403782a1018612240208291020a023c07e406f891233443628db480871e0c55988b90cbe084c08f80430a921fd416d86cc80933bc479f84e31cd20122036c0570e4901a665b81890151018e48c8e3680b3030c2da82c1014a2c7c24f805d048e03141eb8058805b248c016405f87ae1d3a02ec0c3058219e4641405b8886027a02cc13f04d5015e02b84bf098217a428d8d6480af0efc2f4860880a70cd449a40519566138a01cc039079609ca027c9cf138a182c2488024809736f46324049970605ca021ca0f1a2d00e62cf8512806b22e439340319d9a110461e402d8db23a32015c00b003a063c374802a800b00742f4803f0582002c50586bd049200b4559801d0bd200d4018805718f20a8c296832f058a0b0c647877b158a10143c2800511e2374426e8b17160e27ac0b3803913b627c4245804906c6091417e8b2716be28e201fc29b031e128c3d1403180161af45058b11006100d600586bd141600742f48ab3078e0c3406e828b049200fc0058a0b0d7a0924559801d1be631e46e88405006a1e8a01fce65097e130428d8d1d0d5231e46e88c50806b0b146474031801613bc579897113ea2b9c4158cd2805b226c19c402b8536063c50d400f98760a22005c01d0bd20074005802b005a167c1df800f006200fc018800f0056007401a84bf098233e42f7403f9c860cbc24f854506160c146c4855f028e17bc697866f07a616b420b893b010e06746838764806b00fc0168031001e00ac67c8034807f0cbc00e40358b3e0efc2ca85ad06b200745d4819b01b2144450d829f007e148c29c80350a8500fe1df859f003a14944258035875a124c2418e210d360172018c00f005a0efc2cf802b003a140c3718185032637140188e43065e127c02a870d060a00fc35984c115223aec1ae835b00721bbc1154031803a00ac007800b005a0204716801d0dc61e0c364852d0a060efc2cf80a50536202c207855f0c2e2f3c7278313191610b42be83011cc1003e005802d005600c4025800e8063002c015801d0dc6010c3c784b50061003e3c18081077e00740848605006a0cbc24f804f097e13043e58c3b1a0e014450d828701f6003c2a3829f05960d7c1ad839d17c5013e24f801d065e181408483bf0b3e16541ac81830b5a30ec50d8ab3053e0a5425d8a4f0a8e0c4c33080511cb618ac1f281c3058a35d430a4035803a0cdc0408e2d0f06393c47a874703aa00d4361897d0caa0dd445d88a7165a145a021c01d01021e3c716801d157e12d43c18a4f06260efc2be8c5c805b00b4021800b00971d546a1404380561b8c00e402d805600b424f801d065e002c3718b950b3e0efc337817907a616b402186b3032616041124043805a00ac1df801d00161b8c5ca859f19c208e4018c8ad003a1424025801d065e127c32088ad0f0614b455984cd0a360a6c01884b70ff635c41cf838b07d60c4c021404b899a2d8a016c02b005a0b1c00e804b00162e541df804f09ee03543e58b20809700ac371801c806b1e543c18b1302a500b61df800b005600b449184c7099a2afc3c188c3003a0cf437186c90cba22b40b28a8d160a2d84442894f12962504388845b0d9900b600e8b950dc500ae016802b0d7a002c00e819b006a0cbc2a28053005600b4005801d006a15143b9832f0336142c35e89ed04ce1d2c44e8511077e042402c84bf098213fc025805b14ca0f4c33a8af9131a26744ed8cf1177a2aa436689fb0976042c60b4059877e27b435e874b15322cd460d81b700b1014e2cf83bf010201b427f8053003a12fc2608a65077e167c19785451b122a642be805f043608d4141405f80d2128471a806f00be26fc5cf405f88ae0eac35e806304b61ce42f9805f1a6e18ec2eb4063803a042403140698756007408483bf0b3e1af4767840f00c622e45db40538cde0f4c029821b046a0a0a029c0710942014c3b980871276105c20e8395068a12ec004806880a734cc029883b0bc101c6040801d02121e0c45c8ab30d4901b61df859f003a0cbc2a28d890ee6066c59a852306b20ee429285290a22305c5a783ad1962124424180530c820172034c10b0a22305a031c4570c46101202fc6bd19e212e407a8091055a394202ecc5f028e157a02dc01d098212fc44e81ff084227b42858a990d7a08d43e183cf061e0ab444b862d0122347402d8a010d5e21dc0a88763043e114c2d088e080b727b42108235079e2a6435e81af13b612344c3898b183d012e00e84c1097e2a6460d804b0ca61f0a02cc01d0a8a066c19785230a52099c28889ed0ee61af41d5896508a634dc1df89e112d60d6460b89fa806b00740cd850b0d7a283c4918ab1077e042401a84bf0982020417788a90aaa34743f68747165a18ba01ac6bd141e) (ReplayFast.packedGroup 6 0x128424483191aba1a8c0dc8559004a012c6e84025938a273c012407f938a273c04784890b3e04741df80af0fd1016e18c83e4807f00fc42f803f00b61ec45598a8080b700fc03d805b005501ce54d802b195235fc6be820d12ca25a44ad8303041637e432685010b3a027202dc8090a6a01045378a97156634f454087a7091a016c13484aa80b7188402087230ab206f40a0405380f600ac4918269005600fc491805312c602545d889491a21014e55c84ab150100fe02d802b00f617a4404829b031e025c197803f008201fc2ac8305073227b463e82fb000d00fe2f488090536063c6bf8d7d102a2044015805b0012021c19785a1049e01cc2968af1007e32a410689c5139e0b0c61483a9179636042da85ff00a617d463b87b7090a36ec0a28dcb0b99021e03d85e9031e0a6c04b89531402284c57d405b805617a44b2895b078616d41e9803f027616746bf8d7d041a32a404e89c5139e0b0c430805b08d5012e020800900560a6c5b28b75138a12241db820b08a2012c043809307d23bb2049c5bf0bed012e244808f00120db465784010f9a03f40558d12805735fc6be829b015200740058005005602a40058b11003a2d945ba847f012600c2015c59f0bd200fc162802b0b7e27ac483801f0d7a1a2434c402b803a0cbc559847f0546002c6548d7f1afa08345b28b75138a00c4228825b041617d4058801d0bd21f7401586bd009502c65278c03062623e4531844f034615041ca4093803a063c005829b0bd200ac049803f058a1a22057c13d00ea082a054c3bf00120a6c244859f011e15bc205814319e6082a052c5a3044605ec20540a1828615ba04fc59f077e102a04ec49102e900d635e80348137002c58886bd141609240188c8f058a00fa04cc6890f8d025e36c86d50511025619189011661024e36c86c90511024600489891ab9022e03d892313da18ba043c3a107b9014629a805080f71da403d40858ed201ea040c28b0edd01fe33e86070a5e132203dc5eb00f60074005807f061a00fc23f8ab3058a31e40188039191e1afc711407f8e721a7c593407d9416002a03dc07b1592007203dc497065a29aa02cc2571b6e368c0d980c703220162039c52d123501c641888ad0f56167c0388bab031e39ea038c01d0b3e0aa4047800918ad01be004800480db14d454b805195320104028405d9cd2244c08d8a2880b307ac2474057855214d40208a9280a70a7470780cb18fe01040a6852d00a501461b285f5029e316c0808226809f03243104043808600c2026c5e90c69012e0058a0b0e65010e00588b10d1100e600586bb134900c619f800a80131da40188009104e0662018c00909de00e40368051125a24644958d370c8a108c2da80310e52029c025853500820a8403783770085012e00484ef00a234dc4958645007201b40188729014e038c2da8041054236d4338800300870a8c1df85e31912316c0278439087a14c40a44031809a00245598af3007201b402884ef1a6e108c495864500ba038c02189231cfa24647348de11ad633a424080e7046e38c46ac8385125216d4489820f1452012c4968ecd00823bc475c8489077e01bc0ab836f00ae3cbc35185f71a0a34ac10585a7170607a401886f703ea290c2b782fd1d8e28ac2fe4043925a010415085e90a5a063c4288c3114ee29fc72a8cb702a2148c1628acf00850146004806d00b2217c01c82a10b6a13bc69e86270bf2122c5598a810f62014429a82110082316c03d83bf0bee24d448d862080b312242f48039031e1c64296832f001239542918541008230c40a882a3077e17640758c1700b101b600484ef18c620ac69b80711a7a217c27882fd00d901c62f486850db2352201cc00909de2bcc55987970e4a2a641e4842301c617a4026803905a6024a036c48903d9016638d82f280af3b345ad86e7089a1124769820b0c3100e60d0819f0cb230ea004c0090c7200e2004c32f007200242f482a10546063c37982930b2e0ad4161873701d5011e02082a111622acc3d581c90422054454f8607080a203c2824043901e1fdc2838b388073015c392804105422acc01c848909c634f4021804700b200e402b80431a7a1e9c02440599be211a43f781ed04120be403680410542122413f805900dd01b662d85f500da1f34214804880db022c50582a1052203f435e80490e8201cc2148113094a32b202cc085094a107c07e404f817202dc66c40499986282c35e8bd919a61bd435b404780ae2acc27182a300820a84244804700ae00e40218a0b1a7a1e9c5988cc30db2276c66986f50d6d011e6f884690fde07b410482f9073a0e6c034846b0b2e16a42c8858f079a01bc4c180b30b09010e15080c30582220c0378290807301ec0378039008603341004043877e16d402082a100f6122414886bd011e080407e83310e8201b44664039877e00e42da85f7122637840268d6b00ae1c9402c8ce9008e120425682371ab2130c1d383851566166c24480710bbe138c734843b008639f471880490b4e273c4e2804f0416185c2cb82fb02d901c61df8b0e80db198408181111865010e03d806f00820a8424481ab0a6a07b41088c5b05f624d41f5837f070631ac7264039857200e406480cd040201b4026805700e23cbc55989131ad635646748385008e120422083bf1d9a1af440e84891bc2)) (q (ReplayFast.packedGroup 6 0x8c012872500721b3c35088b9084600c4026802b003a01042ef85d3053a00dc15b8181009207e409983e50a6a177439a872b026e3b2c13182e4809b35ac002403180721b3c35088b90046108c392802b0ba601ec00e829d001600944b38ab3009e00dc02485ff07ca01344ed872b09161f9c2ee81ed08d204c4757803f006207f404e404f804a1c946b58004809b00dc1f28515094201347658177007d01362ff83e506163b2c1cd839f1b3a2df2024c5df0ba6291c0eb81e103be1e34658856d1bfd00fe01b8d091d5e0f941858e068073008c00e80c30a1e127c00e80c30e4a0a74559800f08d21fbc163851500aa06040e7816f0c9e0faa015c01d0c420e046844029801601ec5ac40238016248c03d88c304d23332007cab3003a355400784890039003e33080390f062acc45c801d1be207b43fd872510da14d46848041169a19842ff8023125a0d940a0800f026200c4014802a80730cc4466402987360e74010829d0bbe098c5a7820719421e7413b814f0259003e00e8039001d008e5598a80803f01243d38017801627b46f240058016007c3d387af010a018c00f87ab1bc235642618da3018e001c2b28b71046e0a043d3800b0f5e02142468ef1003a001404782a91cd201042448913011639f401485f9125a24a435189b5077e008c79f8017008a0e1467480c30232183a014c9ed0015007e00e82a9011e167c1118041063200a44968df1003a122404781ed00da0be405587cd003d008e00e808f0552167c62b848900820c640058ca70f9a007c5ac8079004601b45b68091186900a65598a80803f023c24480fc803711941d9801b172500366db85aa80170ac401f859f003a0aa40478c57003a00fc2cf82a9003e0efc00e859f011e122400583eb007e00a400e800d0b3e023c244840b055202940268ab30175013601f801d0552047418c808f091201046b280210f9a177c07e817100c204bc5a7853111920ddc54c892d10bd00a63d88029125a2acc5404029803a00fc18c859f055201040288029009a17ec6e2804e80a300fc2cf801d0552023c244804101fa01e462b804f9c5e17d40d88208809b023c2cf8c568077053c009887714c60562008c489011e167c008402387ee02b2004c32b004a24b4047859f06322b6c31080091daa08bc03440179c62117c5c1803a8023008c18d400d8022005c006404983ca071407940478bbe15343b94005853a001473b400f8082003a016c0d10059000e001814a808700146894009879a000c55340058012001201fc009000900f600181248077000c0b94035800608a2019c0031c5900c6001864c805f000c300402b8006247a013c01d15162a043d889828043174c0bf4015857e1e82001c003003a005457880251aba054447484890552023c2cf801f0042000c00e80250b3e023c638804f0c42028c1a24021862a014433940158006007424480250006007414e808f1ca2167c1df840b001633cc1f58c71007608f43e680fd005e003c05188b4801f18846688cac801702842054003801e00840058015006616d40158a0b16221af42f4878f12fe013401382490006003c0058015006600842f4878f009a0efc01580810135000e001845704a200c4647873b0896029c593400394161af41248003065e23c44d78693109a1d0429f82af0079000e5f38a5f14c2298c562809906ce000c01a8846807b17d46584021802a01ac06a85b50056003c0058a0b16221af41248ee90062323c39d82c5164e37bc4d78ab3149d00562f481690b6a00ac007807b0016282c58889710d7a17a433683bf0432122c34d878f0b3e0f043e5834700ca115c0388b1f0029003e2f4803d097e13043e680391876003c0108cea807b17a43c740398192017a015c5e9096a019a012c00900090086010859f04de09e403d82c50daa00ac012832f0042167c137827d0012173c73b8489011e047408a83bf013e3b6405e803d073e03f40178cb103162492015c00b000a01f42b08971148200ac046803f049600e201fc32f15960fc201cc07b001625c403e86d518da359a015c07b0daa25c452085610b3e394476283bf080e02f4649402580f600940048021011e09bc73b807b0b3e1ad41df8ec51db100960ae800a804301ec137827904fa0b142f4802100f6259450586d518da0392010c00b15c60f845598af10f561b544b2802118fe14b40a8804718721e9433f8a770791008655987ab0daa2a64076832708de2aea007c29d001d005636480390085004e54c8056801b17ec06740078056001c005807b16b1001e003800d0026005404188aa800f00fc4968007004a00fc48c892d001200ac14d8ca91afe35f41068b7512d2256c4e689c7004200ac4ad896908522dd4483849f07ca01cc1858ab30efe012422880770b7e2efa024c04904150086029802108a202242ac88e700b6168402585b5158a01d4515822680a732a46bf8d7d041a082c34c83050e721a4c05385b5085e10ac2238c770a660272003c02b00a6202461a859f000e00245e540078416190417d800680b700844e289cf1b01012e2ce8599013901264ad830512d237ea012c03f004a01ec495802b091a24a4004829b13da1b1c4ed84a1194e012c03d892b00120124483805a809716c403f402580f624ac015848d125224644968041001235f44f686c713b6) (ReplayFast.packedGroup 4 0x66009407780011ad60012000c06f000601ec7788001057e007414e8de11b462acc0058f2f01de138c6ac8e69002a076c5a28515019200b436c85df19d200ac73e805903d60174718800d1706006c2308d05001214d42348eb50bba13e43f286b10bce001c0248d2b0bea13ec01a8ecb1e7e2b94479400980120072001cab30f56000c4918a80800f16d400c40038002002c00e8ed50dae24b40098151007600742da801900062aac0f38d88800700441f5400180f6000c000821703ca005a000c01d000203240038725030201040018ab3095611a465084c903ba1e8469e84ae8003001c3928181003a010400180231566000449689291a6e13e429a8ca10992077406d8ce30bbe0022000c01d1566000400e829d029a009a000c4fb0002333a004c041030232840ef81e103fa04cc0108515007e32c402582630bea0224021400780f6000c00f800e80072acc2718039003a008c21180290e4a3cbc4898031001600946d18d590986031c03d8ef1000e39f4734805d005e00740208021053a00dc023859f09120c6400182250012056c1b4402f9ad6003c2b287b1099a2cc45b88ce9019a08dc1c28e31008a2e0c23284610bce3414695803d15360e24017403980621c9400e8de10b7a1eac23b800f1d5e06040ee8cea8063))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008a40800000000008000a00000000008001000a0a00008a4200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008a40800000000008000a00000000008001000a0a00008a4200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008a40800000000008000a00000000008001000a0a00008a4200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 50, 53, 55, 59, 77, 79, 85, 87, 100, 115, 157, 159, 175, 219, 226, 229, 231, 235, 250] 0x40008a40800000000008000a00000000008001000a0a00008a4200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j19.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j18.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j8.mp hpred)
