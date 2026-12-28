import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xe615429813) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1f23646a899)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1aa334628c3)) (.fork (leaf 0xe61ac33863) (leaf 0x129822))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023e47b8e9)) (.fork (leaf 0x11018f) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1b21642b819) (leaf 0x122814))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1da394668ad)) (.fork (leaf 0xfa1ec3985b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d21a432829) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1422741081d)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1762dc59833)) (.fork (leaf 0x1ae1642b847) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1ea1d432855) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1da374688cd)) (.fork (leaf 0x390360680ca18822024) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x2402803004003004)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xba1542681d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e638c69873)) (.fork (leaf 0x15224444809) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1ea3746a855)) (.fork (leaf 0x1da1b43284d) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x20238440861)) (.fork (leaf 0x16e2bc53827) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1622b454831)) (.fork (leaf 0x1aa1d42c855) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023846f8d9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1b234464889)) (.fork (leaf 0xda1a432825) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023e460881)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1722d44c839)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x124818))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x2023c4778e9)) (.fork (leaf 0x1021fc3785f) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e234466851)) (.fork (leaf 0x1d61ac3182b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x20230440841)) (.fork (leaf 0x1422744c821) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xfe1dc33837) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1de3446788f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xd613425843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1762744d88b) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1be17c2b81f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x19a2744888d) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee35c69857)) (.fork (leaf 0xfe1bc3382f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe214426849) (leaf 0x17a2ec4e89b)) (leaf 0x1da2b45282d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1822c4578a9)) (.fork (leaf 0xe616c29813) (leaf 0x11a804))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1e61ec39853) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ae33c648c7)) (.fork (leaf 0xda19431845) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023f46e8bd)) (.fork (leaf 0x16228448889) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1822e45b839)) (.fork (leaf 0xf617c2d84b) (leaf 0x123816))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1fe3bc758af)) (.fork (leaf 0x10817b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e234467851)) (.fork (leaf 0x1d61bc35863) (leaf 0x107607262))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xee19c1b827)) (.fork (leaf 0x1be27c4d81f) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17a2e45a835)) (.fork (leaf 0x1ae1dc2f857) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1de3b4758e3)) (.fork (leaf 0xfe1dc39867) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xd219c23827) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xb214424809) (leaf 0x12222408809)) (.fork (leaf 0x1722644a889) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xbe16c2b84f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x13623c45883) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1bc35867) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d22c454889) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1762d4598a3)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1e6394718c3)) (.fork (leaf 0xea1cc32855) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d63346584b)) (.fork (leaf 0x1ca1b432845) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xce12423843) (leaf 0x5d03a)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xfa1742d855) (leaf 0x12589a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x20220430841) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e635c698c3)) (.fork (leaf 0xda1ac3284d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1b21642b855) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1021e43b839) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe21a433849) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xbe15c0f817)) (.fork (leaf 0x13a26c4681d) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x2023045e8b1)) (.fork (leaf 0xe619c32863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15e27c4788b) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021c43786d) (leaf 0x11762744c))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1ea3946a8c5)) (leaf 0x1de2fc5788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1822c4578ad)) (.fork (leaf 0x1a616c2b853) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e61dc39853) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ca354668c5)) (.fork (leaf 0xe619c31823) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1a224447889) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xf61742d853) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1e23bc758cf)) (.fork (leaf 0xf61cc3585b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1a233c64851)) (.fork (leaf 0x1d61b435863) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x15a29416825)) (.fork (leaf 0x17e2844f88f) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e62ec59893)) (.fork (leaf 0x1ae15c29847) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf21dc39837) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da3346288d)) (.fork (leaf 0xde1a433863) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x11620c05803)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xc217c2d857) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1922a444809) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21bc3584f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xee1cc33863)) (.fork (leaf 0x1622a453889) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x1aa1d42a815) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf21d439865) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x19e3346588b)) (.fork (leaf 0x1ca1a432845) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x7)) (.fork (leaf 0x1aa2744a893) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023c4748d1)) (.fork (leaf 0x2022043f841) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ae35469893)) (.fork (leaf 0xe21b435865) (leaf 0x133836))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xde19c27847)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ee2e45b897)) (.fork (leaf 0xc21642b855) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ee1dc33837) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x19e32c4784f)) (.fork (leaf 0xf21a433865) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xba1540e815)) (.fork (leaf 0x10f19b) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1021842c851) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x19e2444788b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1bc2782f) (leaf 0x13683c))) (.fork (.fork (leaf 0xe214426811) (leaf 0x17a2ec5a8b3)) (leaf 0x1de2fc578a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1822c457831)) (.fork (leaf 0x1aa1742c855) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1c237c6789f)) (.fork (leaf 0x1e61cc29833) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1151c7)) (.fork (leaf 0x1ca19431845) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1a625449883) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1722dc4c839)) (.fork (leaf 0xf616c2981b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1de33c5786f)) (.fork (leaf 0x1021f43a83d) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1a233464851)) (.fork (leaf 0x1d61bc3584b) (leaf 0x10960b264))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x720dc1a833)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0x1ae1dc2b817) (leaf 0xc658523e))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1de3ac6586b)) (.fork (leaf 0xee1cc33837) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12f82e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x13e2744d893) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1822fc5d8af)) (.fork (leaf 0xbe16c2781f) (leaf 0x12789e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15a2744688b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1b235c63857)) (.fork (leaf 0xfe1bc3584f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1de33c5788f)) (leaf 0x17a2c45682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 90 [94, 82, 122] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e62d459893)) (.fork (leaf 0xb215c29847) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e63ac71863)) (.fork (leaf 0xf21d432835) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a2334658c5)) (.fork (leaf 0x1ca19422825) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x6d05a)) (.fork (leaf 0x13e2644b893) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1ba1742d84d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ee3cc71873)) (.fork (leaf 0x14624c41803) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1aa34c62855)) (.fork (leaf 0xe21b43284d) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xba16c2a853)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xf21642b849) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1021e434859) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21a432829) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xba16c0e81b)) (.fork (leaf 0x17a2844e81d) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a632c61883)) (.fork (leaf 0xd619431843) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x19e2bc4780f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1c23646a899)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13783e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1de3ac678cb)) (leaf 0x3b85f0af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0xe616c2b853) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1b23544c859)) (.fork (leaf 0xf61dc39833) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1aa334648c5)) (.fork (leaf 0xd619c31823) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023e4748d9)) (.fork (leaf 0x14224447889) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xf617c2e85b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1a233c66851)) (.fork (leaf 0xde1b43584b) (leaf 0x1318b2))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x7a0d416825)) (.fork (leaf 0x14227c4d88f) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e62dc59893)) (.fork (leaf 0x1ae1642b817) (leaf 0x11e80c))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1da39462865)) (.fork (leaf 0xf21dc39867) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1da3446688d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ae27c4b893) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x17a2ec5689d)) (.fork (leaf 0xfa1742a81d) (leaf 0x12689c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1e634c59873)) (.fork (leaf 0x15226444809) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ea35462855)) (.fork (leaf 0x1da1b42682d) (leaf 0x110619268))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xea1cc32863)) (.fork (leaf 0x10d1a7) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3603c0600b11582a048030)) (.fork (leaf 0x1aa1742a815) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023846c8d1)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x19e334658c3)) (.fork (leaf 0x1ca1d434865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x5)) (.fork (leaf 0x1aa2644a893) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x17a2ec5989b)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023c4768d1)) (.fork (leaf 0x1021fc2f83f) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d61ac2582b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xea1942a845)) (.fork (leaf 0x1c62cc51883) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x120810))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xee19c2b837) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1de33c6588f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xde13c1780f)) (.fork (leaf 0x17627c4d88b) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1021842f851) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x19a2b44e88d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1de1bc3384f) (leaf 0x11562326a))) (.fork (.fork (leaf 0xc214426811) (leaf 0x17e2dc578a7)) (leaf 0x1da2f45682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1622bc54831)) (.fork (leaf 0x1aa1642a853) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1e61cc31853) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ae31c61847)) (.fork (leaf 0xea19431825) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x340580a012223846010) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1722dc54839)) (.fork (leaf 0xf616c2984b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1de3ac5786f)) (.fork (leaf 0x1021f43d86d) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c2344668c9)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1622b41882d)) (.fork (leaf 0x17e27c4b81f) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ea2e45a835)) (.fork (leaf 0xee15c23817) (leaf 0x11f80e))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1da3ac7186b)) (.fork (leaf 0xfe1dc39837) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xde19c31827) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x15222414809)) (.fork (leaf 0x1b22e44c889) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1141bd)) (.fork (leaf 0xbe16c2b81f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xde1ac3382f) (leaf 0x13583a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1da3345688d)) (leaf 0x17a2c45688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 42 [41, 44, 106] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(bitC h 29 1 3 (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1ea1d439865) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d633c6588b)) (.fork (leaf 0x1ca1d432845) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x6704e)) (.fork (leaf 0x1aa2744a815) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfa1742d84d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea3cc59873)) (.fork (leaf 0x14622c41803) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1b2354698c5)) (.fork (leaf 0xfa1b43584d) (leaf 0x10d613424))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ee2dc53837)) (.fork (leaf 0xc21642b819) (leaf 0x121892))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1021e43a859) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf21a433849) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xee15c1b817)) (.fork (leaf 0x1ba2744d81d) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1c631461883)) (.fork (leaf 0xce19431823) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021c437831) (leaf 0x11862926c))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1a233c668cb)) (leaf 0x1de2fc5782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e22c4578ad)) (.fork (leaf 0xe615c29813) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ba3546685d)) (.fork (leaf 0xf61cc31833) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xe61ac31843) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x110a1f)) (.fork (leaf 0x16224446889) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1822e45b8a9)) (.fork (leaf 0xba16c2581b) (leaf 0xd259d338))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1e23bc678af)) (.fork (leaf 0x10317b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1c234467851)) (.fork (leaf 0x1d61b43584b) (leaf 0x106605262))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7e0dc17827)) (.fork (leaf 0x13e26c4b81f) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17a2e45a895)) (.fork (leaf 0xbe15c23817) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239464869)) (.fork (leaf 0xf21dc33837) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1da3746684d)) (.fork (leaf 0xde1a433847) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xb212422809) (leaf 0x14620c11803)) (.fork (leaf 0x110197) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x17a2d45689d)) (.fork (leaf 0xc217c2d81f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13623445883) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe21bc3382f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023e440879)) (.fork (leaf 0x1622a452889) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 45 [46, 37, 13] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x16e2d459893)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1d6394718a3)) (.fork (leaf 0xfa1d439865) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d6334658c3)) (.fork (leaf 0x1ca1d436865) (leaf 0x12c828))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x5702e)) (.fork (leaf 0x16a2744c895) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xc21742d81d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x2022043c841) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e635469893)) (.fork (leaf 0xe21b43582d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xa213c2684b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xf21642b855) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1021e43b875) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1de33c4784f)) (.fork (leaf 0xd219c32829) (leaf 0x130830))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xea1541a815)) (.fork (leaf 0x1ba2744d895) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x2023045f8b9)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x128820))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x19e27c4888f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1f23646b8d5)) (.fork (leaf 0x10716f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ee3cc5b8b3)) (leaf 0x15e29c4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1622bc48831)) (.fork (leaf 0x1aa1642a845) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be35c6789f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1a232462889)) (.fork (leaf 0xea1b434865) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023fc60881)) (.fork (leaf 0x1a626c49883) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1822e45a899)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1101ef)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c234466851)) (.fork (leaf 0x1d61ec35863) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1722d41c835)) (.fork (leaf 0x14227c4e891) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x17a2d44a835)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc758723e))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xee1cc2b837) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1a233c6588f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x13a2340e80d)) (.fork (leaf 0x17627c4e89b) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1822fc5b8af)) (.fork (leaf 0xbe15c2781f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19a2b44688b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1b235c4b857)) (.fork (leaf 0xde1ac2782f) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ea3545a895)) (leaf 0x1da2f4568a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 90 [94, 74, 26] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1762dc59893)) (.fork (leaf 0x1ae1642b853) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1da39471865)) (.fork (leaf 0xfa1d432835) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ba3346584d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2102202402803004)) (.fork (leaf 0x16e27c4c897) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ba1742d81d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee3cc69873)) (.fork (leaf 0x18628c41803) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xfa1b43282d) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xf61cc2d853)) (.fork (leaf 0x16e2bc548a7) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xf21642b819) (leaf 0xced96242))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1021e42c839) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1a233c668c9)) (.fork (leaf 0xf21a432829) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17a2744a81d) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c634c61883)) (.fork (leaf 0xe619431843) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf61d439863) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ea3cc6a8d3)) (leaf 0x3b85f0b015e2a84702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 43 [44, 41, 107] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xb615c29843) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1f23646a859)) (.fork (leaf 0x1e61d439853) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ca354628c3)) (.fork (leaf 0xd619c31843) (leaf 0x1298a2))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023e47b8d9)) (.fork (leaf 0x12223c46889) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1b21642a849) (leaf 0x122894))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xfa1ec3585b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1a233c66891)) (.fork (leaf 0xf61bc3686b) (leaf 0x131832))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x14227c1081f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ea1d432835) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ba3446688d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x640a813024043084)) (.fork (leaf 0x16e27c4b893) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ba1742a84d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e638c59873)) (.fork (leaf 0x19224444809) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ba3544a855)) (.fork (leaf 0xfa1b42682d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xd219c32863)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1622b448831)) (.fork (leaf 0x1aa1642a815) (leaf 0xb8569236))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023846e8d1)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1d234464889)) (.fork (leaf 0xea1a432825) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x20238460881)) (.fork (leaf 0x13a2644a893) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x17e2f45d8b3)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x124898))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x2023c4778d1)) (.fork (leaf 0x1021fc3783f) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1a233448851)) (.fork (leaf 0x1d61ec3582b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xda19426845)) (.fork (leaf 0x1c629c51883) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17e2e45b8a7)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xc8589310))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1de3446784f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17627c4d893) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1021842f85d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x19a2b44888d) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ae34c4b857)) (.fork (leaf 0xde19c2782f) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x17e2ec4f89b)) (leaf 0x17a2b44682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 91 [92, 95, 83] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e22c4578a9)) (.fork (leaf 0x1a61cc2d853) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fa3746689d)) (.fork (leaf 0x1e61ec39833) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ae33c638c3)) (.fork (leaf 0xea19431845) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1a22c448889) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xf617c2d81b) (leaf 0x123896))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1de3ac678af)) (.fork (leaf 0x1021f43d875) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1a233c48851)) (.fork (leaf 0xf61bc3582b) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x620bc1682b)) (.fork (leaf 0x17e27c4b88f) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1722d44a835)) (.fork (leaf 0x1ae17c2b817) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x10b133) (leaf 0x1de3b47586b)) (.fork (leaf 0xfe1dc39857) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xee1bc33863) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1322240c809)) (.fork (leaf 0x1b22644a889) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0xfe17c2d857) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x19626c45883) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xde1ac3384f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ba3344e88d)) (leaf 0x1d22e454889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 41 [45, 57, 105] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 90 [92, 74, 26] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(bitC h 24 0 5 (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1762d459893)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1e6394718a3)) (.fork (leaf 0xea1cc32835) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d633c658c3)) (.fork (leaf 0xea19422825) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x6604c)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xba16c2a81d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3cc71873)) (.fork (leaf 0x12622c41803) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e635c69893)) (.fork (leaf 0xda1ac3282d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ee2dc53897)) (.fork (leaf 0xc21642b849) (leaf 0x121812))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1021e43a869) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe21a433829) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x13e25c0f817)) (.fork (leaf 0x17a2744d81d) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x19631461883)) (.fork (leaf 0xce19431843) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x19e27c4788b) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1b235c64859)) (.fork (leaf 0x1021c437869) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1be35c678c7)) (leaf 0x17e2bc4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1622bc56891)) (.fork (leaf 0xe615c29843) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ba3546689d)) (.fork (leaf 0x1e61dc39833) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1aa33462845)) (.fork (leaf 0x1c61cc33863) (leaf 0xeadce252))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x10ea1b)) (.fork (leaf 0x14224446889) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1722dc5a839)) (.fork (leaf 0xf61742d84b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1e23bc758af)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1c234467891)) (.fork (leaf 0x1d61ec3686b) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xea1941a825)) (.fork (leaf 0x17e2844f81f) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17a2e45a8a5)) (.fork (leaf 0xee15c29817) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1f23a4728a9)) (.fork (leaf 0xf21dc33857) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da3346284d)) (.fork (leaf 0xee1bc34867) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x12620c09803)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1822f45a8ad)) (.fork (leaf 0xc217c2d84f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x11e23445883) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21bc3384f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023c440871)) (.fork (leaf 0x1722a453889) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x16e2d4598a3)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1d6394718c3)) (.fork (leaf 0xf21d439835) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x19e3346584b)) (.fork (leaf 0x1ca1a432825) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x10c145) (leaf 0x87)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xc21742d84d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x2022043e841) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21b43584d) (leaf 0x1338b6))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xee19c2b847)) (.fork (leaf 0x16a2a4528a3) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17e2dc59837)) (.fork (leaf 0xb215c2a849) (leaf 0xca58d240))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de37c6788f)) (.fork (leaf 0xd219c32849) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x13a2540e815)) (.fork (leaf 0x1422744d88d) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1021842c821) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15e27c4888f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x17e2ec5b8b3)) (leaf 0x17e2bc5382f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 89 [90, 91, 81] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e22c457891)) (.fork (leaf 0xb215422815) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1a232463889)) (.fork (leaf 0x1ca19431825) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023fc7c881)) (.fork (leaf 0x13625c49883) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f22e45b839)) (.fork (leaf 0xf616c2581b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c234466891)) (.fork (leaf 0x1d61bc3582b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xea1cc1a833)) (.fork (leaf 0x14227c4e899) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17a2d452835)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ee1dc39867) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xba1340e80d)) (.fork (leaf 0x13e2744d88b) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1822fc5d89f)) (.fork (leaf 0xfe17c2d81f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x19a2744688b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ee3646b857)) (.fork (leaf 0xfe1bc3582f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1ba3544e895)) (leaf 0x17a2b45288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 90 [94, 82, 26] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1762dc598a3)) (.fork (leaf 0xb215c29817) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d239471865)) (.fork (leaf 0xfa1d432855) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x19a32c6288d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x79072)) (.fork (leaf 0x1ae2644b893) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1822f45d89d)) (.fork (leaf 0xfa1742d81d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x18624c41803) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1ea35469855)) (.fork (leaf 0xe21b43282d) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xbe16c2b853)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1b21642b849) (leaf 0xce595242))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1021e434839) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf21a432849) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x13a2544681d) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1c632c61883)) (.fork (leaf 0xd619431823) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1c23646a859)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1378be))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1b235c6a8d3)) (leaf 0x3b85f0b015e2984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1622bc568a9)) (.fork (leaf 0xb615c29813) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1e61ec3b873) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ca334648c5)) (.fork (leaf 0xe619c31843) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023e4748b9)) (.fork (leaf 0x16224447889) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1722dc5a899)) (.fork (leaf 0xba16c2984b) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1131ed)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c2344678c9)) (.fork (leaf 0x1d61bc3686b) (leaf 0x105603262))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xda19416825)) (.fork (leaf 0x14227c4d81f) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1e62ec598a3)) (.fork (leaf 0xae14c23817) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ea39462865)) (.fork (leaf 0xf21dc39857) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1da3446684d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb212423809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1ba1742a81d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19226444809) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xe21bc35867) (leaf 0x110619430))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xde1ac33863)) (.fork (leaf 0x1161a7) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x10e1b1)) (.fork (leaf 0x1aa15422815) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1d633c668cb)) (.fork (leaf 0xd219422825) (leaf 0xf15db256))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x85)) (.fork (leaf 0x16a2744a893) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17e2ec5989b)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023c4768b1)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xbe15c27847)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x120890))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ee1dc33857) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1de33c6584f)) (.fork (leaf 0xe21a433865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x7a0d40e815)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1021842e859) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x19a2744680d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee35c63857)) (.fork (leaf 0x1de1bc3382f) (leaf 0x115623444))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1722dc5a8b3)) (leaf 0x3b05e0b015a2a85208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(bitC h 23 1 0 (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1822c457891)) (.fork (leaf 0x1aa15429845) (leaf 0xb5563234))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1e61cc31833) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0x1ca1d432863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023fc7b8df)) (.fork (leaf 0x13625449883) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1f22e45b899)) (.fork (leaf 0xb614c2581b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1021f43d85d) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e2344668c9)) (.fork (leaf 0xde1ac2582b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1622bc1882f)) (.fork (leaf 0x17e27c4781f) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17a2d452895)) (.fork (leaf 0x1ae15c23817) (leaf 0x11f88e))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1de3ac7186b)) (.fork (leaf 0xee1cc33857) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xde19c23827) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x19222424809)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfe17c2d84f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19a2444688b) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1de1bc35867) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x17e2bc4f88f)) (leaf 0x1da2f4588ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x11d80a))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1e63ac718a3)) (.fork (leaf 0xea1cc2a835) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d633c6584b)) (.fork (leaf 0x1ca1d432825) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x6a054)) (.fork (leaf 0x1aa2d44a815) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1822f45d8b5)) (.fork (leaf 0xba16c2681d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x18622c41803) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ba35469855)) (.fork (leaf 0xda1ac2682d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb215c2a853)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1b21842c857) (leaf 0xcd593242))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1021e43a839) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf21a433829) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x4207c0e81b)) (.fork (leaf 0x1422744681d) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c631c61883)) (.fork (leaf 0xe61ac32863) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021c434851) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1da3ac668cb)) (leaf 0x1de2bc4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1622bc56831)) (.fork (leaf 0xe616c29843) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1e61ec39863) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x10e1c5)) (.fork (leaf 0xe61ac31823) (leaf 0x12a824))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023f4768bd)) (.fork (leaf 0x1a224446889) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1822e45b899)) (.fork (leaf 0xbe16c2984b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x104a07) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1e234467891)) (.fork (leaf 0x1d61b43582b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xde19c17827)) (.fork (leaf 0x13e26c4781f) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x1ae17c2b847) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239454869)) (.fork (leaf 0xf21dc2b837) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xde1a433827) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x18620c21803)) (.fork (leaf 0x1722644b889) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xc217c2b81f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19623445883) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21bc2782f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xc214427849) (leaf 0x2023f44087d)) (.fork (leaf 0x1722c454889) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d639471863)) (.fork (leaf 0xfa1d439835) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d63346588b)) (.fork (leaf 0xda19422825) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xae12423843) (leaf 0x5b036)) (.fork (leaf 0x1aa2744c895) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xba16c2a84d) (leaf 0x12581a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee3d479873)) (.fork (leaf 0x20220438841) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e635469853)) (.fork (leaf 0xfa1b435865) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xba16c2684b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17e2dc53837)) (.fork (leaf 0xb215c2a819) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1021e43b869) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d21a433865) (leaf 0x1308b0))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x13a26c4a81d) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x2023045e8b9)) (.fork (leaf 0xd619c32863) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1b235c6a899)) (.fork (leaf 0x108a0f) (leaf 0x11762726c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1ba354668c5)) (leaf 0x1de2bc5382f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e22c457831)) (.fork (leaf 0xea1642a815) (leaf 0x11b806))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x116a2b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b232462889)) (.fork (leaf 0xda1a432845) (leaf 0x12b826))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023e470881)) (.fork (leaf 0x1a62cc49883) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1722d454839)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x114a27)) (.fork (leaf 0x1021fc3d83f) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e234466891)) (.fork (leaf 0x1d61ac3184b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1722dc1c837)) (.fork (leaf 0x14227c4e821) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ea2f45a835)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc758730c))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xfe1dc33857) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1be3446784f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb613425843) (leaf 0xda1341680d)) (.fork (leaf 0x1762744d893) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xfe17c2b81f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x19a2344580d) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ae34c63857)) (.fork (leaf 0xfe1bc3384f) (leaf 0x114621440))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ee35c5b897)) (leaf 0x17a2b45282d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 90 [94, 122, 26] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1ae17c2c857) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ea39471865)) (.fork (leaf 0xea1942a835) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1da344668c5)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x610a212422843084)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xc21742a81d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e638c698b3)) (.fork (leaf 0x13224444809) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xda1942682d) (leaf 0x134838))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1b235c2c857)) (.fork (leaf 0x16e2bc538a3) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b21e42c857) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d21a432849) (leaf 0x103e00260))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17a2744681d) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe619431823) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1b235464859)) (.fork (leaf 0xf61d439833) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b8580af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x298216acf1503163c5a160ca9314d10ac67cd82b0857f2ce4202849c8573140430d418f831e3e92158c18f1f450a8e1518b36855f18945cd861a855b25944b0895285571d6439042a98c62187a153c49f16710a9631b862084d32cec32c8268854710c45d2843285432a4c530429f901220345a3429d9e9615bc7a6429b9f1e19047c8429992f22f644bb429792a22fd44a7418f9f3e063c7d0429394f2249c53042919092211c0ac4279936609e2147caf9168d0a36422884302b10a2e5dd849e85132cc446288e50eba22b213fc10f02b109e64d8815884ef127459c427592fe26045a3427389422ce2138c541174a150a134cb3b048a09a210ec1870baa0872137cb3512e22fd44b7426d87de1292135c8b1166109a6319862284cf157c5d5856084c320fc458425f94f2096e5498257924e298212ac83f1675094e30f8b3a84a32cd40b0822d122225da123c53d0a8a01ac2b5815a847f2bec43b423988de11ac0ad422d930625f40b0422b89e2189a10dc9eb043508a6207841102ad086e4f78160843304cc09a815a842f10342058156842b25d459a4213811203e2108cfc11fa106860d08e20841f068470f420d83423872104c1a11c3508160d08e188327064c69c4203832634da100c1931a6907ee0c98d3283e3064c6984197832e34aa0f7c1971a5107b60cb8d2683d7065c69241e9832e348a0ccc1991a1907660cc8d0a83af066468441d58332341a0e9c1991a0907460058cfc839f06ec65541cd837632a20e5c1bb194d07260dd8ca4838f03ac64441b5836a31e20e2c1b518ed06de0db8c6a837b06dc634419b98b606f40cd8c4c838706f462441c1935e2ce426a849c8373200c5ec88008347101c0ab41a19c2a000470b4023824a008c095419d946a28dc0ac41999a0205dc68141979a3e34843e041959a1e2e2468841939a5a0624697411799de33b45c08cc4820f041c66c400b801633a466c81930016067c0dd8ce9022e326c6558cbd001606ec0758ce9022e33ac6688cd3198a32e465481c11931064e6578b7f1961045e66c8c9116e6324a005c1c3022e06ec656819f193e06e464781b518fe065c0ca8199033a06840c9800b1f9e3f34607400b801630720c9c193185506860d08c34833b067462141998332314a0cac19518c5065e0d18c70822f06ec0cf80eb036a06dc6608cc3195e32c46558c9b193a32446458c7918d6045c0cd8197189631346238c3b01da30e208bcc5b022e31520e1c1bb033e03ac66a8cd7198a06fc65e8cab193a07066448c8116d6320a0dfccc5195e2dec65841bd837a30dc0b18c38837b065c61d41bb994205ec651419f81d606e464640eb837606f40cf819b032e317462f8c57189631346238c3b01d630e20dec1b718d906ee0da8c7a837306e40db81a318dd06e60da8c7c836f31940018c66836b31cc0ba8c74834706540cf8c60832b06640ca8c50833306740cc8c40833b06840ce8c32834306840d18fcd1f9630320d1c00b183506860c98c28833f06540cd8c4e832b06640ca8c3e833306740cc8c30833b06740cf8fcb1f92302a0cfc00b183106760c98c26833706540cb8c3c832b06640ca8c2e833306640cd8fc91f8e30220cdc00b182d06660c98c24832f0654616819703323f147e18c048333002c6094197832630820cac195032e3f1c7e28c06832f002c60a41959846064e5948c1e80172c94608400980122f44005419180122f3c005418f80122f34005418d80122f2c005418b80122f04005400780122e840054005800a2d5c0034189800a2d54003417b800a2d4c0034003800a2d44003400180022d3c001417780022d34001417580022d2c001416380022d24001416196562c9c5a1415b96522c945a04159964e2cac59f4157964a2ca459e415580162c8c004415380162c840044145961e002a0a1ca21001504c649080068247246c003412191f2000a08fc8f7000504763e7800682371f3400341198f96001a08ac7c9000d044e3d1800282231d4c003410f8e3a000a086c7170005042e389800682131c3c00340f18da6000a077c6d1000503b6366800281d71b2c00140e9800e1b1c00240e7800e1b0400240e5800e1afc00240e180061af400040dd80061aec00040db80061ae400040c380061adc00040c180061ad400040bf80061acc00040bd80121ac400540bb80121abc00540b980121ab400540b780121aac00540b580121aa400540b38d4a0022058c6a30011029e34e8008813b17d4004409b8be6002204cc5f10011025e273800881230d54002408b86a60012042c34f000901fe1a6800480fb0d2c002407b868e001203cc343000901de182800080e70c0c000407185f60022037c1a3000901b60d0800480d70674002406983320012033c197000901960c9800480c7064400240618186001202fc0c10009017605f800480b702f400240598176001202bc0b90009014e05b800480a302d4002404d81660012023c0b10009010603f8000807701ec000403180e60012017c071000900b60378004805701ac002402980d20012013c0670009009603280048047018c002402180c2001200fc029000100760028023000d006e0028021000d0066002801f000d005e002801d000d0056002801b000d004e0028019000d004600080150005003e000801100050036000800d0005) (ReplayFast.packedGroup 6 0x74c6a441e999e6070a0e9c371071607c40f48d1319e2074a1c5cd3b1a790dc666d836f9966331a0decc470379084662281bc839f08440e7836f1f6d073e0e78fbe842308441b8836f1f690dc60e78fbc85f30be47bb83711ed90be617c8f8087030e047ba83711ed50e0617c8f7e86db0db47b983711ed10db617c8f7c86d30da41b98f1286d30b5478f420f841e0dcc788420f85aa3c72106c20d06e63c32106c2d51e310826104820d06d638fa106c37b1c9908261ba8e5a84030804104836b1c7908261bd8e4a84030dd472c41fb83f608041b58e3a84030dec72441fb86ea395a0f6c1ed03f60dac71c41fb86f6391a0f6c3751ca906860d081ed072238120f6c37f1c2507ae10781eb0722380a0f5c37f1c21075610681d5072238020eac37f1c1d072610481c9072237fa0e4c37f1c1907160e28201019a345c0f641c59a7635020e1c1c303f607ac0ea8d14838734ec69f41bd83920da41b681c5037a070c1c041998c66190c31f819886a3249c59a415d82ee06c40c0815c83a33b6c76e8351071505d659c840909aa0742040c175010e020220bca7904ad0aa61548b3a867f05d419f43238ada0c8a004c00916310aae0ba82aa80b711845d58462808f016c023845e882b013402f845e811711945b8845e80fb01f40458540834b06242b6817d043e05b40d244139676188c5de861e85cb0b94096429985322cd2208c8ad166103160bd80c48817186c59d44018c4a2cea1ffc42d166d0fd60c68aaa87db25bc59a419183221a6a1f5c4a516710fa62518b3887cf22bc59843e591562cc21f1c17b0ead0f864e78b3687bf272c59b430d80020c321eec9cd166d0f6e00187148317062c51343d992ee2cd21ebc97316690f560bb815c87a710ac59b43d1885e2cda1e7c435166d0f360c584ec879705d4040403382c600ca1e4c18903490f1e0c685f880eb000c03a43c582ee1e9a180c00706010f0e0c88b1287832b3459d43bf80122c621decac716750eee4588b3087732b3c59d43b795962cea1dacac916750ece30e8b3a876305d439043af915a2cc20ebc8a91661072e00486a6836f15c42ba8b44819b075c0668cf719de04ec67640d381a62ce2066c3af039603340db8ccb196607241b4836d038a06f41c081c3188a2d7462343af8396331466481b7019b32bc0668cb0875b22ac59843ab81ae03540ab43a9897a09ca1d3c2eb00aa04921d2cd6d101e35ba10ec3ef047210da018c4fb02ad009e018802704390e8e065813901f50e864fc8a01168d0e7e5328bf714b90e061c08c5885370a6c7ca439d85363e4a0e5c1cb19c50db61b68c8486d30da464a439b835a06bc0d1428185022e2c14243999b7e222c6e043959db627c476e4393903a08f40b0800502b50e466fd81931bf10e3e6e68dbf1b822e7a1c6ce89130a3a2a1c5c9fb168d0e2659c849d16f2129a07bc0f916ee03da1c2c8e511510e0e0c3856086c308b41b08160855f2b6c56a8b46847f0fbc25141d189462ebc24e41cd95260cec52e41c7864218fc29e41bf93da27a45a341bb863a15ac2a0419f82022d6c07e41999596269c59b41978e9208fa0cac92f0dba25420c9cb3111d104be1578b3a820f058c36a4105924e29c44ac40eb82522dc409740d988da11a45a2400b832a0e0c0c98197036a34740cc81cd038e002c075819f037633f46768cff195e06fc0828caf19da03646404105991232740838caf19da04146484107995632646548cbf19a2041c67241c7838e32e40e88117199907360e88117039a3344673800b19fd0e0e69d8d44832b355c6aa8383032a351a1c1c1b51a3207bc10181d99a76350a0dac1d90706072c67381b5039a334a1c1ccfb0396338466c8cf919de2e0c67641cb836a333c66681bf036f066c65a41b58336071c65d419b83960e0c1c281b5036e0e040cd438586da321a1c1c369192d0e0662a830718ad0dfe70380071c110dee72080051c850dd67278b35125639421b9cf0b09c23c221b8cf6514f63d9a14dc29b1f2218d47c7429b85362cea1b7cfb103223eca0e7cfb900123eea0e6c1c7197e073c1b4819f1935071e0e6836f06da071a1b7c36919310db6640809519050dae71a83411c650b466df82d11b810da664880af19250d9e59d8adf105e2b321b0c90512b10d765048a07168d0d6e000835f062e0c321acca6517f2297a085c7fd022a042c0b04357966e0d545fe89ce86ab271c59b41158ff204543fe435391d61efc3fc43519db63b7417b8a03166d0d3e11e81da869b2cec5638bfd1599068e20181a28697188459d407b88b601ec230434988262ce21a3c79d02c1090e120824302ad0d1610c803f01f50d0e45f88c3008603ea19fc24301010cee499893502b10ce62d984f90a790cd6279853f066715ac2b6815a8663143c2868156865b272459b432b856e056a194c09301f10c964ff8a0502c10c8e0b68270862b15b40b68540862315b40b68542861f0cdc2b5830b8ac62e3c2ae4309831215b40b6823503490aa61f982a8860f1be459a430580ca056a14dcf8f1f220a6c5718b3684c32cc4462826086072cc4470883f115d0bfe6b98d88857736fc15d8dc085fb274459b428f95e60a3a17dc27512a50be67bc818d1ef50bde76d84711db90bd61f9861e85e72bcc57c827485cb2dbc09442db9d5a3b0a16bca93124e)) (q (ReplayFast.packedGroup 6 0x17d2327cb31075e0eec3b2829084db2ce4259826c8c9b063c21382b10c5d1926492892902b1191e53c8a5e8c83249c531428b96720d8c25b8273851609ca217ca7114cd002e31a842f001617746ac400b838a002a31dcf2109c23c8a31acd0f02e6344229ccb351ee22a4a29ac5350a722cda317cfaf039d18ae2ac855d01621482312c3a51a8d188e01b85b30c4305c40ee461f8f7a205440045e78bce175453044cf843e133a30ecb35042a0454116461b866e11ac045461799de04ec6764615821a03b40ac4611806e00ca153c2a71671183659d8afb076d012e01a804b0065169e2ea85a68b8729c42e142ab8e860aaa004caf90011182e53d89528c132cd454986f707d914b60ac87b90a59046608c87fa8c0f0ccc1334083813e020a301c5590ac20cdc2ffc06d02b517f640387bd037114a67548ec11da614a22fcc7c1037105460a889588b9319942e445f795ee00222fac0930b5117261a085c88be73cfc7a745f182fa15b413342119b7e22546e041c39d76066e7678ee2822f066c08b81c2837b084402281bc8bdf08b428c45ed9cce39f22f4c0fd01f21054014815a8bcb09d428c45e381fa00a407c45df966e023c23782a28bbb35b41138d6e8bb33b6c2408edc8baf056c26185d3807a13e2296c19d0a59173e0ab80770a79172e7988f3e8b9314842ae45c5811a0cca2e1ca7b0af917066b6881d1add16e63338657076d16d66ca8d9c8b5b1ef443f811d100116ae01b84f88b5305c413e459f8c66189a2cbc9830a3516066df88991b810c9676d83251db915fe52883b48afb05c42a14009951e00222bdca7914bd044617e8111065915d619e855887af2cd41eb8bf3042915c637683d685af29e416b45559ada20546b745479e7a0a742368f431ea2149229cce23064e389229bcefd09563bfa29ace2312163892290c5690a41065e57d8749032e046443e452988a6129422a8ef508c6083c2944531815e116a0a8cbd512ad04164848104829733bc676814b02a2056a297c3c502b10f1e19e830a845f08bc1e3452d82b21eac1e2452b9da63b9a041c08307950a9e25982a68a5311b479485250a4f3cd47a18f508a4b121c1b9818f084e076415882028a43159c5a2451d9b3a36ca28dc6e314f214664a98bef12a9145e36e81588a2b159c2e685608a27221c3a0887c8a231c9c1d8450f8dae041a286c7bd110a21fa084c951021225621d9c6370765142e3a283b0819f033c06881568a0f041c0ac44fd951229ac53344f983be2e1c0f244ed8496092425443178b6e05c418b81af03b90c5e2db8171062e13a40ee44eb8db6041a274c1ad02ad048e546880d0ff9042e1f683d70246042a273c6dd020d139627a84f302ad138e01b832889c328e42858b3a89bb05940c183d48157101c06780aa89b32a4c52e403189f200c2194c2d90651135e01e8332838f05c42df8321038e2f0c29d44d1867a0c32267c16d03c5093e127824d02ad132e16c808701f106060c083d4898f16fc0b884c583b62e4c0ee44c3843e088c0ad44b981260ffa19fca7906b102ae0558087067d12d659d8add14520ed2258c763076112ae2638a0d166d12a61bb837902ad129e5188a3302b112967738ee905ee3b3c7588eba89472cc445e83ba89431f941dd449f82022da407d449d811e03f224bcf2f1e8108367928f010419125676f8ef0891f3adc768448d9d6e3b2a216ce8f1d49108e7318e7886ff398c73f437586fe0dd2210cdc51bb1107e6e28dde883b0e4c6d743919b3236ba1c5cd991b690dee1c58d8883a7074c6b2436b9a963592102c1d31abd07b66a58d5e839307241c88e90839307241bd8e7a83930dac0e481ed040a38aa1b5c36b1cc9072620e81c9084637c220ec41b0842376a20dc419083e371a20cc393083a36c21c9c3930836366a1c9c38b0832362a1c5c1f1071635d20f8c1d303e235820e9c1e903a635321a2c017002a032c1a24371902a08d41c9436f966223943b288a885f317bc2f6419b833610b20e1c19b19ba070c1b88cf483d3066c0f4836f19bd0a6e17c829a884b109414d442985f210a2243c4250851120e7a38f5688e33d247aa446d9e8e3d52234cf2b1e75118e7958f3888ab3be41b444539db23bb2228ced71dd9113e76c8eea889b3b5c775444b9d5a3b12224ce851d3511167438e9c8887082473741a19bca068221ecde7034110ee6de8dd0887336ec6e844359b7a374a219cd911b4910c66c98da68017002c6c0442f801635fa216ccdd03d1066e216819b196d10b66598cca839f3ea40e742039f4e073a0f7cfa91f5907667d38fac819b03346b441c5819a359a005c0cd001635aa0dac1c51a9d033621681d9040607bc06681b51a3510b60e28d52885707146a841cf9f56073a0c7cf9d031d0a6e7c6829a88533e2c14d439d9f120e72213cf8707390be67b182f8884b3d8417c43819ebe0e021b9cf5d07010db67ad836c86d33c1c1b4420f9e0a083a16acf0305aa0dcc78742d585aa3c6a1c8ce7706f70dac73042099c620822100ce2f040107ee71681fa86eb38a40f6436b840a0dd41bd8e2706d638da1bdc37b1c890dd61ba8e52834337dc0d041eb9bea07aa0eacdf303a90dfe6f781c8840b108c102837f1bda0e446fe437f86fe382a211cdd70843370c20fcdad083b365c20dcd87083335c41c5cd5d03e3) (ReplayFast.packedGroup 6 0xdcc7a88f430d761c1477384a50f130e5476345b59b9a0e3c1cc85b48f0b10142004783967620fc57c83b68efb29ec51e84e10a791bf637786fc8ef3237c37481590f7e22023bacd6d104635ba3b9c6f711ca04523b6c2bb1b911dae45c88c7168d1da6377880b0ff91d9e046810280cf019c2b1475b966220fc39c452f8182036c3d887bf0a5d1ade0c386b68eb30b841dd4757916e23641dd4755906e20e40ac47539e6217ca0cfc133033d1d4638e83bc87c324144fb83e08a6b37ac1708de8819b14d4066874f1ac503360668d7a8e9f35b46b78b971ab11d36750871d1d3d1d2e3b084ea8a5f129c29742a78d120fe4153474391be1b4a2fdc6430bf60f0239ec2410a0a061213ec09305b209f45cc827a8e77011416c81e48e732cc446f81d68427055c06782128e6f0d041f640f78982010c07b47358ec61d940ac4733844a08845a243b18e520ec2011c4d500451cb675f8f511da63d0c393cee70e0a1aea392cd4706d635dc6bc85dd1ab207b2391c2d51dc63b941ca8ec709191c865498a688e3f024c13e471d88122ce238dcf4f07011c6632183b88e2f36fc1658dc0887723840eb4435887610d46df8dc11b6e2e7c6d443b996760ed45f683b88d371d8c3b2819c88d3034c1f243698432067a015c54103c60774015833283f70da423441d583aa07ea0e2c1c51af514d60668d7c88d31a6c23442098d363cda100c2010a6a08247384715840239b2389c2011cd5083e77b820e8e230bdc59b83251036205c0e846b1966a2a6225cc9a70d6105e659b863f0971057e45f81788263057c09846718ce22cc226ec327148205c4321853c896320cc39584b08707069c26e40c98cb20e0a02ac05501910f7e1ef8b368bef286c2fb435b89e6100c19e835a86d710ac1b540a1814204aa387cae1076d1c3657d83b68e1720d41da47098dc2255a383cadd16751c1677a820e86770cec59a47038dee1fe2380cb3b134e2b84417860c8df3269c37c46ff934e2cea37ec80b0ffd1bee57683c28df30674358cae1105e1ac2231c12b16c204b222ac45508c5032606481a90c211bb60f8869f05fe17746ac419f811a067a34ecee305ab1a7477982d48dd72cc41d783e517d51ba641e883b02b1052e00d80190295077e0ef879885bb2cc416e86e7875e2fac1f24495966a0e32106c49504191b7e59886d991be0eea36acb3111ae22ec1f346d39662075c5f083ba8a2320b43a385108da32cd449546cf8a4205240a7833280b309f402c82828d9b36a41cc86cb9b663722364c5d50abe2eac35a46c78c7e024c1434537998a14da293c4431bc211240f582db0402113473584551d02118c74b846d1d56121c75f818f1da618bc77382b11dea109c10783730d36149a362c03d0446079a195c2b50655138e25980d109c51b0e40387bd10011b0659d8659048a104a0dbc137027206dc10c438f9b9e0e3c6d48db28d7f140c26846bd842216040b0423b846e08ec5a243cb81520f2a35dc69b1e691ae64608a7f07851ade2ea85588d6b17542b046b3966e0c7c1e74127824a2ddc09346b195f62b421e8c34101150c160f1867b06090f3e59b83cf16d20f42001c00308f6056a357c21901d51ab601f86548d570594354c2d904f91a9e53c8a6884ff2cc446f84a282f3230c01e80fa826305e40d683d4824304a4026812480f71a94011807b02b503c6078812104fd04264ac810902620582352c133014604aa02bc0f900ae03ea11acd6d1ade08d411e815a868f02b422d41df8f360d1a034c1dd00d2077a31dc7c10ab918d609b813916890246048815a8a733cf42368487031e3d0c7a88373084e0ac4317405d80ba015c13d45378c2e07a2273c7650de6139a1e9cb3701260f4c31f8bb707fd0dee0c48160840b2ce41368bb3047d06f631a8d59037a331410282ff0c4a0dea294c5390a6e18ec74c8eab1d2614a22a3c5390a8d149629c8524884b14e421244558a6e1152106c63b0a6e08321b6c53906d90b5629b82d4885718d421543758a6a0dd20fdc53503f5106e31a81bd0836377a100c5350401110e29a8442838b18d40e241b58c6a06d20e9c1bd0c6a074a066c6350199107631a81bd0839106631a81bd083107260de86350a6a072475246a3837a18d410246a1837a18d420d8dd88d3f18d40de837a83e318d40de81f083d318d40de81e8822f18d40de8116872718d40de83931b6910ce00584328863002c21844878a72121a14dc539053510a629c8428870314e41c043738a720dca234c63b08d1118e31d8462841f14dc10743698a6e3bec1b4469d8c763c9a34dc63b1e511a663af876102b11a5e06584ad01f90c9e4858327166d198633085d109b60bbc34381ca8d2b04d401e81008d271d7c3b0819c830b06141ea458f8b1e29ec530468f82ae068c346c33d08b519fe598836f11ca05643b181d68cfb056c199831f0a7d19ee0ee802b03c50e161c28b308cf3163c53d8a6081ff03fc5ac80fc87bf0f7c5f783dc8cef26ac4d681588ceb032c095466f8cde01fc0ad44c780860b6426346739b7e0b3c6e04671907e09aa337c47508fa2d121e9cb37012618fc1e9466d967620fc57d83bc847f2ce4259823e85472cdc25982a28cd733bc3cf8cec83872cdc75982f7038519a6598883f16622384454465b81260254196465581f62d9c07f45f58c7e))) (q (q (ReplayFast.packedGroup 6 0x152e2a6854b0ada024244bc1710a8219ec2a983150a9a0242419c42f1066299a449cb3907560afa3adcde10f410da659d84e106d21a4c3ad436982e206ec18a87a905b2032c1b44891905222fc1f3488f8dd22384369468d89aa0faa10bc65702ae085c346488d9aee201a2a4ca611802297229dc4e10a920ee4321853a8aa7154c2a587ca911713c409e44818146120422e42f58c6e0bd2444c3711add221e749880c910b175c10c824c910718d4231487b8126087243cc2490496055a43acda90a4d11fe022804312a111de76d8edd102e11fc23b823a8d87282c3614873834e0eaa437c83f0da50f2e1d583ca90db0bfc6cf486b873e21a63be8a6090cf10bc5338a7b0a79219617f839086f73b6c76e85d906f50e761b682b1873a0ac2431ce691cf90dee502837a90c30e44210409d9d26203475d4099813202740f1481195ba20423e8c7d1000a1af242dcd6d1ade08d40bd873c8343351c0da80cd101207a439288071b460e3c6f087a10e263a0421884350f3e110c22482db1d8e068429485d9102a39f411a8e6707261cb23f4cd9f0fd1216620588539662213e46f86d2909b07546cf8ddd0fd336a43668db30fd1212e767869c908f2b7456848459bba0752420c019003a1c5c11a8dc9107b0bfc6cf8db2812311943cb8090850f0cac14348398c7a2d1241bca7b14cd04962df813c81ab03540548124906729ec09e48318682116a361c22d0d8500ae0b8802a8bfb237c2fe482f8caa00f42e280fe84e709cc59c47c39d261c1440686bb1d763d0c7678f511dc61f0c326482d9672032c14547a9819612dc3e5856d0f5109360518462830309340c047458c86196a258c745096120ae472838517d20eba413c4bb032110b6211842c904b27bc1ef470b96762b843854823966220fc36f43d582d20f5209fc0a3027e11d4062482195a60eda353c9270d4d204e42187478f7e0f1207ac83d01e90ec66ac881281eb1d1c1d840f381ea03cc0ee48138d46204a083c6f5020d1c6e23686bb0e3520761c0864c9037282c4848950902f17640ad88159db611ec76e481385fe1894376471b9e863cc47a88f3f0e361932001cedb1dba1764001832485571ca4155481192120cb239ec815103a05820b2c1650e791f466df82cf1b811f360b283d48dc3101409743b396760fe41d946c38a321b841b0411d8c3e1b0c0f1411982e21d0a01ac11d023100ce01a80328093012459847b58dea1fe23a6c6f309d5109e21382b08c5318a43168b44857f0afc59c47438c862b7429e40498e86012441f45378f6a14da317c7d10c5d149e3a687d10a4d1bb63e687b50dd906863a687d1034114e63e885388a531d343e88528837b1ed43e681bc8a8f1f442a3442d8e9a10b220dc7b50f9a106a225c74d08950b6e3a682da83a71ed40e9441d8f6a1f3420e44198f6a1f3420c46a38f6a1a8a350c7b50f9a1a8234fc7b50f9a1a7a08bc7b5022d0bfe3e682fe87271f343da839288671f34219400b8f9a002c6c88da6831f1f440c742b18fa20ac2406c74d1d5120263e68d8e900f1f346c647ff8e9a3aaa3fdc6430c660ed23fac2d30442078a160ca711452249c16043d7845a0f5a024c5910b2a2cec59c84050cae04ba019c04900651fc60b383d4827b05c4319853c81430b9c09e80a0857f135415f41c98f9a1d343da8e73039119363e884290c991fbe27085a68fd70aec6d447e99b9636541c8477f8efe254235bc6650d6d0b1e1638b44883f107c0ea47dd80861f723f3c847146e1d423f0ca7b14bd1f760b387db8b7e07723ebca711452297a3e9c657107e2cea3e8cf970cce3e62218c7cd1b1e10c21c7cdb9071d04861998121099a136c29042cf859e0b2c0ad47cf924e2cd20c0c16703011f366c18d8508172cc4420433b81822cd437a833a86972cec1a5840a8f9715145c5854085030cac14047c9805a056a3e3c8e50c9d1f1635d8f4289d306bc274442188420dd23e1c38105aa1d4a21bc23907e610da3ddc4f70c6615f23dccb3907d62ecc1f443d389820f4a3dbc0cb07d507c63da8cd90c2e07c219dc33b07ad05760b4815c83d31ed40f485368f6b32bc0698cb08edb367c6d9876c8f671c4c740457d8b6615f23d8cb3909661ebe06583e88f5b1a2459c47ab925a24bc0ac466b89ee1a24202859e86972f141a541e983d2045c3358cd8845306bc0d682288f531ea409a87ab04311ea632a803f06661ea40ad47ab86661ea21e9cb3706420f4a3d4c31d03762e2c2a24535814614d21bdc47b13fe0dea3d3c03d004a076a3d2c0450086255a3d1c15b063e091a237c135093d0d1e332834680b711bc051805a875b2cc445f83ac8e5b07546e48ddc8a6b120402d4525864607ae11c861b08c2028c0ad41d58a6a07520d0c535086a36e40d08dcd0886378422481eb05b61c4c2268e8108aa3a5c2368eab0e5a14921bac53506e91e8629a81ea887b14d421e479f8a6a06820e4c53503911e7631f81710a762f0c29e479b966e2b84196437b86f6056a197c8e50ff90c36197830c80c7019403181e282371ee41e2811b1009127e01e849e8f332a4c52e45278a6a368c21a8db7034216d42934565830e15923cbc46500a6116a3cac6570cce0f023c9c6f70ff11036125840d015202023c5c16f0ada150a317cebb1daa114c22a846d090e063c31782b1084e) (ReplayFast.packedGroup 6 0x63e0c781ce8f6b028c096447b845a20221e8c47b07a11c8e2c884f70b6604f22e9c81708ee174a2c8c80d0b221c8a1cbc5b700860e5a398c6f50e951c8e59a872316720b0437042fd8e622092088c7c10f690426088810905f900d601a887e87970ddc1e584a890571c54740481185c21a52404c6ef04291f365ef8880840706b43e64165835a0592063c0c7101107660ec82028e7f1ca419646cd8d9a21121d9c17307890a961d98bc90549155608b81ec86e33a040efce970f2500166b68d6f0aaa08d466c8371000a1bdc50e873f0eba23940ef42a587f20a92406c4f110661c8c3708b388f5f010c25b80f88e4716543d7448f891e1c8a404c0a9025914ee6ca8d9d071614ea403ced51dcd1ffe02783328fd313543db47e786820c2a3dbc0ad08c51ebe59a86b1124e01c21d3c3ab074d1b0627886330d811e9e41a869307591d7e131878f06a50dd66ca841908421fac1ba40a18142148239ec829109d0b4631b86c081eb1d7c07a42c79b7e370416882c68a5f22246b643e39ada1cf46b7421b82c2086c1f143e1966e281c1f0443d81c2210c2974201887a08023cfc79f0401110e21e844283df1e7c221418f831e07ba0ecc18f03b1112e3ff844a8f431ffc76047938ffe3afa0e2c1c51011033606688088f07378c3d0476d9af2201a293c00b0a4d07d62b481f48eab12cc43d426384c62cc23a6c28d16611ce64478b308a5b1d5429646798cf22ce2248c4911661026e04d8b388e4b204459b42f585ea2cea38cc89116611b564158b3086771f9c59d40bf817e0cea153c2a71671151627781ab0b66169a27fc5451661060627f818083231a040c8440d818e1032273c92909cd04c628281308d431db43f44691807a04d4111804f00e9057e0af85368d1b18d433a468b90be21741ef45a985b216a233cc4050d1918b60d481a702ad0dd6350837488372ce4202809a87b72ce41fc83da83ab106c0ea462b92ae2fdc4a745a98c6616a230ec2ff071507860f18b5903c117ae39288068bd30eec5f183e48b9b3a54406454f867a055a2a2c75d11c222421a1c343077514de0c983ba895f086423144918eba20aa218cb3b033a1c2a17cc52105f110be27084f10e1510561cc8dc8872f12dc1cb43db895e0faa1b4c30f0bad0d2e19b808a860323ac3c942f98c520b72171ca29085d0b762a28b870a7d0aae418861c832316f431684bb05c60642146c82904c71cd421d423b8dde0f6a104c90512fa255a0fccae11675068e4938b3483432cec202834a8303069c0c0412189aa1eda058c0ad05d6049a01dc03b01f1026e26a87ae813308247a140979cfa221a038c54914c229ec445402b905e20cc0b8812103f208ec59c802b0b9a178459a89270bce29ec2a085530a9a01c44178b31107e20cc358817100562cd4493886b0c66190c1db863f1d623e0c3c185e714d629d41c68e73073e2ce479e829d1e5a3b1c6a381b5019a20242188f590d260a3466c8369022e39746ea86d50da61c940e88871100e3bbc43a407185b2032c0fa81a70352081c5c981a303b600f42a58333099210545a282c5060100ae598882f0d620e7c51b8a3516723cf4419809b053a3cb441f8f591ab20b7466285370e4a201c0158071080a0fbc7c18eb11baa19fc66c83691dde185c0de8e5d1b3e2cd4739838d03420aec1088da9092101c641f88df05f20b64358839f146a28dc4198171024208ec24c86790a82154c18a854d0a9e15ac04c873509aa022c10c854b07d2025c3d3803d01d6076c038862a813320fc39c402b966220bc41f86b1073e28dc51a8b3911be0b7417c82d9106605c4090823b03f202641558bbb03ae1cd40158927166900ae5308a7b0056078c352808d026602c4038826285570b6441982aa8933249c59a42f981a6075a16ecb3111be20bc41f86d285571354358889706a229ec53042638d2e2d1211dc1710b7a18f429e41f98c7215a429f41218d6213841cf409b966220bc41981710d62029c59c809b166a249c17c87190932179c4358a7b0c7a18e42a08553062a15342b5812105b207d40d381a91726068c11d81db04c600f42f484850a9507d616c817103c61fd4155873282432cd449385e714f605c434982dd051a135409081a70352081c5c9820b0346076c07580290a9504860b8867b03c61fd40fa81f902410a36493874d05190da62df83688a771fa415d8dc8893320bc419817101362cd449382f91672034c24d8493093213442f382dd14f621cc44b42f989e214ea04dc82f014e20cc0b886b1073e1384420809b124e2cd204dca6110d629ec31e854101361a2c34882f90bd5227631c86349137034c0eb48418d6205c4300886b124e2cd2419c6b114520e7a38cc8330e3120be59d86b102e218cc435892716691f6e261873309921e5a2f7c1890bdd1e4e3df87928e4f010c3ed46e19676195c37044919e7a3b1c6a381b5019a20242188f590e4a07b44038da3086a36dc3cf85b50886378422487a105b61c4c7408e970a521ffc73e8ebf1cce3b4c0ea84531bba1154420853900061c9a11dc56b0a9a068c0b880a7092213440ab8087010617a419984ad007a08ec0ed4491814e122c248882f0a96219e0a686ce85970b2c1e448378a420aae36784ad105d0a3651a828d0556067238cc71910cd14ee35884e1106e14ea44cc19d073d)) (q (ReplayFast.packedGroup 6 0x18fc18c831a903b0c9c16e47619e9e3e0c40e455f8ac62e442af42a789520a9a36dc8e70bed1b3e18f82dc856b0ad40d243b38f820eca2ffc67b0bfd10ee598883f01a610ea0a3c6cf10ce051c19944eb90de2cc2156c76109d61b6c156426f84de2cd23a5c92f0e9509be37a8a9304dd15362a68b30912f086415e8634875f0ebc5f481d691230b640b885471726076a445c0d307d5114e76a845308aa11b4243818f084e0dcc7a88f430d761c1417b8ee6911329c452f43ad96621d741d64881911a0e942f5406780ce156206cc2f101b121ee3448b38848f056c18e8246807f00fc09a80fa83ab07544224721833a29e439047db86ea10843dac67304691c7e0ad83330fb516d677282d4899f0b6438f408f811e03fa21bc1ab099d0e4e09987b48673087c11184c3066e0e4a169c8d911ce06fa141c2d305050c6e0b8833880bf0c6c21b404d80be013423043f19b3a36e42da408b87e20cf4045487581a609da417c5b302e2130c0d581e0899f16cc267450594f629e40f144158c7220ba1c9c091061507560f4842b1ac622346cf8393082a0752281c5050a06033a439c33d0a061ada3f5c665015605943474347867a0d1a3dccb390e3a032c25b84188c9b3d441b9864c8ea31a241a6419791c2065a384c0ab02ca12a2354c9830e11090e0558242849b04cc1264623810e1aa22d7ccd90c2e1a8a29fc4ef066615f229dc76303ad090e01882428423397410843cf9052075a1dec83f077901a627c80690f9108e611c83ce894f0b64311441f87f21d420a0c3330a42013c17481410251106659c84d50f7103de04982d901ed0dd66628cd90c2e0dd20eac1e90856358c44681ed05fe14ec6ca841903aa1fac20f416f82de15b429f42df96762b7425341cf8b5e1a0c16f81ce8d5305c435444a7894e0ed229bc53702510bee49382fa8f5f0b643d74871848a36a2435c2db089921a617881ca9083231c420484f8eba33120aec24102b9031604680c48487055c121815c8dcb282c37282969087231434c470d967620fc38646b5830e1ad234cc69907c921065048840829305240a7815a8e1f2cec41a870e90832b641e1406b80d609ea419c1930eb120be164827a882323143ae84108be73cf414e85f2859b22f41dd42c9859a0b240ad438384920e0a413c76b104b235c1dd480d82720f323edc17d0d691f0e04681008f07091432e82528d970b8446280f887ab3674365884483630dac44683a4830706c4124818307a91dfe41a88bd0c191c6606582eb015a135403d460d87ca2f8c1dd45919b921e0a2a9ca0b0efd0dc62708a5c805700ac59a892680931c4c1b8402b8d6201240158a7b14c115363ae87188a97010c25b80fa805700ac2c8888a8093175402443c9895a13243dc402b80922cd40158a7b124e179a015c0490f862cec01589a716721c740b88b350bc21ac416c8927073e20cc1e484e10aa618e431e8541061e15343ed81db007a13542a5402b8d622cc459d883f0056183459a864302e2249c43547c38baa01223d8ccc503e11ea65608a5c8e472b041cf46a1802a004c00b85d68c833a5c22545279d621232171c92705c511ee59d84f10cae094a20ec375083a0e64210442d921204f21e4c86914b90eae23d8b3484232cd4739838d0859012610880490d622cd459c868900e2249a1a4c5810ce614ba18ac2c304620f22024c315009208441a4865709e204ba18ac04904222cc446f86b1158a2b041cf81d701a616640e042118422012459d8b31167220fc38e88df0d622cd418a8b3911be226c25b84d50f710c5636983bb0b7e226c1708043096e249c02b84d90a9213843d44211966a2cc459d8049135a0eac1c68e5d134e3b1c7778f8311be1ac46a381b51ab2358c6d480cd1ce6084416089270b2a22647968f5914c21bd43a5829d14f63cf408a8cc5062a07a400181ed0eda3754293879d1d61188625683a286a71bdc1a9826287571ac42708bc70c822fdc26c42119ce60e3472e8049167626b459889ab134e3b1c59c883f0e3a3e0c46f86b107560b0436981d71e5a3314069829d038216647ac8a61113229ec060831504223ac426a87b08423356433f8cd91dde185c10843ab96721c744d686d10c9213440bb83ab038101263508a7b009218843588a61124e2cd2361c9270d851a8602486a109c213c43368b308d431a8459d859102791a86350859102791a8608c80490c1a20fc59846218e462f1c2c38b3b0232183441f8b308ba71354102404980561654024454785b21882294c4d501961ee2024cb310056166459c80cb00922ce4065828a80930124259827280933ac40158723167620fc0248b35178e161c1608119077228d451b8b390196351c0da8d591ac633140f481ed0eda36a40668da31b6e16d414e83151e5a3cf41c6859b0b32237c73985d11f063b1c72e8d47036a03340058d591ac633140f481ed0eda368c21a844308920b6c6ea83bb0cfe1d6c1708cd90e263bbc13986171d0212ec0de8e970ba61a843c9844d108a3b4c22a8e671dce11b473e87c28423351c0da8d6303d207b43b68da9019a368c6db85b5001610d434f86a10f06080422482db1e7a1c4c7408e970a521e4c73e8ed31cce114422a85470d761c1477385d9102a000c11a8211083a107a23bc81708ee00f40ed480991820eea0e7c63d104d) (q (ReplayFast.packedGroup 6 0x5ec04f822d09aa20c410a43b195260c02198c0d3057d058e59a8163135a030434f420389da167a0b1c67702c62b045628b390e3a2cc426a8203167226ac5628263019619dc560871d0ebe0cc44d68ac110f60ec43f28a5f0f550ec643d8ac515820f940788646866305d404d8b35097a1b7419f83310b661f941d8829686630eec0c985ea84071b7c46f87d90fca075c20680f101de297c401887b0662232c23287c110f2080a2f5c6570fe114de170853689d712ac07e422991be13aa0d6cb39035a08a42324011812618dc12486aa801b004400688790c45133e4938b3485e3133c16c816b02b608642f541cb85e2194c34281ca88d711ac59b46b390820862235c46b0d6508fe59c84d5047d17fe2ff8783810a14f2115c4050455189e256880c88c7028c02684628b9b18dc43d85010c4d108e2e68e7308451dd645187750fa11de659d863308f51da60bf856d0ab91bf63b48be50df91d9e26a812a8ebf1354065824c8e6f1b441f546d79676269c387464d8b660ec22e0c6bb0c99094e3198782836306c46a388c5166106c60d88b390b822cec31984050cae13c447482528d4b04d42f5c03d020517a60bd853e8b8f06ac2d987ee8b832cc447284ea87bb1354201827686af2cdc1ab83dd064e04622b8caf310411426099876680bf005c02f44f79ab20e94464444587e21d6a207c56b0ada086426a80eb0d4a1ffa1f6c5c70ba22d121d8c4f708590e461d8839087071b5c4a940918122158a17fc50907050b2e10f816b059509662228e731d0106f66e688711b6d015602a81bd035e09620dec617166a01546a38859198a07a42f5884d16621bb454988df19b209640d481bc83db07a40f6425990b233140f485eb1662213446f82590816185c6a386ed19b221e400085e903ae0dbc3b1878d048a21443bc42598816185c6a38cc503d217ac42686ed19b22ce40658dd5108a2cd45498d95048a0b646ce8da91b6637246df82590d2a236c49385710f22075a0dec73712661d7a02ac8e90bd62cc44268d4700aa35640f682ff0b82228c46d83ed19b2185c0de88bf11be102c1dd43ed80aa2374598840f11be102c0eb87370f1e1d8c3c880e1166a073449983ec8ebf102c0eb873714ba1e4408f860887db047c1f6473788161d7c0eb46058d021a145a2440f967223b459c80cb16721a2415f405596722cc402a86d111be237420583bb05c213b40388a6100ee05c453d8879003e131202ac8ef09e223742f58b31109a23ac6a385dd05fe33140f8805510f22cd44938b39081e032c37b88df081612ec26a83890c0a1a2434281d714c21e4453d873703ea0c2a477cb39019619e2476c37706f221e2475c40b10a523a60f48859198923765498b34836f08640db8337061508e600e801704722cda113c2271009236e6ca82451b3a37546d48db3108a1f446e44465967212a41c4407f80f201fc23248c99ac62232430cdd50eb521361228dd51099207e00d801d002e18c445448198d6217543fe45298a522ce2173c2e70d1901a607d805700d10f9e59888e107cd1f866db8dcc8fa70ec44304097966a39cc1c6809688c3014403084608e4f35b46b78819103e2d1a381ca930e050f0641f83c08bf71f4c3ca42b985722cea2c4c4e10b121f822bbc8c9167515ce33385fa8a3f05c4393450b95aa2bc41db406380c6181a157c2af076909e651b819d04f2142a186c31306191346268851f078d061632185b882d305a40c241b7836e15cc2bb863491af056432487308fcf1f9c1ec40f985c2010c07c48d582fe1582326cf4308e21932347c6650d1d127e0098017007a01a424f48d3864622ec00d808e87a70f4c59b48d1861e056a115c65704550ae632b82b8919f13c429085428b3713bc2cd855e8f932cc441a88bd0dbd01b603687c8919b2cc447082cd90520b323c2cb3b0d0a1e12464ca2911911a6634c8b3091970ddc201887485bf2cec4d582de80670de401948c995be0ed2461c4b3011d22ee19186ce8e1b190c318870c9167067459d47f189de17542f8830f0e3e0864111c04f01d501d60698b39096609ca013c223009e04d401e802700e900c60ab80310fe122c610f816d03cd15c659a89830ae10a9e1538b3885330d0414c460789de181a457c0cb0ca922b60c983ae9157102c41a85f486cf2cec5148366908f2bec4d38a29108d22a627886cf82b60ccc36748a78f82061c43b442d864e10b2452cb3b0a021a24370408f8432023c0ad48438d0e210a445c4d51115210e26981ca8beb0b642fa484182da087c0f047218f162e8c0b746f18ba214820ccc63303322cea283c1590de2141a0e2c1c51ada03340da8d47172a35ba1e7c8e1079d1a7e493872083ab1a7c0ea43ab90862cc2073c0e70755106638e84188eff1dfc59847838f062cea1e4c3c9167110462088b30830714240c142a5854a2cea1cbc363072d0bf617e8b369013202459847a78f4e2cc239ec73d16610b461688b3a876b2cec1e08bff07690ebe1d78b308f9b1f3443f44fb950621020aec4fb02b91b9e3738b308c1b183459846c18d822cea07ac9a901e912c64d484b0836306c42f548a3802e004c11a48a1803a006411a489f8cca0c3a2ffc5430bfe078a3abc7571661222619b817f043121be5148888804702b401143bd877a2cea3e3c7c71661219e54986a68637) (ReplayFast.packedGroup 6 0x11a40758ae10b7210bc18782190be22cd4358841682bf2cdc1f784b3047208641f586d114f215ec07bc5e709c217c2045c83501161fcc369408b99b204c46a381170796185c662836b071e081c1e28435060e20d47ac8ec7053a130459b8eb305ee2ce426a80b101960fbc6d48239073236cc2c8820102be375436680f704b2141c35583bf089a3b4c7738eef04da1c1436881fb0fae3cb435d85391f06195c27886810115057e41a84c1166e2ce41f7823909aa12cc065830704da1b4418f8219011e057c094431f908229ec2c485e70be108e659b831f0c36061411c44c1860e20d4570842f0b720c3c59c84d5019603541c987ef043214dc2eb42e99b8222546df42079672032c18384d50726081c45e80d904460ba441a8ae1085e16e4187815b0be22cd4358892709810ba611f8b36840f0c1c59c80cb040e035411f8b36840f2ce406582071672032c18384d5072620d4570842f0b720c3c3f785d704321e32103c23f166d03660c986708117032c054862d078e022c207856705d2036206ac0cb106a2b8421785b9061e02a431683c7081e081c0fe85748153135406580a901aa12bc10385f08fdf21042f88b350d6200a22dbc1930685169e0ef838c8a0716dc1b1828b0a06169a1b4c4ef0bbe0da22bbcb3b106a15da07bce6701ee39723f6c211091906f61e581bd10c11f3e1b58d4704fd1f2e07788b48ae31fb42b8472b8e5626a41ef47c7924e2cd230ec61d0b81108e2118eba8f7f358c2394651906a2cea2d0c9270fad136e4438530898329e453042e58ca2136c4344089966e130404482e48a9f399c1df440190da18721ffc65709e210021dfc5070a9d0b9659b83210c620ffa129c2531675095e50d83be804b13842d08a5c804300840658b388043008401281db0b662a4c0144025804a00b4172402994f6095a010c02100520b923d5c15709d2129a251c33307050eb61d688e5198a128c6a381e88f530d340188ad083370b54763819a8f43239466c45c185761cb2288cf3d0a22183c76982f7089e3b9c22a87050b811e666ca84788f271444307478d906603aa322c6510c8a2d123aec1330f851d3e1ca8ec71d9d0ff61fe8b388e7f16cc42047358baa181a399c3b70cce1fc2398c4f1061d1c8e06f8d9507e11036733840c854b2cec43c82a48e2b0b640b885b30d8b06ac36245458c6621ec11584ed0a891c4e1dd86d310211bb646088b705e5151643d822b10f600041248892895f1354257437f895215120bcc179166d01be734837e80d701bc03545658baa159235cc5b30cf51aae323844a89ef07a427b8d468cbb252c4a6865a88673564219454f8a9e191e7398e7c8c5f2cdc4d6873e869f16cc1a746238c7220e2111c13504450e0e27787ca86c308b41c1836083d307a4446876d0e9e07b2307ceb1166e3cf431746018622091a2fdc82904fd17ae210823510c911e630e872d07ca0aec2c74179896605e2239c5dd111909f631f827c8697130c1a584c308e611e439942f59676195c17a458f9b5221922b8c8df10ed15466d985908083163c493403b808200ea08bc117111a1db43a78554886704c46b1876d09ee351c2aa43a586d621b46a383a4808f04c41d98cd9008e33120b9c43302e506b61e283cb086a037c0d641d38262074a2a7ce990f2514c674c87a088973a6422545119d2e1e8212cc71504b1141e38a8e8288571c4c12c440d8e263a0a1f2cdcb108907160e28da087bb07146d1400b838a002a066c0cd1b410f2e0668da2878b0334005438b8dda0e2a1b5c6ed1b3d07a60f4836a876707a42154117822e0daa166c2cd16610ec639a85068397137c0e542df87ba2ce2120c571167503e645f80f882d309040b440e795d61ae2072c0dd05bd035e07280e68067035c019412b92521cc204fcdd503d210ac0668cd90106185c440809f0f3e20a43ad812b0dda09fc6a34331909e3362058c4d50161080e4d9851082e710d40b941bb924e13620d6c75b0f3d05ce222879e82c7138451481ba8263045c215412b9b46367c1c740df9b520e643f0409f8016368c21a408399b2185c0e9404791c21532018cb390e3a135404f887b07122ce40238083013e21ec59889a7157a2b045628bfd0e3a14a446f8031167213b404f403182c6037c59c837906ee135405780a910ee06b43e0803081bf17ec06584d5025601ec06f813082c7032c26a865d015a04ac03d80df026304c41e5409f966a2b043cc892681072cd40418ac1124e1362041c19316721354562871d10f6075c43a85010cae080a023c04713562b141314047808e2cc456281d711c1011e5988b3517c60f945988ac1166a027c43d835914f62b1459c86010c1e184c0b18be301a605dc4d38657157a1c741878047090a249c3d486b10fae020c1d8857506622242041c2670766150a023c9a70cae027c307830f16622b0459a887b06b229ec59c86810d0a18043098ac50eba046c069817702c61c740b9856d028e03f407d803d006e056c041854f008d05ce1e38331098a05cc1e287c104ce1ac439143e58e061efa1d8c5510a62229a198ca7b007a00dc53881570622020c0ad409f8e3a269c0b18b31166a26ac5628ac1013d046e170860c813f1f3c5f181770cae2ce437b8a9309b2046c280809f01a6166415f409f8662169425483b1061e17c43e382e10bae))))) (q (q (q (ReplayFast.packedGroup 6 0x13bc26a80cb049a175432b8191080a072c46881b70696013c06381e102ce1192079cf83035210640de8eef030203cc2268eb1198a11540ef87cf1da61b347738e670e0a025c75d815e8083002459c81c3166e12cc1f780a9106a010447081ab0e7e177c08d81d70bae0da434d857308d5070e054804115c2002459c86830d0e20d447081ab0b16167409387510f2a10ec07781d710122cd449382f3029b13fc0fa878f0f221f9a020c009015221ec41a814d16720d8c26a80cb008209b4126871d166e2b840d4414d9baa351c0da8cd9022e06b41e580df0eb639742158b39019600245d984d504da3ac416d80a9166e2b8459a838d049a3bbc30b887b1f063cf40d588351d8e0a742d98e730f66077c76984510352106425580f301de33141b586cd1cce025c0a68ebb0e0a3b3c0de81fb1dc60b5438d8f2d06ce039c1798104837b205441741a983561cfc27785b90e6623440c987590d41069e2818b3881e705c407941a1998a16ba0c0cb39019608fa054cb3b0302002405485010cae04ba0c0c00916761a2459c416d89be21a20afc84b0e35053e37b8804829b3b1c2528ed30243191c29840f78182030c3a640b18036006400980cb118502a62028b3881132a4c2a4402f815a13541d3400980122ce4360802e80d305c459d86310ef202c433e4041896e0102017c02f119a002459d84f10cae1cc459c8405005e29e459a8927117a20a426a82cd08d2179c0c984630be2088c0ad402f805e20a4429403b8326088c0ad402f9a8e06d466281e90796037c6d48399078a10e40048b3b0cae39cc59a8f851eb23b1c0178e5d071a110c224803b1e5a13c414e8069055201540de882b1cce190473e88871dde1442034ce731b520e646a381b5078a10e466281e90796037c0178e5d08862cd41c684491d620b6c01d829d1e5a002459d8b39080a3e147ac8dd50eb61ecc0ef8eef0c1e221c73e8e6700af01543bc403b966a249c2a48a92805f2ce441480cb00122cec2028657096e010c39884f10b7e0d6c05488e102360d0c02b8069098a18b40b6803b02b6068423d814f005e053434285230a6618a4117802b011102a61ad85bf096e20a4065875f02be056c42085f10c5a082c05440b184ba0692057ce73166a20ac2d34081880a102425a404182422ce2018cb39019619e2012c0cb095d0026040877f106a020400488bf0c19002600480310cca2ce40128013003202c2012c031166a249c3eb80af106a020408d800901ee0604358802500820c8c0ad803d1121060659a8927106a020408d8031015e03dc0d381a900122ce42598665030e060427085750ac2135c1094181966a0e7c54940af8cca061c057889f0d6213841cf40f7863e175a045c4e50ae9020600480310cca2ce41f782b50e310026004877f0012020459c871d166a00c43328719124e29e407b833e810300243bf8031166a002459b842f113e22f441a80ad14f2249c2f38b390be211a42574009966e070c59c84d5006202b4332808b00121c744d5845b068223845708b35106a049c32783af0f521e4449386ed07b100260188b39019613540568ae1024e020c3858347030202040d480088103093c040821683872ce426a8031015a0bac59b86650196062c38e82b500f5062e06582eb081e02b426a86750cca061c21780d5113e145413386b3095e17842de81a5057a1a32093ca37146a0a32075c73102b500c639e803101d628dc51a874c81d72cd40dd4083880a10241dc4009966a2ce457088e1011620d426a89270106183440480ef075e1a6c3c887870f2a1ea427e800915e61bb4147835d07b2062c1a0848081072cd44938ae111c2022c41a860d0236202407783af063e1a6c3c887870bae1e543d484fd06b22974004873115e61bb4147857f06ba0f640c5871d07a100c60188b3504bd00c60188b3705ee3b1c73983991b5233141d983c50872020c66c84730796037c0f58e5d08862cd41c684491d660b6c22686171a8e0dac6d985910f66077c7698ee71baa1b347338e7d110e070c10781fb1e7a3d6414e846d01d63cb435d8f431ea20dcc14d818f05620db42f98f311dde0b52075cb35124e21ba018c8351baa09fc59a81eb071a39cc1cc8da9198a0ecc1e284390106336423983cb01be397422184490eb61ecc32082071672185c7ac8ec71a8e0dac2d086cd1e5a399c14e8e7d110e03540188eef01d5035606584d5049a2b8441a85b9085e0354187804f024d081e41a827f166a07ac1c68e73073236a466283b3078a10e40418cd908e60f2c06f8e5d088611246ea875b0f661904103829d1e5a2ce406584d5049a185c7ac8ec71a8e0dac3668e671cfa221c77785111f06101432b84f106722a4c16c81710052078a103cb350b4107ae41a84c704fd049e105812682bf088c09a85b6824f17c40ad410f8c661e2a077c8b7104902c61f784d503d502be19b856b0ab5022e045878f079d01a61ad84b7008616fc3ee80cf00d1022e0af8b3909aa022c38e8307106a02c406584b30e6e02bc456810f01dd02be09380af040e2adc2b8420794ba1fda077c0ef033a29743fb415f81162ce426a8307106a02c40af8b37135a064c0eb80ef033a0e7c3fb415f824e02bc3e387f714ba2adc2b840eb9f061442045c08b117a0c1c41a84691672135406c80eb02be22f418380d9106a) (ReplayFast.packedGroup 6 0x1e6213fc0251b6509e646f850c84db0bdc40342699a8e00946ca804681cb176c072416d8baa1a1c32f816c84bb1b4413b42518b7614f42a180850af2056a127c6050b76233a122c5b1094508fe159828284733b3c24a809c845f20fc46f86d2845300b40ed41d191ce23640e841c78c7e071a111cd950bb2205411185ea840f36541018d9d1ab2351c0f6820684470ba438b8002842f249c04442138c92256a107c35b02ad082e54986fc83d73d440f54047840e082c30e8625008d082e2e0820683f71f140fd42079b5236cc396834908f1080e1d984f683eb2cec57d81f483f73d447988f3f03d5022e045815683eb269c1db41eb83161d820f0ceb10091065653c89b7137206520efc4d50499076666c8617008d074e079818e83973d641b941c39ea20e020dec9270b2d06de2df8600835b177446441a98bba06a20d2c0f303b105a67988168834739cc59a84490719053672e814c832f358c3b6418b8d7611c20b4c6bb1e89059e76a8ee882bf3b4c22841279da63ba2090c3c50871046e1e284348017002c21a41059f06121a07bcf83085103ce7c1842681df3e1424340eb9f0a10a2073cf85084d039633180e681bf20a4077402f801e00ba06cc3ad166103563958b3681931a1417240a987fe2cea014c5b30051027e04f8b30812f17ec598408184522cc2023c025071500ee27a8168804f030c072402583d20daa004c009004a00ec59d8047004a00ec0138008808f1a6c41a80f707ce217413c4027967620d41da885f0c19009659c800900761c0459b84b316762bec0658047106a057c2fd802507fa0fdc1fd841f0e1a18b42708081004e16cc11488d28103138459a8b37106a057c04088df15260eec01482e1093e234a012c03b167200243808b37096614a4004803b0e022cd459c8b37008e057c04b84e1152600a41918024812f2cec59a8927001203cc41a83b50cda2b6c56a80ef073e041413a87f7142e277c1ec4047801200ec0238b3b15f620d43a488e110fa2cec41a885510a20ed434d83e6808f2cd41c68e731672002401d8701166e12cc1f785291eb2057c14e8f3d19b204c430b8eb31f063bbc7968dd50bf6025c6a383cb035a06dc06f844901521b3416d80af08a6011c75d409782ce17ea023c0971cce131c72e403b808e2ce401d811b0012032436040c79a8e07a42488cc480af230453a86fa808f00ec02388e11052226a023cb3901aa011c6ea8829007623341d681ad018e39741e580df0eb610ac0af84050012046c06480571cce141c3558f850d123d6414e8eef1e5a2cd406c8b3901aa00ec004811b019213fc342865709e2064425982a905b20bfc125826509c603f40ab8147078d036604b838d0f25035601d811b03462ce427880090dc22cd450e88e1105212c40cb86f915f61d9437985130a1e0942064c1270971031e01d88cd098d023e49381bd02c10096056889f004901a61228633050d00ee59c803b09e219640c38515032201a4342808e80d300ec59c8009018e046c03489a70315031e01d84f104d1023e06584d5015a227c3db84af112e0692034cb35124e13c40658a790bce031c064403b8076397459c80d91baa336430b80eb1a8e059c0db86cd1cce36a409883c5073210e40f783cb01be1d6c21586891eb2057c14e80cb02363bbc7968009166a39cc493838d0f66190404b812109aa093432b873109860b640b880690c1e3e144d38ae101aa0bf444285050e7617ba034c2d9177a057c27880cb0966024c04786a500d106de1b581b6811f024c0af881f096618cc0b882d909e2032c00484b90c260204363846f011e234c07e82c9058616ec09c860481d72ce4166819314f213c40658b35124e179c26a824d0cae17c411180ea81b32ce42028b3901960364278811b0012135432b873105b21b842cf89a704ba03540d28884810320a4040800881b329e445e84f11672032c1a885e701b106f6116851a81b3135412686e10cae17c406c822311a100ee01d84c6836f331439e403b966a29e427889270bce2ce406584d5049a195c2f882cd0e6200ea08dc73d10522ce408d868902be13c459a8b370c6212cc06588df15260eec01482e108de234a08dcb39166e12cc20d40818102046a0d4c1d31119069e16d844e82bf057c59a89270111059e6a3811703d2237c66c854d1989009e0d582eb004d057e59c800902be1a242bb415f9672057c0048829108e22920afc181166d053673380971d75046e34982030339041649384fd055d03ce47185f6815336a41cc8550810322fc3a587f30f95010659c837705bd002659c800909de010400486650d6a020405480cb0efe031a073c2ed10850206004804110e6020459c40c785d6103a04dc4ef0cca0cdc2b58564810306ac25382428093397459a8e73071a0122020c0410f9202a2020c041001202040d581a681032ce40408b3700820602048c15b066e0242040c0a9106a02040208ae1024e12643ca87a911c200240d585d509de16cc59a843b01de075c40482f3039e05b40a6408181522b840208835166a031c0408a290f522bcc57c809b0956039c08280ef04e9031e0048b35071a37541cc8da91a8e06d41e284391cba07bc66c81170796037c3ad842b015220d40208ae11ce61ecc32084d50196093430b8f3d03563b1c796829d0b6603cc2d981ab0e7e)) (q (ReplayFast.packedGroup 6 0x2fb433386df03ae22e43b5829f01a60bcc5468a7d07ea12d4546818d09562ce427781cf0ade092408681231002047454688010f82099c26a8108823b0c1c37b87c10c76099c26a85290ba20e4c223815b025a22743c5410d89de1b2438f87c1029e077a013c05b1662237c5f6811d0dbe075c46388b905e6009c086836f0ec61a7a086cb310dbe237c0eb80d3167207dc086892702a104760038bed096a04720fbcb31118a0b8446f8667064e24140f981f702f6077c2fe808e83ef13bc19984a30b0e249c30585630faa0cdc0bb41f3833e0912086c4ef118a0b842d884b7033e091418e838702b61b2c3a2878a804f034c59c800717da10f45408909004e13541028725021a185410941dd8b66151a08ec2d91672016c59888df17da199c27781710b66073c36980cb023a351c0da8bed1662237c3698cc503d20f2c08d8b390196075c02d85b302e213bc14e8f2d071a3bbc6ea800715f63b1c79e8327120a128c29e879d0036176404687fb1d62216c3d78e5d03de07740d58d5903da39cc0d182c310d61d6c22a80490a561c143e281eb0b961a74767869b04ed07760bd85b302e20b6446f81e303ba011454989270d3629543af89530c3e08b208ec11d16720e6c147411d83c604742ea81f30fea07dc3648843106d04765f68b3111be0b6428f817100b616cc0ee8045052e2a4c52a862b023a1fec2f4822c8533134c0a3428f967216942d184d5071109de04e81f10bd909a631f853e83e3185c0f88cd9008e0754125c0091ab1092619b830f0ad60daa0bbc4ef0c0e1c7c2fc40b38086132c18b405b9dde2ce40408cc5076602cc6ca80cd16622fb446f83bb05c2075c0698a931baa001c57d8ec70376097c160892704b62adc556869b1a8e3cb466c87b103d2185c02d826907e205cc758875b04b2051472e854f05aa115411c8705071639ca0a2c65d0f5d02ce5988bed11be0eec17081d701a602046628a931baa001c57d8af915e6199c004885d012e202406f885f03760b04493825b1ab2351c1798ab70d363cb4535833f19b2027c147861716723bbc01284d500b61d6c0598b370d160f8412c89f907c607520a1ccc508223362084c5830b0a0ea202dc4d507de11bc02d40b380120e647638b371d620f7c1ae89fb02860cb414c894b08ba39740568da906d1001e00389271669020e4138b30800f001c0658b38800f001c1608b34800f001c59b83f3166a2ae433384d90b9a092c12488670105001e00383f3166a2ae433384d90b9a092c12482a681070c6c3d54007966a2ae40dd8b3111be16cc59c887b166a2abc55e8bed0cce0a2c1d283bb05c2001c50488c1028a003433581710c9a092423f810906fe2a4c1d34007955e2ae459c8083079206442d9887b16622af45f6866702ee001c45b800d0ff619ac0b887bb0492233c37884650166210a0bbcab9166a0bcc1d68b39155e2ae4041887b04ee0a2c2a28abd17da13541f484bd02ee19344ab43ad952629a21d3c61f03b505de4a4832d1662237c0eb861502ee1d1c2548857001b18cc006427789aa09da1d2cb3111be2cd45f684fb0dbe128445c87e305e61462111cec70d3a16d411187ec80130024598423d807a08f427c431785b2010c18b439d819611bc1918631016222a206cc43301b233621c7c8290db10bf63828287850e0e2a092c4d9146a19fa036c043019612dc16c81250c66142445781db063a01b42a142df90d60b7a077c1a7100e1154382846d0f8a03bc17e80e7031d0e2e2f6812683b333140ec4195832a19da02dc3710052016a1c0ce730f663ac42f680af0316115411c8705024d06160b881da82232a4c0ce811104cd016e191805b0a4a06143d1428d95260a3408a41a590d606921b6c13306d90dce2b688d486d3185c66c8d5906921cb42a782d508aa0da411ccf3d053a0412093cec71d62049c11c436d866613bc30388890abd0dae31d81b88007176400183250e22005437781b910321f0430343698e0a14ac09385d9102a3b3c11a841d03a50d9e199881c86b316cc0b885ff0af90d461508b34869704d409988ba84ff080c6ac86a304fd0d2666c84331ab216bc13fc27f0c4a20f2164cec705ee212a0b3c8070e9e059a0b4c16905910d1e04e849486871cb43ba82ec83871d4c0e1400b838a002a19fc1ad07b90ce618f83dc85db10042e0858f07c9072e2e58705013211540e542df8a560b7a172ce73166a218c17241a588aa069216fc4550e0a0412164c2ed053a07aa0e9c06f0845062e164878905b504163e2818b020a0bf40e941a58a5611b438281050f8a0692113c2270ff1069617e81a483973d3c24181cb05bd0b9626d838c856b0ad41c642df85ca0b7c0c740479b2a011a0d6c3b3035a080a18fc43302621efa0e5cf53039503de7a880f681d73d4407542fd9ea2072a176cf31092d0bae734850685cb3d641ce40ef9eb203ba082cf5902090b7e7ac842482bf19040af42db8896057a16ac2db02bd0b36320844c8593112c2274025804a0e3a161c86d071d0ad64438ebc808f0ad402342bd911e2cc2141c2b50505037e06f8b308193178406442b583520e92159c20103450ac60b981a2829736540a586730fa50abe2858b3a835306a410142a9803200540be873485371e9c0dd402f805e1354056868e851b1bd429642879d8e0bdc29542838bba) (q (ReplayFast.packedGroup 6 0xccc0ad86430c7218f42a0823300ca05141be863504ce029c0e0409195b229dc46383c280e30c4c19a40698c7e19f201ac107166e08141148633006a2acc56084e1166a249c59c80cb15260a8401480710b860b640b8842d010a01a411484e1020e2cdc59a8a93005210b45598ac1124e282c04840698286171403441079672032c04984b3006a08a451484e105b205c408386a500d1048659b8eb10316059c24781ca806b18cc115803505b208a40b880590c32023459c827b00c20a8c02e817b15722b0c2708b35124e2cc404088df1526088c090822709d600a4116842d0f4900d659a8b3902f608a455c8ac3124e2cc400488df1526067c11184050cae028c26a8393060e00d4155407986160b7403980790c5a175a10fc2d90ada05bc10f830b00e6082431685aa845708a4270822b0ada170c1028b35124e0a82115c2050452138459a8927045615ac2e182a08463195c398422b82b608141148ab315822cd459c808102e2032c0a183270efa096a114c205166a06ea09ec0850279089e02e87c2833f2cc434d819e8447032c59c4213807a2242104c00d05fe055a0ffcadd14521ea20fec57500ce07f40ff86ae830700240c1800d06fd0816319887b1672101411584ed09aa0e2201acb3507ae1ef401a41fb8d3a0e5411141f785b20d620f8cb31107e237c0eb419f95860e120a7c19f029d07ae06582190fd107861488b3a8367100c18641af826a1ab20a7c03f0e42053a05cc0bb01720b9a050c0a1066506a61708508833b05c413e418d835e03443084179833214fa016c0d1005905de06586a482d716cc0b887830af9058666c86170351057e59a838d1ce6397476387b3059a057c17b81e082a30dc42e1414f8b62091a09cc5170761049e50584ea82431ef444a887e823b2a5c57f825682132cec00383c0803f22440b8801f09ca173a003c0071669041e00d801d002e18fc3674101819a0fc43f087b51191038e27984d081af012416f404b9e5a1ecc763804a81a716041f14091865a18bc3bd876f020e0672047cb37063205e2026c4ef05520c3c026407f827212fc081407585d216043e8822d0dc6202c11d40638b6a0b24293405b86ee1afa026c02d02b5012e2f684db05b6115417e8238805b0de40d9804a800f2cc446f8bed000e075a013c1e90a3a20f46ca824b03d90056090811b07323654066400780ea016c016800705b2006400a858d0b3216940314007810233141d980d300b62ce457d802d0e1236a416c8363071a39747398eef1baa001c7638f3d17da199c1608f2d053a13bc0b885b3009a2cdc75880751a8e07a41e5872302361d6c15987b30092057c22a8a930b4a19ec40b80270a5626ac38287c503d6172c34e8ecf013a17b403f800911a2365433983d480ff36a46ea8353040e0e6430b83490e5901d602d8b39005a2ecc08e404d9672073c277809309660814138829901f900b659888df17da075c59c805b01a600b4139828b097a01345f681231662237c57c8af304d629e445c87e305f501360168075166e034c026803d0382009a026c02d00b62ce40ee839b09aa0e22016cb3101a6237c5f6808f02121b4c59c848900b6049c16c82c102e200b414786b8805b199c57d805b16721214244807f0b6605c416c84ef009a038c0ee81db0b2600b4048407f85b216cc0b88b3111be01fc0468101029e01142598b37096e12f40bd879706822a4c49380d7041205843de861f044e1bdc0ef414f8b46078a084cb3902120fbc4454109811e034c0848b3680ff056c03f84a282830b6401e82290ca904260b882d91672016c20c8529004e0e6c35c408f9662034c02d82c11672237c130808f16621d8c3b2869e811f13541028b37029e016c59880d3167213541028b3717da048c36f88b905e61a1c0e78af9097a12dc2568a93124e1a9c2c5810914f2054428c8ab7155a28dc51a8013064e24143ea861507060f7c0a0856f0bfa0fd41d0808e829f10640138135007a19520a1c135007a0b6434a8655097a196a093c2c10032005402d8269166e009c333805b09de049c0338019002a0ccc2ae863b04d22cdc15485b302d60b6400e8b391662237c5f681b90776032c3ec81c10b260c12093c05b003200541348b371662237c5f681270246053c598801d0032005402d88df17da199c0bb804300b6005400c853f0c720ccc59c81cf02d60b642ab8143062a0fb20bbc1770fb21b7a0a7c027156e1b7c0eb84a111721f8c3ef82f30a32204c078412780b6005400c853f0c7209a459b8b39039e13bc333814f00ca08c430183ed024e009a0a7c05b02d616cc16c8b3903c60e6c1474143967212dc59888df04c20e8a093cb390e3a032c1e441239662231c36f410995261a9c55b8108823b016c3688b31105a060459b84fb11be2fb453c826b11720bcc3f1851881bf080c0a18432804f0e347778b3900b62cc446f8dd5000e2bec7638f3d15f22bcc5f680270956282c5048a07198a1c9c1d981091a8e0b640f483cb02360474796829d01961354294810d040a101c201839b124e14fc75887ab0a3e07740eb87fb02ca39740228e730d3629546d4872303de11243d881f10a321d6c20685ed015e0bcc16d809d024e037c22a8ecf0e0a088c0fd411d800e2fb425a410d811a04cc07e410995f2009c5038af31412016c59888df000e) (ReplayFast.packedGroup 6 0x1ec4938b3480f717746ea80091b2a351c59c806d000e0d340e080a704c6336408b80d505da131c72e81b5019a046c0f783f10eb610ac065809506663bbc270807b02e23cb4153819900c609442a185e70b7a031a06ac7b10101031e2ee80091b2a0bb415385f111a21354325865f08b2220a04ac2130e2a29ec59a8927054101ee59c82d9012612cc03d80cb0d4901ee0368b310522001c1a6807b012a29ec59a89270541025659c8b31052201b4003834d09c218fc3c580950f4502fe4db89c1076d027e4dc89c5076d0256003834d014e0704131875e80f71384004809305b218fc0368b3902e206ac2d9871503ba09a452a8a5b0a7a01740658327024e11fa036cb391662002416c8171166e004404985f50c7e12cc07b81ab0b661c5427781dd04d209ec205853d00ba018400383270546107c19d80cb0382295452d849d08fe1e0434c406394f6170c109833280af06ac0fb40419d8e2cd410882b51d9e018a012c041004a1eb40c08b371662009402b87b90e1e001a02bcb3103022cdc0368041004a16542d18b35124e015c0c08b370e3a050c0cf852916722de424284ab00f60442036c70f000d015e0c08b3703f22cc436b89db01aa279c4f286ff04de10c201fc1650fd6003c3d5402580122cd45988a93124e0e7c01288e50daa1c0c3b187650226056408f87910c1100960048d59166a097c6a3873d198a249c5498a6114d6085c7968181012a0f747588dd5071a39cc66c809f0c2e0094224875b00ae02fc79e8b391dde3b1c14e806d03aa228c4508817007e035a036c009166a085c02b89271526298453580bf1dde2ce46ea825f1a8e185c39e8cc51ab202541ee8cd9004a1d6c1c68e73013e112402580651cb9015e6ea8009166a097c6a386170e7a33146ac8181166e02541ee8cd9004a1d6c1c68e73013e1124549892706e2085c7588b391dde031c1ca805700822ce45de8b351526249c1b8825280af36a41cc827f0e5a3cf40578057013a17b40368e5c818f2ce426a80cb00822ef459a8b311526085c014892706e2060459b88df10520e3c170828f021e02e4216885f10ba099410c8713024e056c29a8354812b00246ac81ad063e331466c8289018d01060208b3909e2092202bcf2d053a03ba020cb310012010459a8927152606047588dd5071a3564739865105ae1364075823901b229846a380a7198a0f745358b39024a336404f8617089200943ad80bf00ae00fc02440579d8e37540048d59166203641ee8617004a1d6c59c80cb053a3bbc5358f2d1e7a194459b80571d62060c0d28e5d03a212dc4a5894d02ea0eec07c80950465060e14e8f2d1e7a3b1c02581a503aa176440a8234817f2cc4328875703022cdc0fc8057166a2a4c37f8273055e09d405f81bf01aa10c2020c1831672032c15f83790082101443c82768307060459b81830dfe1c740a1819f0f7214a459c84d516f20e2412e84ab16f213540c08b37166a16642d2807b022300245988a9303f2237c04b838f02120b8452a88b302221bd41b0856d0ad61ff40bd823d02b504462708111167501ee0048a93166206240e18773051a1994056819300f5070e5988651000e09e20c1c181166e2cc40fc8651076e001a0c0c181166a2a4c49381ed166a060c5988239152600a432881c30da60eec44d82e1167212cc237863f11a507b62ce837083872cc446f4183966a060c59884f1042e096c53d8b3910520e3c42982e10739060e59c8689030105562e98b3882a73acc59b82f7034d054623680990472039c09ecf2d0385023e0f683310aa9004659c8011042e2cd2008c13d166e2cc4008838f05c21cf4278839d14f6096c59a4011827a2cdc1fc8011001a17d4047840b02ae138c42940d99662194406c413d827a2cdc59c84b316620a4431f809302a2138446f86d3019603fc1a584cf14f60d420a8c1bb166904f626782a4817318cc5498371027a054453040698c7e178c07e805d00d1020e0aa81530105017e09a836c803b007402f40b7816e02d405c40f78d12060a02bca0900ad03ae14d8b3a81b3002406c40e781ce03ac07b42a787022cda092c12516750a36004828d167508260048208845f1a241178b3a823b238c08e42838506011a0c6c3790319016e201805a806b194c01a878481eb03d450582ad02b1063e4938a7914c103ce00380f2808f3564351804681cf039c0c740f384560ef2073c0f3006a039a01fc03f167502460488b3a83ff07fc59d416382c62cea0f8c1f11675001e0038b3a81df00d407742a58fae2cea0cac195167503ae01a80ea853f00d415240a9806a02a2129c03504a50a6601a82f48103020459d429191562cea147c0350ef10a2e1ab8b3a84fb00d44524277806a0ae2139c6db167509ae34f8b3a84cf13ec59d411982322cea130c0350d81095e01a82d08497226459d4249806a1b82123c743167508ee4118b3a84730b0459d42338f362cea115c69b167508a633b8b3a844f19a459d42238d262cea097c035025d081601a841283970c0c59d41c1946a2cea0dbcad31675067e4d68b3a828b212459d414393562cea083ca291675029e51b8b3a80db16fc0b8806c80cb249c549825f04b60dc40328a7b02e201b2032cb3b007f12dc4938a9303760b5c1718a6106e229ec16c804302e20f4c0ed81630196142401f88af036e)))) (q (q (ReplayFast.packedGroup 6 0x30c07180d5166a29e40088b3101060034048408380da063c4938a89151e2564041897f168d02a6598806d02c2331446286de80b302a4598810100b102a659b8b3100da001c05480c3814e0222054cb3100da02a4061826281532cdc0588b3101e602a2080cb3909660fbc294402d805a2ce206fc20d01bd00b60168242802f006c00b831d04890166006805880af003402b40bf801a02fa04fc00d013d029e00680a681fb00340e040fb801a07fa07cc00d02a103ce00680f281ef00340b140f5801a08e2077c00d04d503ae00681f0800f003400340e9801a0b7a071c00d0329012e006804a81bf00340b440d9801a041206bc00d03e90206006808081ab003412040d3801a0a2a068c00d04cd03260068118817b003412540bb801a091a05cc00d047502d6006822a8163003411440a9801a089a051c00d0445025600683b6811300341a6407f801a072a03ec00d03c101e600688b280ef00340db4071801a067a036c00d04a9019e006814480ab003437f404f876e00360068b38806b062c0a9401f806a03a400f4035998a33646ac8375029614ba001c5fd064a000c54b86fc8063059c1368b36803b0a0c2f68346801b003459a827d003a0222015ce73013a17b416c854b1cb900764938b34801b003413e8b3504bd003600e840b166209f414e84f11e7a00943198f2d04c236a459a800d1d6236547398eef1baa351c02a800905b205c40c881b51ab2033454988df006a249c0eb88590052023c1c680650172043c0cb8e5d020211dc158804e803b13c43198657040900166a381b51ab2080c4648433000a3312006c4f105b2024c259817704ae007400680930c6e09f400884b30cae0a6443c833d006201dc01580670439007613e8a7904b50036598827d0032007401284f101a2024c31b83f909660b6401b881f0d4a06440b8807f0206094420a81370019007600e827d0022242453880d1124e12cc01b83290aa6206c3b886e6803b09f4598801d038e022449a893311be1ba444d84d507b50076598835f06ca0a7c13e849b004a21e40498637003212cc17880930c6e12cc00e40639ab20c7c3d080de808716c45b3808d02e2010c38a81ab1162056c18e807d072d018600482d6809f1d6c027405980220954003822704560d3200cc025011a0b6400c805902e20184162863300ba004c00d841500c62ce420280a910b21a5c04a4063811a16a200cc2550032001c59c80630196028c09987670326077c26a812d060e2cd454987fd00b200a42d68cd91ab20ce421987231b5204c400a8eef1e5a05ec6ea86d307761d6c05882e10fb20804758854b1a8e3974493825b045a10ac72e8cc502660044003834d09c219cc046875d06d2049c0228ec712ae13740fa40638022001c1a6822b044d006600c8b35124e049405381ba8033006426a8b38803304cc0528b3502f6006c00c808d05b20adc09f8b3903d6032c33a80b70726064c1778a93060e1b4c3fc81150eba00dc05580fd0f82139425d8927045a172410a406184f62e6c1424059842e2cd202bc011020e1c1c084405189b6062a027c5ed013a02bc077402785aa1e240d3400d8c0a003200fcd5906ea034c210400d8c8a04ba004c05709e218cc03684c700f6007c0318027001206240be856d02de0b2c1938051166900260368b390012015c03d8b31004e131c50584f10c66007c031800d05b205c40278b350012131c59c8057044201b40138a0b09e218cc00f8063001a2cc416c8171124e016426281e50c5a00a400082ad0dd21ce406586d30326195c20783c6809f2cd44938059098a01842dd8927141618cc0b88001005203d4156883b057a032c369819300e20324493819109e2013c3488135025226142668959064e0be2038c07102b5018631682310bad014650589270d861aa414b80e90e5e1d043bb821a804f1254004805709e2131c319801f00c601b403d83951e7a2ce41308da9032203dc72e8d951a8e06d4066811b1baa07bc14e8f2d0bba33140f4802707e21d6c2158eef00c2031c7588051017602d405e82c70e5a153c077809d0bda39d412d405180ae007c03080d500c2014400f8b3900ae0644004800d09e218cc16c8171002e084c01e85bb0196033c322812f00f215a404a40d58462056a067c4ad029203ea063c2d902e2024c25980cb00d101860048057001a13c43198657043d016601e836708fd014602b84051671007e00482d902e2015c319808d04f60144030807b1672098417f84f100da2cc432b84050152007c0678493067a119a00fc40500120b640b88633011a09ec03082c50026006c16780590816105402e800d098e049c0ef88e10f9a1f0428a8b350c0a249c25684c9079a040c1f58985008a182c00f40958d0a0644127407b8012015c3198b3905b205c432b8405015201ec046805d04f60184028846108be124c242833d020600dc104407b80122ce402b8657001a101459a8927051e102c2788633043e08c401a80a903222cc416c80630bae056c03c862d042600f40a380cb0bce0cf407181fd09162384369865480af2cc412a8b3900da131c16c8171000e0d3427081c1014e025413180cb00f606ac2d9843703ba073c52a8a5b0fea078c02282250a322cd40ef84d502da261402b84a30c4619bc313407b967201b4003834d0382029c13180cb03be) (ReplayFast.packedGroup 6 0x60198b31003e2cd47778e7300020a7479e801900723ac46ea80551e5a01846ac8005038a0fc4158875b001a39741c682d70f6600446a385ed00822cc400f8dd50e5a01b4015885303b1003659c8b35166200cc0008a930052005401c805504b606ec00680650256282c5358a7509c2235c03e87290da60b4c069400796622cd4549802902e2006411a80f70375000659a800916722cc4016801302ca16cc0b882d9152602ac00d8037166a2ce401980250012006c3848665019613bc2d982d900020d6c02d8035067a29e44938867064e1da437280a702b600c40118661000e0a5201bc4e902ae063401b830703ce203c3fe88de80632cc447280310271006e0048b390e12199406580ab02ca13bc2d9817105b2073c3d58035067a100c3b483c902b600f433d801b0b46166c11b846509a61482009c13316622cd40bd8013005a00ec0298441087e11f423a8a930086287437b88e5124e042a021cb39001213bc0e780b7019619841f680a10abd00ee00482b7014a0312016cb390012073c0ae84ef030e175405580e50136199406588730d6e1b24045802d0882115c0a3804d06560312002cb31000a2cd201cc025004d00160318004806700940138b36803b00c4077401780122cd459c8b31105a16742d18595096e14a420180cb1526199405580f5002e00ec00e87ab06e6017c01c80330d4e056c32a80a303521baa020c2bb0011007e6ca8024800f2ce4004804102b62cc40e784ef000e01b400f80cb02e200f40cc80cf0a8608fc29040418012004c0468280806b06cc59c403180ce14ea015c0f301d5009e0ce8008803b0024055820e8023004426d8051013a1154018870501b1005607080dd01fa0732006c0c101b602f2004c081002a2cd407a8d59001a002200dc2d90b66061200acb39002a2cdc00e80cb02a90056598806d000e03ec0038b3100da022459c800d004a007427080cb00363ac400a401f800e2cc403680fa803705c42d982d90966024c31f8271028203fc035816b00ba056a00ac01d09de00940b885b305b22ce4065801b166203ac00a806d000e02d4044401b966e12cc191809300d100565988b3900da032c006800901d6237c00e84ef039e05c42d982d9000e009c00a869508de00f40a0867b069e021c59b862103b612ac2748089046e030c025832700e6010459a804f0372190c3e0857d0a421bc432f8558802b3cb45988eef1baa00346a381b5198a07a41e587230eb6009400482071b52007c1758015040209640578b39003a01b406580271cba01bc01a845503a600c4382861719b213bc0b885b31b2a001c01584b3166e011419389050176128c06b801b0bb219cc763885b1d9e072434e8042808b001c598806d1672003400e80cb005612cc59b80890186009c25580eb05b2010402786430a7e1d740228a5b14aa2542025c05b1671010e24680de808302c407880ed14aa2542015c2d9021a14fc3218419009d009e16c84b7068a02cc0f9401d800e2cc4036801d012a190c0128d95198a36a402b800d00120044061808901fa098c30b8cd9072237546a381b503d20f2c391875b002a080410382591672032c270829d02e23cf479682d91dde2cd47398a93105600a406483110a86021424a80c704321f6c758854b00560b9410888630241007e6ca8cc50c2e33641c8801e803b2cc402b800d001237546a381b5198a07a41e587230eb636a400a8201004a081c12c80111dde2ce402a8b351ce601941c68e5d0095003659a8027003a020c0068b3700b22cc40368dd51b52025c0548d950a3a1cb41a180410b020ba40038b3100da2ce404480b90fc61f942e3822d124e0d8c28c40419ab2237c36981a0804f0074041800d166e01646ea8da9012e02a46ca851d0e5a0d0c5988b35004e2cc459c80cb045e0b6438a87d100ea04ec2a581bc804f2ce46ac822f0341007659a8097001a2cdc0038b3100da016466c86171d62020c6ca80431baa04c406680630e461d6c04c809f1cba022402088df0da63314038804f00ee35640d080b911723cb4777817304b2153c0138455024617f479e8a79053a01e40068eb10a9e016430b8cd91baa00c400e8e7280f31c1407c820b14b60c9434e8e73003a3b3c76387e3023a1792020cda900b233640068083008637540988d95019a2cc403187230eb605cc12c8099166e027c0958cc51ab2068414e80411e7a3cb47778b371d6239742a7802708aa185c6ea80551d8e39cc143801d0e0a3b3c0fd80f88083185c1c88f3d12521b747968eef1d6239742a7802708aa01b409188df000e02e402788b914f201dc28c8275130625f4001811d0d7a3b1c210852b00de0104382809080e301c403c409f9672032c0368007096e1ee44168751045e0b6402784e10c86053a04cc00d166e2cc4036800701f5010e04181710b660b643628b31001a2cdc02c8cd9026236540668eb11672032c777806d1baa001c79e829d09de03ec06180a901123cb439182b101fa1d6c1d580af004e0e3422a809900861eba04cc0fb1ce62ce40658eef1cba06f42f6809d00621c1404884d5049a0dec0bc819a812311b404c80e701f604f2041c2d7166900365988b39019601b400384b3001a2ce40658154801b004402b80c30112138407e83ab0c7e003419081af0e421d52006cb31000e01b4008809f017e)) (q (ReplayFast.packedGroup 3 0x29400784d50d1d002e5988b3515260054036830104c500160018d471baa00143ad40039662007c6ac81c50006375403184448007375459a8a930006005c14940039dde2cd4012801f1ab2002c3cf81a3053a3cf40008f2d02be11540068033166a2cc400082d701a23b1c0018025004d000e75880490a56000a006c70501f200340088b3516622a4c35380fd09ce1bdc47280b500fa0cbc3ec88b48023336430b804701023312006ceef004a0004763800d00662cd459880d105ae000a006c69d1d9e05340138eb080072cc459a803311be000a002c01f166235640da80cd07e2080c18f8197198a336404781b100fd) (q (ReplayFast.packedGroup 2 0x2ac79e829d0006351c002800b19b2135405684330aaa37541588007167200cc59a8b310012002c001817105b213540108a93102a0dec40b832b0dde05fc18488df0ff9001e01f80251dde009c75880011d8e3cb40748025003e009c7588049015e001c176400b8016002459c8003000202ac0b2801b0f56) (ReplayFast.packedGroup 1 0x459a80f48003001459c800916622cd4001815d000202ac03d802f11ca139c00e4005966a0184001c01f00122ce46ac81c50002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000840040020000080840000000000000000a00080400004202000a0000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000840040020000080840000000000000000a00080400004202000a0000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000840040020000080840000000000000000a00080400004202000a0000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 31, 45, 53, 58, 78, 87, 101, 103, 170, 175, 183, 205, 218, 230, 235, 250] 0x4000840040020000080840000000000000000a00080400004202000a0000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 39 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
    exact (j6.mp hpred)
