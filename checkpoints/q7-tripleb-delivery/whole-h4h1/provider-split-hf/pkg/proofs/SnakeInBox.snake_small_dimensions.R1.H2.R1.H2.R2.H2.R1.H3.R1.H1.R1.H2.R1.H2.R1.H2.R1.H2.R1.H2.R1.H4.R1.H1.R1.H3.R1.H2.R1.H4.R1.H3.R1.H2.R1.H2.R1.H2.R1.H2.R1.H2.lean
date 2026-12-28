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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x157c5d58560872b20fc458439394f20e46549838f924e29821c6c3bf17520eea1c5c83f16750e1612b867e8703187c59d437f8a7a151405b856b04310dee57d887686cf11bc235821886cb260c4be821a86c313c4313435193d60d421aac40f082208521a9c20f139a0d464f7821a869f196432d887c869b04cc09a8218869726944d48216869310342058214841f2cdc4e4820f13990d1e1fd83f704290d1620083ff04290d0e1e283cb04310cc67e08fd0854f0a9c710432f854e387a192c2a71c390c8e1538e1a86370a9c70c425b84b634e218ac25b1a6d0c4612d8d34861f096c699430b84b634c2130c2611a550c261308d28860f0984693430584c23492181c2611a45098e1318d0c85ff098c68542fd84c6342217dc2631a0d0be61318d0485ef002c67e42f3851a32aa176c28d19510b961468ca685b70a3465242d583763222138c27118f10b061388c7684e709cc635429184e631a2133cc5b0522099c62642bf8522312215ecb2b0df90636594818c856326bc59c84d509390abe4018bd910010ab620382148557174c154c33f076d0a9e70a80011c2d0a964418885110e222410d899b133e2d1a13ac051077e0184094426f824a00b4095426d81120202134ca35146e085a131cd010456340a130cd1f1a421f0212fcd0f1712344212dcd2d045e34ba08bccef19da2e046624107820e3362005c00b19d2336412d800b04d60a346748117193632ac65e800b051a06ec674811719d633446698cc5197232a41528c9884b732bc5bf8cb0822f33646488b731925002e1538117051a32b41358c9f04ea323c1388c7f04c2097c131826904da096c0058fcf1f9a303a005c00b1839096e12d8c2a84db09b461a426984d2310a131c26318a5097e12f8c6284c309bc6384117851a09ac0dd827104e633046618caf196232ac64d8c9d1922322c63c8c6b022e099c1308c4b189a311c61d81bd1871045e62d811718a90a9e146826b0376335466b8cc5053a32f46558c9d054b32246408b6b19050a766628caf16f632c2148c291186e087461c429184c230ea146cca1045a328a135c1bb04ea32320ddc28d052209ac133826118ba317c62b8c4b189a311c61d81bb18710a461398c6c851b09c463d427584ea09cc1378c6e84eb09c463e427398ca000c633427198e608a463a426f84be09ac630425f84c6097c628426384d2098c620426984da09a4619426d84da09bc7e68fcb181909be0058c1a84db096c614426b84be099c627425f84c6097c61f426384d2098c618426984d209ac7e58fc9181509ae0058c1884d3096c613426784be098461e425f84c6097c617426384c6099c7e48fc71811099e0058c1684c7096c612426184be30b413082631f8a3f0c60242638016304a130c25b1841097e12f82611f8e3f1460342618016305212fcc2304b72ca460f400b964a3042004c00917a2002a12cc009179e002a12bc009179a002a12ac0091796002a123c0091782002a003c0091742002a002c00516ae001a117c00516aa001a116c00516a6001a001c00516a2001a000c001169e000a115c001169a000a114c0011696000a10ec0011692000a10dcb2b164e2d0a10ccb29164a2d0210bcb2716562cfa10acb2516522cf2109c00b163e0022108c00b16360022107c91f000d083648e8006840b23ec001420191f2000a0fdc8f5000507e63e7800683eb1f2c00341f18f92001a0f7c7a5000507b63d1800283d71d5400341e98ea6001a0ecc751000d075e3a7800683ab1c7400141d38e36000a0e8c7190005073638b800283971c4c00341c98e12001a0e2c707000d070e3698002837f1b4400141bd8d9a000a0ddc6cb000506e600386c9000906d600386c70009068e00386c30009068600386c10009067e00386bf0009067600186bd0001066e00186bb0001066600186b90001065e00186b70001065600186b50001064e00186b30001064600486b10015062e00486af0015062600486ad0015060600486ab001505ee00486a9001505de351800882eb1a7c00441638d3a00220adc6970011056634a800882af19ec00441558cf200220a9c6710011048e3378008823b19b400441138bee0022087c5f5001104362f88008821713ac004410989d2002207ac4e7001103ce1aa800481e30d4c00240ef86a20012075c34f000903a61a6800481cf0d2c00240e5868e0012071c34300090386183800081bb0c1400040db86060002061c2ff0011030617d8008817f0be400440bd8346001205dc1a1000902e60cf8004816f067400240b583360012059c197000902c60ca80048137064c00240998322001204bc159000102460ab8000810b0554000407f82a6000203ec0c3000901ee060800480f302fc0024077817a0012039c0bb000901c605c800480df02dc002406d816a0012035c0b3000901a6058800480cf01f4000406580ee0002031c07300090186038800480bb01bc002404b80da0012023c06b0009010603480048063019c002402f80ca0012016c063000900ae0308004805300bc000402780560002012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x11b2352ca650bc9057611584f502ce0572351c229018e029c04046a1952a0cfc2b14455845611522ecc2290a2912fe2b684be861b000418b84f306191086114842089af11845d584628013176400484d70d0e1a9a34fc07700d2117a311c46516e2117a0d2c22f0ada05f410f816d0349187e59d8623177a187a224c44902591a764568b30818b08b4062461b8c362cea312c625167510b62168b368d370954555425784ae2c2212cc2590d3512962528b388947128c59c4699915e2cc234bc8ab16611a564e78b368d27272c59b418d8f820632348c001061919fe0578b2b0e9519f64e68b3689db08ac0ae442b88562cda217c42f166d10c62188b36886b10d459b4247848e13b233dc229010100ce10e803286af00141ab4679845e06922fcc2550bf101d600180748cef08ac3d34301800e0c0233ac259162519ce5668b3a8ce3002458c466f958e2cea336c8b1166119a65678b3a8cc72b2c59d465b95922cea30ec61d1675195611487208aeb22cc5984571915a2cc217ec8a916610b9600486a684e715c42ba8b44819b0bf40668cf719de04ec67640d381a62ce2066c65505ca03341398ccb19660b6c2cf85a105820a442e182bf188a2d74623465585ca33146648273019b32bc0668cb0892b3b6c24a8edc8c9f22ac598437586da0dd410a464d8cca061c12f464981ae035410a4641897a0ec231dcd6d101e35ba21bc3ef06ce10da27dc4fb042918d6065813901f518be4fc8a01168d18865328bf714b9170e2e18c5887ff0ffc7ca461587fe3e4a172c2e519c516862d08c848b3f167c64a45f7835a06bc15645f5966e242450689c88be73dbc2f28f708be30a045c582848bdf177c2e58b448bdb2cdc25e890913a10f3674483cd1d1517ae6df888b1b8117a676d89f11db9176e6df88911b810d1e59c8347096612922e7c81d047a086c00282188b9b37ec1318df88b9337346df8dc1173d171674489851d15129e4fd8b46893b2ce424e8b79094d03de07c8b7701ed164647288a888db0cfc2b1446986ca164410d442787de128a1bdc35b09b2149217bc9ed13d22d1a176c31d0ad6150216ac10116b603f214ecacb134e2cda146c74906f509ae49786dd12a1098e59888e884c3109c59d425f8bc6148a12dc21d0da906ee0948b71025d041e5388a2f14bd041623684691689036674483dd1d15002e12f85c504b609841388d1d04c60bb416a800b037609ac1468cfd19da33fc657829d020a32bc67680d9190104166448c9d020e32bc67681051921041e6558c99195232fc668810719c90b5616a8cb905ee045c66642ed85ee045c1768cd119ce002c67f45c59a76351212fcd571aaa171412f8d468b8b09c468c8309062a0bfe69d8d4284e30bfc2e282e519ce09c41768cd28b8b33ec1728ce119b233e46778b8319d90b961388ccf199a0a74139c267196909c613382d51975099e17285c50b9209c413985c304cd17262d08c868b8b167c64b45c398aa017c62b45c19c0e001c70445b99c82001472145b59c9e2ce41b98e5089c33c2c2708f088b5b3d9453d8f6687ff0ffc7c886351f1d0ffe1ff8b3a8b573ec412c8fb285e73ee40048fba85db0b5465f82f30b3e09ac64d42d585da16ac2d082d48b57167c64c45a19902025464143419c6a0d0471942d19b7e0b446e0459f992202bc649459b9d063a5c7448e8b1769165e59d8adf105e2b322c8c90512b116265048a07168d159631a8aaf0c490d7e000835f062e0c322a4ca6517f2297a29dc92714e2298a29cc7fd03e2072c10d4537966e14d45fe89ce8a6b271c59b41f18ff207c43fe453391d61efc3fc452f9db63b742288a03166d14b611e81da8a572cec5638bfd15990ab620182ac84ff01f403b827e8a4b0d0c10c80510719039622d80e508c1148e19f85588a3728ac51682168a331374209c057076d090e2098b388483090412182148a2f0d3401f80fa8a2b090c0404161856a09040b082848a2713cc287c53f0a1b15ac2b6821889d726644d1821a89d302c405e855e89cf272459b44e5856e0862271c09301f1133e4ff8a0504351316538892d14bd130e13f8b67050512fe0b683a8897315b40b68540896b15b40b685428957000c01e821b020203ec5b4820e89430cdc2b5849f8ac62e3c2ae4499813608621ffcf8f1f220ffc5718b36872b2cc44628394892f20045eb87fe892b27d44f9821a891f24b451a8a5e891b35cc6c442bb9b7e0aec6e0448393a22cda238c7bf10ed0f9657983e488af0eec4a944558f621e9a229cf7904aa3dea228cedb08e23b72227c21b120a2742226caf315f20eea224cb6f025111067568ec2887f2a4c4938a60887b3c541238f1688732a4c53444299f3610a2219cb39080a12721f5c3eb1f4910a61f58fa2883b107459b44278c4a2e6c30d442592ca25844a944238ba60ef2210c7590e41107e24f8b38883b10c45d2843288372a4c53044179012200220ac809101a2d1a208cf4b0ade3d321ffcf8f0c823e421f6c95117ea253a1f5cf9f04ae3e821f4c849108e085a1e5c9b307950f9e4c08a7d12a50f9657c8b4687c72114421821687c32eec24f43df83aa085a1e5c9b1042d0f264408bed10f10f1e24e8b38877725fc4c08b468763128459c43af95e22bdc5a343a98a822e942a143a387de12921cfc8b116610d4e1a98b36872f) (ReplayFast.packedGroup 6 0x198a3dbcdb30f6b36546ce41f98f7a20040fc88808f5f1ef443f81f910011eb601b81de8f5705c413e46278c66189a3d4cdbf11323702267cedb099e3b720ecc1eb03b219f23d3c1710a8507d643e81f510ed1e9653c8a5e83d3120c0f484e68f470cf42ac47a18c9615a42ae479d86e20dac10a479b8142031221fca79087d1e6671183271c491e5e77e84c71dfd1e56711890b1c491dde2b487768efb1bcc38c86f91dea1bec197877c8f2702bc22d478791061e1a3c8cbd512ad05461a68130829733bc676814b02a208623c5c677042d1e2619e849e8f0f22245a347859d7e072e7698ee68393072c0e488028f07020c33d477f9dce3bd229cc1a3033e072429c474b80b21d2a3bec6ff1e520bfc3bccf351e863d4218ac4d909390bfe38385a107d61afc17f842906291dde2b38b44883f2ce42518bb1083d1dd66ce8db28dc71b8c53c877392a62fbc4aa4771910e21f2398c6dd042d113e3de888510fd0d4e59b835306a21cc4227476f86a2086c48286948c3b18dc30e476d8e8a19523b5c0cf01a2085212dc25b042d1d6e32b86670cdd1d662ac845b0f8202bc1e441df83be2e1c0f247578496092438e43178b6e05c418b81af03b90c5e2db8171062e1d4c0ee47558db6096a3a9c1ad04291d46546880d0ff91d3e27a84f304291d3601b84e28a1728e42858b3a8e7305940c184ec8bb3101c06785d88d532a4c52e44fb8e721aa201cc36301a200e227cc4f909f5138e16c84e28e9700dc06881a900651d0619e86908e7f05b40f1424d849e093410a473b85b2021c07c473786321a4239ac5090a0e0852399c5bf02e21cbe0ed8b9303b91cb610f822304311c9e049842c8e4b29e42a445d98156021c2ec472385b205940ee472196762b74514865a807300e40d980328e3f1d8c32a44c7898e283459b471d86ee0de410a471b946228cc10b47199dce3ba42288ecf1d623aea38bcb31117a19b238ac7e50cd91c4e2b4864b0ac51c460808b6901f51c3e33281850ab11c3604780fc8e173cbc7a043259e4a3c0419247099dbe3bc2380ceb71da11b1675b8eca8d833a3c75242db85b639e235ece631cf117067318e7e8b6b17042da46bb9b8a376235ccdc51bbd1ade3478dae8d6b36646d746b39b3236d21a2c3451b110be617c8d648b9b352c6b245b985f2357a1a0cd4b1abd0c6e18385cd1d210c1e16d85b91cf50b6e1a082db060e0c6c71543418682399216dc6b305b61aec6f846b38d621ae46ed46b18d5e1adc6e346af8d1e1ad46d8468f8d1e1acc6cd468f868a1ac46c5434586161abc6ba430b85f20c2c6b0426d8452004c1a2826c85f30c0c17c8d4c8a2f007400d80cb0a2d173e40a82350b9d16b659888e50eca22a22d5cb0d0e990bd6586870084a70bd4129418f8d1e063a133c2670d890afe1338cdd057e16b467a430384ce0c0c2d58cde87ff1af41ff445388a61b02383c6bd0d811c167a38f568e073d247aa46ff9e8e3d5237ecf2b1e751bee7958f388df33be427046f39db23bb2376ced71dd91bae76c8eea8dd33b5c77546e79d5a3b12370ceaf1d851b7e7428e9a8db33a1c74d46d79d0e3a7236ac3231cdd0a9e6f282a68da7379c15346d19b7a3742367cdbb1ba11b366de8dd28d9736446d246c99b26369a005c00b1b011b1e0058d7e8d8b337418142678d8a099c65b46c59966332a179cfa905e50c567d382f286133ea47d642ff9f4e3eb2066c0cd1ad10b060668d66801703340058d6a84e30b046a740cd8d8a0bfc18a8309019a09c468d46c58582354a361c2c11aa10bce7d582f287d73e741f543ff9f1a0ffa360cf8b07fd18567c486148d7f3e1c30a44539ec6114a35ecf6108a5170e7af85c28b433d742e1459f9eb61682270cf070b3d0cbe782832e887b3c0c21e84e11e1d10f621e8f1a8b9b39dc2dcc3411cc10c8e7188322862338bc188430f9c5a0c3a2dace29060d0d0618d85b50b72389c1a08e368b7316e472245b58b6a394a153cdf7054d0c166fa830485f737cc17d45c19bde0b6a18dc6bb063617046f685cd1bf917062e08e0a8d77375c35ccdc30d6f36b435acd970d67361c358cd710d5f3574185c2f91a910c0e67982be85f316b4357830b0606344c67882f88d5f34ec69e45ad99b616ae6598cc68523311c1484331988a0a42179c33105e616ac7db42f385e63efa198c3310b5a16ac7da45ad85e63ef2229c4531eee16b47b6445388a63e022e1c5c31eea16b47b545c388a63dfa2d0c5a11ee616b47b445a188a63df22cfc59f09c23c4a2cfc43d1e3d0cbe19784e11e210cbe21e8f1c864b0c942708f0c864b10f478c432386460c941a08e3e864b16e472643238b6a396a188c31106460d0471e43238b72392a188c5b51cb10c3e1878311068238ea188c5b91c910c3e2da8e56860f0c1c18783411c710c3e2dc8e46860f16d472a42a7854e0c1c2e68e04860f17047094305865e0c142e68e02860b170470842fb864a0bec2e68e0085f7170470742db86460b6c2e68dfe85b7170470642c185820c440668d17060d0b0669d8d40857f0afc187830505f6345215fcd3b1a7d0a4616d859f0b420b0414882bf0b851ab651987b3106e19da14ec6330c8618fc14e46ab926213641e345158452029c28a44a79db63b7429784a68bdb12cc2f646a984521c9439040818452021c04046a78cae))) (q (ReplayFast.packedGroup 6 0x4ac5b1812e850301a403682809323023416a49019dc610f64808ef30879263e4c482fc931b01dc03e8280931701c403c82808faf202c3eb4989907a20ec10b479b8042007c00c84e50f35261e010801f02951dfe3bf832e93073a241ed8e8a93033a2c74483d68e133a245da8e8a864b1c24192497f89ba016c096497d966225ee46f866c92f303bc13f821892ef2cc417e8be10cd921ee43e8be510f525d62b6817f0f9125ce3bb8149029e14324b8c0ef043125be286807384fa01cc141496b9b5217ac6d98dc892d317542af8bab1279259631f8093050d1e5e662879692c31b546f086df060a110418886e91cd61be474086fb1d2e1bfc75587071d7e0fac76988731dce10a477a86bf065e16843bcc8ff0ef125762cd88a283cf00f411181e68f370d343cd44e5856a13924a4c4b301a21d32403c8070f7a20024a3ca8b15220bda44dcb3b0cb2091430f45db9b7e37042ed889b168d09ce09b813904e60d322e4cdcf0b9236a46d941c992a608340e4821a928b140c3a0426784ce1ea410d423b846e08ec5a2467b815219ea4a1c0c7019208524a0c8ff1e6924c60d68930927f06143e4493d8baa1582217cb37063e10ba093c12516ee049a24ccafb15a110d60f188ef093110be59b843516d210ba49dc31f043124de0288448926316dc4984935906a2b845684933800611ec10c493180860772495c34d03752496028812c9247060c2ac4921807e22b20b2c165123f0b6413e491d87b22d1248dca7914d124665988263107e0bf21efc91916610b7616e83de9233237c38b48c3918600f407d43df82ca23ba137c179035a13b2072c91504de039410c4201838608041ef466b8cb219ac33949178256112405080510a190ff659c84b307fa107a48ac133014604aa489c0f900e203ea11acd6d1ade08d411e821892231374056845a816b09f405a8280921f1f042ae490d826e04e45a2488381e6086240ccf3d0dfe1c1c1f58f431ea2168435f842910e51e6603c807104f51e5e09d830288572cdc049842b0c7e2edc216477d8c6e10b2349c22f043516e659c83a31766109a2bacb3710321a4a1a2c75d0ae90a463cc8d59052233142dc848d10da0d122f9c5f30f2e220c74c8eab1d261df217fc5f305fd0ffe2f983fe8df31e5c37c432591061e5c192459f8be6167a21ec79708791b0e3cc86c28b6b1e542da430f8f2a0c3a358c79905221ac46ef43118f2a0c4236ac7950da90b063cc82c084e31e6413842f985221e6417c40cd8f320332183c7990f2a0a4418342db85221e643ca82da8d6f1e6414886b68d5f1e6414886ae86370a443cc879506363a92485c2910f3216e2483c2910f321ac46ec49038f320a441a2430b8f320a4418543038f320a4418141178f320a4408b468f8f320a443478db48d97002c36546c980161b22383c5f30e0d114e2f984528b8717cc2e145a18be6168237ec8830df91bee44186fa865f1e5c19744e18f2e3bec270490191063c9a47fc8831e5123f63af8761042d23ee06584ad01f90c9e4858327166d198633085d109b60bbc34382e491f304d401e810091ef1d7c3b0826891eb0cf422d48f3966216b447282170ec60bf2478c2190a1a0c7c29f48ef83ba011c0f145918b222cc2476c58f14f62982474cb37042e235448084e691cf0cfc22d48e381fe2d6407e48db8d262fbc33e48d5935626b410b48d3819604aa468c8c9119f03a410c473380860b6439948cd9b7e0b3c6e048cb907e0e7a464c47508fa2d12215cb37012618fc21548bb967620fc57d866e91671d6c41f4427967212cc213441d966e12cc20e479f99de1e7c67648a9966220fc59888e1115122c64728802915f024c04a84e6915b03ec5b380fe9157023415b8284914f010c26084e28fa718fc3e948a5966215c4336876507d1228e73a8e971d3222861e6889f9cfa397473343a3967212cc1d1489d87d61afc214887290f321e45f38876913324944948216912f29e452f4891924e298a447cb3906c6223625b83e187c20ec2363ca7114cd002e3cc86c70016089c6ac400b8582002a441cf210a163c8a3cccd0f02e634423cac7950f322cda439cfaf05e51dbe3b78b3680d701ac03480fc90e315642ae81770eed21be2e985a690db18ec6a3486b867e21a62e9855890cb05c40ee48638f7a2054400404d809a00d401945e78bce1754530473f843e1cfa430c33708d6188a09dccef027633b241cc1cd037a085a416c33f09a21192413c057104b00dc01948219306268c1c6481f96762bec331477195f6199c232473d8e7a1dc240ccbdb0905203e2ea85a68f8729c43e144218e861082404ca7b12a51fee18c87f6841b254c10689508fef0cec348403b807600ca3c1c50d072d027e04f87828feb2ce41b787f389a212723f6c5590ac20cdc3f5c0bb04311f9e40387bd055d1df67548ec11da61df23f0c7c1055d1e463c889588fbb0f4c10c409d813a1e0a3ebc80704351f4e04987aa86633cfc7a742bf82fa15b41cb42679b7e22546e0411784ce045c15f42918662011414847d19cce39f23e7cd6d104235ba020c0fd008203e23e6cb37011e11bc20e42279ada089c6b747cb9db6120476e41df84321cb401e81de8f9315745d485608f8f3cc479f47c5811a1432194cb3712162c9419447c394f61e9a3ddcd6d103a35ba3dcc6670cae) (q (ReplayFast.packedGroup 6 0x2aa434746cb95aa1b2a005cad5001636446d343eb95ca0faa214cae508512c5650f8ea896272b546c74b1195aa3632587ca1f1d552c3632186330cb52c2e169822103c510e65388a29124e10e22a3c1710c66151a024c04900652c260b384ec93ab05c4319853c827b0b9c09e89d4863719241e3430795aa287c55483070d821c2418d489d95ca114c44e4b07857636a2582c8e105f92c0e6e58d950d6900ae01583c296030b1c5a24afd8dee2a4c3fe46b98d720bea57bc7c10ff1211e4238a3713ed2bd653d8a5e95e316fc0ee4aed94e228a452f4aeb81e602f410c4ae980f601844b8415f82f2057c2764ae78cae20fc59d47098e1239d2572cf970cce3e62364cad51b1e1b22571cdb90b9113ae1b284eb0ba60dbc19f84d107812b6e3e086670f910b3e16782cb04312b5e59c837301a60f1c2684ad59b063614420cb311081266674489991d152b3e2a28b8b0a812b3602e821895972ce425b8ab0959325047a14753835e1d4a563c6bb0b692afe3198282915705c416c88aa89832ce42528bb3094510ae260842a95772ce426c80cb07612ac659c84d91557032c252430b9552336409d830a86072aa41818796955332bc0698cb08fbb367c6d987dc954f25bc74047a78b661e9a552c0cb09452a8e496892f042d20ce10a88318156116a3cfc8311066085a181c303022e1e7c66c49238e6a0cfc49144cb9672132c550c4ad07612a7e0d781ad06a92a7654f8135153a0d3254fc8ad007e14344ff8218953b14344ff442b966e0c8421549ff863a0bb45c585448d2711ec4ff8692805f00f401781da87c71ee41f14a9b808a010c4ab4a9984320c7c1bf4a95826a1c42543c0610e2124ee49d8367150e0862547c33f0cca2442544c46f0146135a327cb31117e193a543c50d06ad2a16056886094ff0bec6e48ddc90c3218422d4a77897e1e52430cbb708b91e561b3886108c2028c10c42fb8f2a0bea2dac7950b690c163ca83048da71e5436942a78f2a0a9a183c795060d0b6e3ca82da86371e5418d4a73966e2b842734a6f842a059c53746938d260862537c74f0a1a0ea24b0c8e50ff902ce19f86a701661562388c03d0e211ab63df86ac8ef31e546d186cd1b6e0a9c3da896080df1194037845a8dc3195c333867285ff399c741895d0dae3aac3708ebf0dd23b4c37c8ee70dfe0cbc3bc82fe92bb3a0c4ae4a6d84961034054808094d305bc2b6854290e73aec76a86f30df21bfc38383eb10e610a435f85a11ea23d0c4a0832f1dce1c64531c5e91d8d1ed66e685c90bd61ed2527c4050c49293602d81ba823b048c08e854294971f2c26780030a19292659d883f15f2198a51eca7b147a142c29e47ff8dde1ffa411c8df1312085c3df8880900735b44118d6e8fbb0aec6e4476f9d123a2c06c87dc8baf200c400805f0bae0eda0d1c1a3036a1dba522c8b9118e2d1a405c6ef10161ff2519c08d020521a643485d3143702cc2b147b1966220fc4a1479b811a1e6a0ccc19503321ec43df8a1a88ab28cc22a4a4385720acc5a2412f814204ba520c2e10cd928ee2e986a494730f045b183bc91b322dc46c866c86633cc41984a319d1213ac7454a2f8bc6016c1db4a2782662642512c7bf0ced288e2f2858714c927de4f2866e8d2b24144fb86948f2b37ac1708de8819b1e540668a211ac503360668d7a944335b46b78b971ab1287e75089e51d3d28763b0875494371c6c3c54a198666119407783be942f190c2fd8672942b024c16c827d14272e6413d44a9895212ec2568b4492872cc446f82fc81ef130402180f684db250c1364a118ec61d9410b4a0f80b613641db498d844a08845a246558e5219524c5c1850ab90a064c5898d05020312500c25f0bc60cfc4fecbc30ab527d6773832f128127ce6a385cd1aee35e41138d59068122d63ae88b493df3d3c79f8f3113d710f47718ee50bd23b1c36249e7952629a24f2c4091671277e6df82cb1b8126f656e86688da3238417e46cd8da21b346df8dc11b6e2e7c6d449a18022005c156833909a2116a334cb3b0cb62fb433448ff8ec61d9413446fd869a264237dce891d162682023c54103c60774023850c89c3138437e430f89c21bea17dc2fb061d0b061608d7a8f2b03346be46fd91fe1bf2191c8ff1e6d0c461888795064639c24dac3111cd925be1888e6a9197114459b84cf1036205c25347fb8a3626f2290c0151369147628e852112dd0fde1b583f70ff512664d384988e4f2cdc31f8726918722fc461426f82be09ba1a2cb3111ca0d12413c8cb16610326064882693b30cfc2f2855893af2ce4268835b0949270e27987fa904b0c9c52081710c8614f238fc8330e561c7a39cc1a70e711cde279833d0e6d09b6006826c86db0db44e1405580aa209246dc8db166d0d7e2798403067a0d7a2e6c6c30b992756050812a93a70fbc41649d1921229c44a849cf95c2198a281c5030a0a08524e6c8350cb5272e348821493930e8409649c795ba2cea4e1c5030fed0cbe77a832e937f1bdc3fc49bd842e1efc41587b2937709a433749b58e6a1fda4d9c5bb0ace1512417cb3b134e2b84417881e9363269c59d47b38f6619da3ffc80b0ffd26be02b812c933f2bb433a449995c220bc24c44fd89fa13fc10a499b82562d8409646f98df21bea412c0c9035220924c9c30b120612341138d58825f) (ReplayFast.packedGroup 6 0x3241488d9f15c63784182896f1d021b5c22083a109120ab4349856d08311a4e758833f1e7a10447968ec716261b243e4853f030a05e43218da903f21ca446d877909021dba255ca6116e229ec31e86390a8225dc33682e10a961224578449b82e222b448981350a1a2b3c29f85bd092318e4486447f89a20dcc1d18eb11cea2b2c72e896f1d021b5c22083a0883315ac1a687c48743134419f8e751dde0dcc41684a500de2a3c5068b031bba0bec73388a31cfa2c3c5ad8b151d263a2474580d9074224e441086930a6d0efe06982fc870717943108a370a16058c01481710cae1844300868105fa2acc55c8b710a7e25dc33680d3154615342b6856b05c2074c0e6862312220d3423f84d50a9607d446d8baf141a281425540298bca28a43104027967613c45d58b31167613c432b8f851d8e351c13880cd16261b242f28f59092218846ea8b391dde101420881710c662dc451e861f1136249c49783731082092c04b8da91cea2e2419f85e309a220b401480271ab201bc22d84a514320efc46f89431ac602bc5068419046a0e0c0fc8eb11aee39745888f3d16ee3cb429f856d14962eda248cb3b09e2195c0b8863309362ce430f849116622cec27885e509362ce432b8b4e892314fc124824b0d0210145b184910e820854268804d175d2eae4cc8b3896ef242451f8b99039a139a24dcb3b0c6613c432b8b39080a126c30f874104921daa5a7cb3b080a08143108b8f03860dcc28d81cd09a20e8c55880c90bea2d3c321861e840b237c3108b8f05fa0814497898895e305c42ef84d1175e00f40ed823b00ba2ee256ac4d516ed11fe26a83ef175511de23b847f1689268e0218af093332cec32b8ad487a73b1c7448e8b13320f4c4d18b65091a2c0c6ee82fb0b3e0bfa4facf3d1d8e351c13880cd16261b247ac89f306822c446d186cd1b6e0a9c3da86d51bc21b7c182844112de3a0474b85f3161e39f475f8e671da60bec3798ddd0df22d4c40c872913e912460b1848b09221f145d78bc3829a25ca5e0c777177f25cc5dcc4ad0f892ede3b78778976b09a4310454b8ada09cc3e243e38a960f8c321853e975f15342a5856d11052eae0b8863f152a2a242874ba782e2150447785530972153444145818d8e16045334a9d9bc20c123d8c4d108651bf659d850b0dfa23dc3d846fd82e20bb425c8a9d05b2032c37e4ba5905222fc34c4ba1931223844bb454789e214342a34abf82e22afa5cfc8df131225da5cec4d509492e6628d8a6491eb195c10a834911e925c6037806312e12e5e6bb8b10971f29846008a5c84cf1eec1334b8d8a362992419c2ad1065154e2a9854b159d26f659d8a2913792e2e27889d4881b10345bb44818146120422e45cf8b9e35ba418c40d10612e261a4852104292e167498b149707023413d488d86b622325c0c1df069a2cfa5bfc90d133510de049843696fb0dcc5bc4b7b8492092c10a4421822e1e5c2108cd896f32ce420287f38fe62ce21e2c045008625421b9c37316710d5e1e2835696ef02a422d457f8afe3d325bac83f12ed19ee324867a96e712346cf4b718c4228f45304b6f891a1ad230acb031b92123446682348b3f3b6c76e87cb0d2510a62cf861508510e261c48e5c96db39a473e4693940a1a4a5b5c6b5158d2da67498b151d75043e086810f03c50f4e74483d31d15207656e881c95d30efc574845c96cf2b94002826696cb35b46b78235045a2052581cd9f16052d8e4208b6196622d7e46f897696bb0bec6cf8ddd160736a44b58db316052d6e7638ec10e312d5e56e8ad096ab377417d4b53803e008c4ef82351b922d462468d9f1b65220e232806f11051dfe394877e850f139414347199da61bcc38c86f9065e1bfc4a08f431ea2168444e4b4f8492092c306833904292d3631e8b4486730ce434846478c8e0554232406580ca1e725a5c5bf13a92d2606a80a90249160653d89d48aff15fc2c08218808f05c402347e791be1f9a3e2c8ad007a1f1447143e187c22ce25a1c0ad05ce04aa5a0cb390196223a54ec0cb096e2b3c2b68a9c967f028c4cd44fb8ec613ea59ec2e902512cd605681269667210417e4b2f86aa0f1a596c643115d1d163a2871e8d8323942c88be90ae10b6e16d83070d820f361e68e5c965712ec12c4b298d7a1b02550c4c91541273659d8ae113992c9e6df888b1b812c96598883f12f92c8e59888350d2d13b60b484ec827f028c09f84750189246e493891a9643210c58fc7bf0ced2c76598879f0c9d195641e86549267356449946558e8e1952499c90b12652c6e2e1889c963301ec10c4b178f96086423dcedb08f63b72499c48d10da264a394cedb1dba1f2c49984ce88431ca4210481d9212139a40ac815103a086a572cdbf059e370256ac40504c1187659d83f90c39201e431880703c52aa6116821a841f05c450f4049841e076410d4035806a012235fc6bf085118a6314862d1689287e3218add0a791e5e554879685ff287c57282fe90e72b944394779943e2b943bc499395aa2aa44c9481995ca20622f9ca1f15ca17ca148caa915aa0a42360ca1f0d811ac65548ad50d611b9e50f86e68883287c22042f995520be216dcaa915aa0b6a35bcaa915aa1ada357caa915aa1aba485caa91215241e5548ad5120d240e5548ad51205045e5548116891b2b54246468f95aa)))) (q (q (ReplayFast.packedGroup 6 0x3ac4220856d0ad6052c16c8eef06e618cc0b8841119b20a4435983e316aa399c4518e7d16261bac37c86ff057a07340d18b65120e1af450c8ebb1daa3b9c19789411e863d442d0889d1f0a184c261851d017e09d2582ca1910e50bd62f9878f0a650af6493892f15461d9c0f687690ff2200417a81c5057908161028b30920f36543578ac7160e241a102c5e516722ef45c78621125e0dcc5388b39040a2ac425984c716ed2b2e5828b3914e22ef42f28a6106e62b2a5cec13d0eed2e1e4148b5e961f18dc44d488d826604dc09a888c8c571914315861e8cab1d7c32a4b019b7e37041688b00960b13c45a545cf8b9e35b248bc273122d248e6b688151add10ce59c84d108651fde20787f68da7004c00789228d2b034c4208b0487070e0c59c426d80260054136419d966e281c34a4199833a210c0cc43118da60c42153c2a706211b5636986d487d70a9c36a430987d60c22373cb0f0dcd2dc65878ec096272c3c75f42c185822c4a066c0cd16250c166f18304962335e4588447f8ad211fa21bc4b3086d175e15785d68be717cc5984b5b8c462cc25accb9f16612c0e5d08b3085c70b8c59c45158a2a2ce2578caf116712aae3588b3092e325c4598481d903a2cda536cba516611b063608b30908f211c59d41a38372068a290c46f0cca0fbc26880a5067e119a008c0110a41203e27781ab0b66203a128c84104a1288e5558b389393272459842598d02096239bc0c714d9141653d8a2287ef13cc1fb426f8a0a09ba1f8c3f10e6d0af602f82bc95d701f457547dd8fba2c0a35dc03d026a088c02780748b6b1aec2da4b3d921a2cf45a24b4f954629825a1c90d11a524de09a8936962b217c42e88da8d230b643d5451587f212cc20f432d865a1a42045c08b0a292bc62028b9c95d306a40d38214920f241c2da4aab86b612dc5658aa5977a2aea2bfc57f1e9505de59c840502ed1ac646f882905f90bee35882fa929f255c5fb894e8f5718cc3d54aa1891a1aca35dc6b705761aea3c2cb0f0f0a0cba525ca9506cd29260f18b5903c127ce4f98b10947b19b45f1869694333a5458a49f5867a08524e4c75d11c22e924d0c2630cd926361a6899a92e31d743604943967609a44e646fd8eee1bf2476c50b09e22732446c13909e218a41bf48718bd6372242cc37106d620ca42bc97108c9208659c83ef095f12bc25247b180d614323cbc88d16711de666c813b13251d0e25081de8e3f0cdc10c46fd8c521512364c07d08b90516677814519d91b1e51486c6881b137420645458a8a2e1c29f467f84760862171c79d16f109662de862d09760b8c12c4623905217ce50886d08b5700f42a9c135044601d22a7c7430e3d126e2d5867e8843085c0df87f887a72b8459d438386e61ec2191c22f0edd036606c85b485ff135455541f985d604920bbc4d51549043e42b88590cf903d61918f4281b32dbc35d40c18cca25d405684d50cca0cfc4d088330c92015c1b88ae90891011e5c78a6114f62e2a013c5e31662009c2f28621146e28d459c8f3d005205c424d869309560e0c2088f2d107e351c13880cd16261b247ac88df10421e5c4f98b111b461b344888047018210145dd83ef1f063ac46ea88f3054e33642108eef02760a4472e8d9f0daa2b8c6f0830512de036477783ef1d6210147c18bbb1eb2249c1b98e751542172c2ef85ef121a03d417d8ddd16862c0a07ace810dae11047638e6705fe39f476d85f30876272474440d994c22dc44768a7514d6190c2a084b9149215ac1a687c5095a104476385ef000e129c17f82fb1bba2c0c1738916818320fc46f891105b217943108a35146e00a40b8849b0d26263447685410aa612e42a6854f0ad6036450884d50c460d345d784a301ea00bc01e81bb03b6030443840d9907e250a023cb31004e20fc2f28621146e28d459c88df1042244416c8797005205c424d869309560e0c796810f07a62eec1f78eb105fa10145088f8319b204ec148804705b205c44d18e5d1a8e09c406686c9162627cc5888da30d9a367c57186d30daa3bbc0878d59068217943108f3d146a28dc2088f59124e0dcc5518e751542074c2ef85ef121a036426a80ad05ce23cc46940d99b522c0c0fc8de3060a25bc6ea80d913e9011e5308a7b008e078c48a808d026605dc06086fc87a720fc46f891105b200a43bc40d981b20f4a4c6c3730fe5244606982fc90432cc446f8027107e25da3bcc4d50bca2e9c3558a7b14c11bf647d8b448d2705c42de863d0a7912ae31c85690a7d126e2f2850b0c410e0e1c185e288ff0b640b881e316162efc4c644218b7e1bf21f1cb03057637221d0c6130c0209f21c1cb31004e2ce40b1802902e220fc2f288df0c42142c1df84ab1662009c41f88df077e2ce41c18f830bca188479e8a35146e142c0b1802902e210447968d4704e2033458986c91eb2249c4978aa307c610842e589f31622368c36683a1128637544bb866d11e6073415382e119b204ec1488d9f15c63784182831108fe122424d81c10a7a150431e854a8743351c13880cd0d922c4c5988027107e17943108a37154610844f98b111b461b3459c892709a2142c0148171146a24bc1f18e751dde0dcc46f83bf07063e0c79e84111e5a3d641d0883f11be25da1d0c2d913460e8c72e8eb11baa0bf447982a703a6073466c86d50276) (q (ReplayFast.packedGroup 6 0x22f43364679859a0b2410c41538af217e2091c12302a619e239cc2490e712ed61138b9687af016c1ed83d7167902ce32b80b291af235c33642478272091a49ec17d12790c6e18d8b388103092c0404bab811a040218acb3906de0c52140c08d05012d7e17088c501f1245e48b8b38960b06c4124818309d91b4e32b86d294db038c07383c2825f04cc0974a67809a0852507c0e301ce0ee24f5c17d0ada1f224aec2b512b90c6e26c831a93ab06c410a495d82de130a48bc36f0d122de201cc0590071224602d84d9141e26141e14845906a22f440f483d93ca1fca40fc69717c619b2182cdc9060900a601485e28fbb142c52e46a392de250474086a28e8f29c44938a668e3301cc10c46c78eba29b235bc043096e03ea098c90d168a0ba409846938e9221f2264c4ad09921302185ccc5061518665608a5c8b932b0431045c58036006400e81de8b373a5c3734581924e1b1a299cac70bd6241a19ccb3b09e2195c1c042bd920e1adc2f58ac683e324244a840bf86d60ce2014c5e5166200a40f880bf107620f415e868916710af60238aa2817f00a405f8b310bca174c02388df077e188417e8b5f03aa080415e878f0a6513de3d488cd0b9d12e616182310cf1090e1e2810083e307c405f80290486195c278826083e302fc0148b3111be17945628ac10c420bf40698599056100a659888df017e2cec4f2883f167200a41df84b713ad00a605f8b3b135a2cc44d38ec71dde20fc7c188df0bca351c1388d591ac636a4066800b1cba07c473a85d31eb200a47968f3d176a188420881950a162adc5a787af14f612e46ea89770b5a331466c830b02762c444818da30fba367c6db86cd16aa17241f58e67060a39f44b78e8112ba1b5c3738719170a0ece3b7822d146107c672e80bf167626b459889a71d8e3bbc59c89e51f06237c2f28d4704e235646b18da9019a002c2e284f70ba62ea41d683b31eb200a44938f2d176a298420886f5143a29ec3fc81f1198a12e43e080cb06061ca43d084a507460d0425d84ad1d622c442f78da3034636dc366848d0f6a1f7436a830512de1b6422086e90df220644a0832f1dce3b4c589859b1cce37545aa4505895a18d227bc5e50a162f1c4488bf70d510e762568776836f06dc080414b9d121dbc1ce806e821b12dc4eb40bf817e2cec59c891709e2266205fc81f14f604345d58b3909ee179457d814b13d62c1427885bd0b022cc446f8a610cda0bf4282837305c2034c51b8b4f0e8e02fc2ef84cb0d5621f437e8619058e2afa2c0c84510862b0c551858082972eac0a5850b13a9052e5d5882f1b2a3e0c57d881f14f6043459c84f71eb23bbc2f28d4704e235646b18da91662375446f883f0052198c5af85bf14c2188424782fd0d26190c6628e5d124e24bc51b80d3142215145da8cd90616177c0e6813b0a960a4458884ad0d6a1f7458086b90295099e6ca8da916221dd4133481f9756207c28584f113ab22ec598481f903e2cec4f589d4903f207c4f589d4903f083c5d5881f107e2cc227bc4f7178e161c59d820f103e20fc598481b86a2206c17b4bb989aa16e23fbc36b0fed219616c8864976f135406584c0975f23f43274bab804e174a5d3c71b0cd12e9605484d69657230433643098c7a2caa179c30905e502fe27b85e5174a29ec46f80bf105229844888382974b27ac27889d4973f028c0964b5996b22cc25c5c8df1052221227bc9eb09ee16cc4ea49eb93d6174a2fac0950be919ee1bb867b0e391e164da8e808d473a5c3c24323864628c2127c24f0d4525ae17088f8910b1ef4442896a95972f7c4404007800e2d1a063c0c7159520c632e883092d722045ef844e902725ac5aa48119022204c5a34b7782e619da5acc117060633646628345917e0d1230ac1170681165674b8b1287c710142ca426787c618546e4848d000a099a4f5c4f1005202fc4cc8b388c37010c25b80f88b2b195c30d40bf8b2a02fa199c70113d503ce079833308b92c162ca80be959702a4096471996e21c624e5cd951b3a1acc1f149178b2a02fa451ced51dcd226e027850c895701544e5420589aa02b44cd41a39ada08e46b7414b8966131c75881a31e5a351c13880cd1ac60c0c1a08b111b4636746dc85c9153a25bc00586cd07d639d474086d70882228c5898e671cfa10442b58f3d16ca1abc56386bd160902fe59880bf10522ce446f866d1556009c1028b87019617ac2f286211baa1a042788f2d159639742f48f5902c6217c0b88633008e214442e84ab0a8a24bc496814b0e8a1d2447f854d1045052e2b6856b0296249c73a8f3d1dde351c13880cd0016178c6ac8d63198a0c0c1a08b111b461b341f584110bca336415e84d90a9624cc3a384b3098e12b46cf8eb10346139c2f78db90b922d9449c8a9d0d1e3a2c4b78dc90dbe3a045aa84411d2e399c5898e7d0dd62e1437c8ebb0dfe3b54773832f12823d0c7a885a1113a3e1457d887d05ce245a2a6c4f10c66226a28ec83511ee193a05fc20509e218cc2a2817109562e2c59c8acb1cba2cc42f280271eb21884023892f125a2d64496892f1e5a17a44c480cb11be0bf449683730bc63cf42a68dd5177a1a042f284d9156212cc26384ad0bde0bd46a38271019a36546d08d591ac633141818341162236746dc85c9153a25bc00586cd07d6249c73a8e810dae) (ReplayFast.packedGroup 6 0x1b1e3638b30948715c45f482fc944b0b640b888651726076a50dc0d30949280e2598ab0854b178c02d82a5145d093e044824e861b0cec18642ab89a20aaa379ced50de61be437f870705e61afc2d08f511e86250419784511dcd279e32186370ce527561318b31107e25da4e5ca7114bd193e598875d0c9d26865cb863b13e5265e50d8558927f196449f42df869a09cc16f49958d122ce2184c309043121a619f886886ff086418e837e92bb2cc441a8716807f00fc09a80fa85f70bec5aa493d84d229e44f3491f86da2b1c48ec8cd0469246610c850d127910f6772843c85d70bac0974917879e290a488c21f0e5a0d34483c08f11c51cfe0d5873e917704cc5cf48a58112238a347c21f04461cb419b868e85a7238443c428385a60a0a152cbad077100e601c8995054920ae4158b1e8f6b36746dc87b488df11bc05181330189227602f86f7055521c606983c68e7f16cc39f48458cca119a41ec33f09a228bc054879c8fb713443c3c33f00dd1d661b98aec8e3718e45e2468f9106127a17dc3030d86358c5cb8d9f0d1e21c417d46b99672279406584b708a91a0e7a885a1113911de344852a800f27ec23b8a03000d1776054899a83f304cc59f40a7814e07e22d7c087009916a666c813b1215169e277850d0f4d163e3b182fc851f20a417e428b851e0a2c092457d907e19ba2bdc74f093d132e1fc89f6828314343bb804f05d2050409444559672135426040f781260b6407b436d998a336409d890685f70c0c3618d63172e0d0424689cb1b2a1abc17d8b070d7100ce019836f167100e63c38997054900ce2778845167600cc45e803916450c2628682df866a158a01ccb3901a6211459d8033117a00e44228b3b006622f45f182df1356229216fc8ff139900e601c805b09b2273c33389eb09420d340948263104d094e268805300b20ab4441403380662ce2128c16f0ada14fa063cb3b15ba15ea019c845167600cc063891909b206c40658915149a04d402d85dd09de0cfc28682bf0e26158c1e1834d0cbe0f4448641b392ba0a020d8c5af0d060b7c18440c78066211459d88a8806713bc019404d82e2247a019c033009902fe05f8b00809b211459d883f09b2016c069804d0bba00e439080c70366034c26c805b0bba16a42d7858b09960cfc3898b3d05e206c20d9c5a7159e1a0c34385670ad615b42b48273167a24744cd84ad05c22314035821907aa0cfc1e141b18cbe0022063c4d900b6034c0d981b10b46163c56785670ad615b42b4834d02520ba417882ad095100e626c805b0bba20f448886830d0e12b419f8ad90e260f0c1e88b3c8067211459d883f0c9a094c01c80c7080e00ca063c5dd108a094c01c80d309a213243fa86830d0e22ec19f87630eca031c12882530e360db4203803286db211412985dd0e36134415f87630eca031c02688bb0fea0db419f80d31676162c47f8acf0cb622cc50f845b110605a42be425197c62cec02688ff0066162c1cf88b3010e2b3c17087590be20b1c3bb40bf879e19d201cc8451676177453c835317c61d94069804d13ca26ac41e88d517fa269c1b688a50456245c26882bf094a12f419f88451676115445c804d11fe162c29586e1159e2bcc57c8883144a014c3ed8457055500ce02680bf067e13442ee8a7901a6211459d88ff116621ac0c1821500b200e415583c30066249c12848bb967623fc45d471b908a094c3b28b3b009a17744f2883d11aa2ff44d3822b09a20afc22a833f06da034c2c588ff159e1b8422d88830afb019c533457b8e36196a129c1b10366134415685a30939055e59c8689062905562be815702aa15ec1a68253043125fe170891d80b626840944457924e115a48bc4b70ed6275a488c9e5156102fe20180be91fb0b6430d48b588821ba2422cb390d122de23cbc2f105c91d6e27283d5148519d66df8dc105a22b9416383d512390d4e463867486572b841a943298eba3312026c04d06de2ce2026c4ef00990a06272828104310136326804c84a702340624251808a26143b940c796762b745d3404d809a031a0a4c8c50d2d031e59c833f0bba1c4c15f805b0bba137419f83c314da0d340658911018e25fc07080a30896275410c886b006a060c156404d96720cfc48b8b3b107e238445a85dd09a2032c15f804d063a12dc01c8bbf103e0b843cb89d713221a1c34182ad028e05240c18250809b245c59d883f11fa032c40f884511520b8446388b911fe0132128c7770abd013626883a30bba0afc19f8917167620fc19388bb0cd214ac586875b15a62be443584a10ac6060c2938bcb01c2101c156832913aa0134195821904a609440394bcb867e17742b182bf09a2129444184bd00a60aac1dd89270f2123f62ee8b3909a223f402d8a6d15b3016c59c84d113ca177415f833f0e260f0c488c05b167213443f980cb069a1a1c34184c912fe2cf405183d9043123f648b8b3b167213444f2883f11c2244425284b70bba29e448b8b3b107e2ff44d58b39057e238426889a713ca0c9c48884a5103e22a42f984bd11fe0cfc2ee86e10ac6289444187db00a60fb415548b5918a22d222ac4550f7d1a5e47e86968ceb282433a414f8292053c10c49cf967620d44e7467595b219d25e3c0b704f52f1633c827a8d3b23143ae869c977f08641a18053078527560d989d49777))) (q (ReplayFast.packedGroup 6 0x18422446bd970a286438486bc90072c8c4018b66980f23ac3df828c980b152452f837305512ffe59d863306712fee04388fc97f305fc2b6855c97eb140c435480b9082034c2c847ff90162f943ff496d8bca017c4b682a897e7034c17e4bf189aa04aa5f7c4d5019607e25ddc37309492d7676d89fb1db92d4e59d89a7139d2cbe73a82650dbe0f344b74a3386e6272a517c79d15b11a0e4a08682926705ac5dd48f587a2245a154c4d10551226e09a803d02051e3e11685a68d272bec3494739896e0d6c55d46d989aa100c1e34537966e14dc33e8327041d1b5e26c8a2e8d6b04cc51945ff88d603a40138b368b8f356431d8be88b1b1ed454e448d967212f420f41bb8ad615b41a684d50376245444d447f8b8e17445a2434192661ad217ac37314f6163452f42998f82237c3fc429795b2086214ac8830ac50a4619a856b119d099e284873884cb1b5c36c87091d0106de59c84d901960a5a08cc29505320492064c3030681025e59c83f9176d0096012884116c100960128b391baa2d542788cc5060627cc5ae84051a8e331409d899319b22cc4181824511be2ce4065824b012e1e7426c88411562127425d84ad0c0a1a1417e878f019217942f18ba90ff235644878341091a068c3bb40c9812e03240d48203042a0cec2ac40c9998a0c0c6a385cd13e60b646d48d59068212345a982671ada0b7c13281b6804b2fcc4f98b3116ba351c0128d59068212343dd8b2317de032466c813b052222fc46f88410cd903260128119167203241b88b7b06d5032659882f516f6032217ac8df0002210417a82fc81bb1a043428b44804b2ce4598847f06e6237c08c88410cda0b843ab804714c203740b88a7b16f60094397447f89e2046447a805516f62eb459c80cb081e136449383c702ae17fc340868514c229ec23f87c291eb21045b0429796721e743a58b2e82332cc45f8811916f603743fb8b3882332a4c5f88b3909b2237c2f2884116f60cec51783b71ab22fd46a382711ac62ce45bd840f002e000400a88df09e2210408c811f078e23d430282fd0cda1d245f98dd50b5a15643b1834116aa0a5c411885104cd2fd666c811713e62d7409d897705212fce1818b6319892fc602b85e51526137419f83b706e22ce25f7cd95048a36746ea8da91b662d545b38dc897d72ce438e849c88cb038c074846497d3358c5cb4b5d848a37545ae4bb78f3a280a388c021004600743188b92873b2edc59c414d89760e72082c10506ce0b5c0a6871085cf0b9c5a146999662238434c46d38bc61b4a5f3cdb71b992f8656c888296d724cc5b5446180da01f423049bf952626fa3e7c8030f9d2f7e41f867295cf2b9c3704bdd87de101420489bd166d28be19d8a2e95bf2b7c59d4a178cce285a4d1c17113451db631883608e8328dc13483cb0ed90cb6189832c8aef1d0428f87888ae7190c3dc427384e615cc2bb890c97b727944ca831497b30d8c59c46839e861c0c3414bd78b8e159c4674bcb897e2f2c0108906931f05a400b8b7b0c6601ca215c42b166d0da6250821886c3195c1b0435d91be263a0d7c02100460d741a183350ba628e201dc1af06d200ea0ebc87f03ae21da5eac4f10eee150a566cb31106a22f44be43fd934e0ff459b40bb81762b325e9cb3111c22aa25ddc24509852aa64148bba949f2cec3428a4e8f9f1f3c554823497a3210440f4adf94522b7a34bc69716612f3e59d89ab018d2b7e56f8400979b12cc4834bcb897e1faa5e2c26916752f0e27785d5057e128448c834d177f013c0dd4b0981a62ce425983e088672ce41b7843289f3085427c8b08975f190c3008672975b137419f8a2e8f0713bc3c14ba78cb213c44ba411182222e8e06588ac973f210430b866e972b210441a87d28b2f2cec514859696af2bec4d38a2916ad2e4e27887ea97230cfc26e84668fd7086428687ea970f1f040c3887696ef199441944ed8e9e13b25bacb3b0a021a244cc4b3f8b6612fa483c34d120e0862269c68709a5293652689589437135450d44d389a60b923e9c2d90fa52cf60b6821f14912cae59d88d513991c3e19f870e85570dbc1554b0f94d22e8c128493d8ba21dda14ec633053a2cea12dc2170de2096a160c2c11ada03341388d47172a35ba3b3c0d30ecd0a3e470828e9207249c49e42fb92060bea0a4c14916612c165d78b309407280c59c475986de1d6222ac9e508a913262648b388d3b1a745984acb8a122c121a2c34516610f8e1f18b3a94872cac598451d8a3a2cc2358c6b11661196e5c38b308c5718ac59d446f961e2cea200cb3b0ce62ffc32d435994862cc2127c401049d0c361ac830c811f023c2374a83959621fa1a9ca8306a51d2e1b8874a903f207c598454d8a9a2cea3fbc5070fed19564d486548e8b26a43a24b23803a006411a4b1f8046007c11a40f9808a03e236dc5430db6078a041c1330106238a46cc8d916612c6e53c8a60960f28a44e54ad9878200c41db45658cce15922bec57d167529b62f28a648c3b2cec5bd861c94cf0c9c2a249739e9e3e0c58d48cf8ac62e442af47eb863e15123aac7c116ed1b6e47787ea8da32cc441f80d30da110c60b9827a828f25cc5e181470a1910b65ba8b30884b1d843aa86db0849022659b84b3011210b4471843100f6233a216cb37096602242164a4d97a6255250ec92f1439) (q (ReplayFast.packedGroup 6 0x1f0419f887117ae148442082930512002459888e51162202c3fc8a5314b2207c4bb82e10362051c0628ab50202264446480450602083440a452196622ce4268836f0cca061c44e84ef10d61f0447287f914ae14844558b3915c220d43fa89cd080227943ed4521966e148459c44e38966138a00ac017002a1e7436b49678c722d32459c135177d1e962778ace8897259c4b1895888330dcc3d241519662178c19f84050812016c26e898f083222cc28582bf0abe2804065856b08960542459cb3b1166280220cc98f080a2cec2f1833f08120ba41788a011166142c15f855f13aa032c0a68418931f060c3a582ac86070c0c5cb8b1114420322439ceb1166e3cf4439496f896a0dfa498c82907bd245e563823516dd23a65508a7f0c6e0aec39c48e789661c9a453c227172d2086268835b104122961138b6e912f18fc50a48718ba6233a40dc05b0ff11e4e32b833f08191de632b88e68edb27b4408881a86eb0cfc26e83748827104c1ec84e48eb72a745974413922e1d6a1bac375082608523aacb1f07651ce66d48b6e8dcf237c43b4357863a0d5a182cdb30609045e08b8b971622288430a46d98aa2358c58885c71a8e1852365c4f916e6351c31d458d8d9616322ccc5b70b9a1b34137859885f3154417c46d19d322c4a361ce9916e11ace74c86e68d5f3a5c5b84265936a0992352c9b51d051a7e4b782648cf725bc74146379b962d52160c2c11b4118661608da280170b0400540cd819a36822e6c0cd1b4516de066800a8a9f264c35944f99326367a181c3030b9913b618186c2822f045c2e644c18d4a30121fdc01511490d765db8b3886532aa459842e586ba2cc2009c01309d9096e508825a854f137c172429986de28ca13cc6d9167109de0c1829883370fcc3b6417383362f3a0aec1a702b903561b983fa8117035404541158a162e7a088c00f131d03866ea83030d86033466c812b027626840b982a710522a7427c899307be351a063c32919b100ee5988835007622f41cf88de80772cc441a803b13e6045c1818cd90c9e331201dc6191a8e09c40668dd502e60a9c54e84f90076034c358403b8c6e2cc416c85b7008620d401d8b31106a193a01dc8a7166e16b435c8bd90a9e2ce425b861b0d6e2fec088827704f2045401d893109820ec42818215018e038429e46379662237c6a38cd90276264c6628b31106a25da30ccd4704e2033459888351baa2d644f98173054e2a7427c8b6111be2aac662866d01a6217c42e885b114e1de45988aab106a16b447f876310562a8c474894d14bd1636366858c8b93249c3544599953a0a9a2c6c58d054d14ee549853a85db142c51482ec8aa3045c36144f99b46367c57143798e722ce20c3c187140109be6d485eb17cd05ce0058da30d9904ae66c813b05f1039659888e10d8d037e1fb876a813f3b743e58a050645019659c89e509aa05cc4ca849d1672019404f8173132a2cc44d38abd15822b145fe89e5073a237c06f8b390eae05ca06fc55101be2ce41bc837709aa02bc05488770c6e1f0427c40df95ce032c26a812b01ca037c13745518196135432e80ad0256039406f826f84de19ea219c1bd11a905ce59889a716722af456289e50b92179426a8657151e0cfc22d80af11be21dc3e084f10a4502ae369883c813f269c59c84d5157a2b144f282630156027c56089270d5102ae5ed85c90cae2a3c19f85e515aa116c057811b10ee0aa43e0879d0a12148a04fc2631672135456289e5132a0bf443885010cae1aba032c06513562b142f9406580ca2cc456282fd11c10196598806517c61b445988ac100ca02ac4ca854914f62b1459c86010c1e184c2cc8be301a608ac4d38657157a2794250809f090a249c30c85e515da05cc2a887a3086628920b9c3970eaa150a04fc9a70cae02ac30784a116622b0403289950a9229ec59c86810d0a18043098ac50eba0b4c069822b0b3227940b9856d028e03f407d803d006e086404f89f50d3d05ce3c484330e5e05cc33b87c1072e17942e446d1937e1efa2a8c5510f262e1a219ca7b007a00dc5388215096a027c10c40ab93ca019456080aa85a70b8440f40ab95ae034c354843280cb2b144d585f313ca0b4c11589e5134e2b1459880ab0cae2ce4268833f08b6184c3078601132a28f42e482e10bca158c4cb888302e22b64032827c85a713c459c84d10cae0b4c1e386d085a70dac1b88b7b0c4d02ae59889e5134e195c59c84d1067e116c0578abd112e08ac055860f132a0b4c418879d0b9217943508ad9132e220a44bc9ab16b502ae11586571672134419f845b015e0b8c05582d38f7e0b4a0aec18302b9166656089a713ca1662357c7570c4d14ce35785328b332ce426887f5112e0dcc5be89270c42183c30385e50d422764059855117c10fee2f2859914c1022e1fd808a956b131c07e40a789b2029a216c8df08592a7e55a89768c6f2ce40d68a9f17d51846049863702cb09240b243b1894a18441d840a780b6029a2d7c015001a2dec2d7484b86e6280a086c10d16711fd659c8405132a1fd2172c2f10ca61a1417244b1909621fa251cb390d0212c4251446b817a130a217cb3708d610ba213cb3909aa109a606c6db181703ac29e4c09967213442dc45238cae148a1b0c40506c12d9e2568246943312b40748246914b1dac45240318062) (ReplayFast.packedGroup 6 0x19e1f1806714410bfe0ca819716b50ba6010801f0032032c5e641438bc613740a1815084a714bc5ae8252854f2cec340862d0c490a9602a8b3b1672195c202874b02090a3e2028b3882bf14240af428995262e3a07bc4b701ed094e40888ca83c32cec202835f16f62ffa02ac055030d066e20284090e4103de17f8b3881bf13441d1405580aa20d41ef40558cb60784255883503c223840cd8b3716720fbc25987cd00aa0c8c3b7873d02fa199c500405581ee037c7c1841108a23b1c6a38271198a0c0c6ea859900aa17341378a9d165e3acc22086e91cea3d641298b3707de12cc2688a711776297a129cf2d1dde043437c8e5d0d4620620f0c19b166e11447638d4704e233141818dd50b3201542e6826f153a2cbc75984410dd22ce473a822706161e4c1528b731cba204c55386af1da63b9c7c18f59082200ac33385971e5a0c3c40c89411dde0cba0cdcb3903360cfc57084ab0416134441a86e108b601543c98669107a26ac11585f283372b846a38271198a0c0c6ea859900aa17341378a9d165e2ce473a8cd90f260a9409d89f51cba204c5538e67051239f4777805b09a2032c45d8f830bc620d47ac8ec7082200ac33386e10b2e142c79682bf0ede1a0a0a8c4f10d4d041619f8ad50196016c26885e30da60a9c39a898d0f3a265c3238883078622cc1ea83d905d2037425440f781a60a3a06fc3f70e96134419f85e30da613c412c865701661a9c06f821513a621842b38067020a1a140cd405580aa12ac2e4405582a22ce40f08eb300aa3e0c09d84510822351c1388cc5060617341378dd5153a16647ac8ec719b200ac4fa86671026165c13280f71e5a11041de86e91da63b9c187881912823bbc19741e184a612ac0f0425395c20fbc2688a8900b60cfc2f1883500561b84501850b07360afc2d5893a80ab137402d833f0bc61b4c1f984f10cae02cc2068a89061200f42a9839b00aa0fc410a415184a62cdc59c8eb102a212ac0f04151819604ec0a88f8315c210446a38271198a0c0c2e6826f1baa2a742cc85e3106a3d647638cd913ea204c13284411dde043472e89931da61bb401586670dc2165c2858f2d057e1be440c894111be113c3bf44ab946e28d431141e182a21d2c570833f0bc620d43708a0115aa1f6c0be81830f3a15ec3a783090956149c16985488057016c26880cb117605443a5833f0bc6280456a817d03061e742bd874f061200ac255852703761a3c28f81fd03c1094e59c84d1067e178c369840509e2195c05986a70fb61a3c4418253007a195c12c84050e960cfc2f18ad5054e154c3ce83d517121ddc28f852705ae076a105c405081219a2054c0cb09aa07e457088350f7223b405484a1009e082c15f821891af22dc46b4a8587de13543ca4683970a1a0a44acdc1112a36fa52cc02300421dba0cfc19f034228c20dcc1b5037228c2529c01900361dba103c263104d02a6065883515c223b43dc84a101522ba43c481bb040e07f43d140a989aa032c0548b49108a081c15f4a3d966e0d44395474389de1f343a14a33967620d456f40f79cce03dc72e47938f26263a510c6d305c5285627c8d4707bd26fe4df8db293eb13e46a388bd16491cae39589a911b527ce55082ba93ab1af475d424f849e0d72453cd63114d274641a8b3a937f089c5b949b5970a1b0a195cb37134e0caa28dca710a36297a4d7c9eb0611136e32884db0f2d26863c286ae9327399c1de499196e62a820c3c665030d050e2868143028110661b784188c4b195c2788624931f2eb4369879c877b1a941de42a5867e1374152498d8cae1cd42b14549807a263401e801d003600640ef872f035629ec2a4498d8b9223940258afc871f29ec1c748a18bca174c52e47178a1a1e92327c64f11ca331438b8d47060521ce295806515a11b464728cd88d5f165445086d085770aec53f46839e7a1abc4398ed308a21bac77386f9065e1a0a4b5cd9511d1191632886451689253626a8b34926f04cc5d548e78bd23b1c767489d94d22a623bec0930ef90cae1958b3686cf0d9c1f78466903716cc59e467b8baa1e0a324c6630cce2f0a16ac4f1094107c616a8101156a01140f843759546274203ac5d306e9014e111805300e917761378d950f690c6e59c84d1063619242ee879c8547399c33d429f80be206a092c29f054604920f3c2d902e216cc0d581e690e319b44bb896a908b13544c648218e3a203a40ac8e7166d0d1659888350689170673485c08abf156c5e4855e817b02f45e341538466054a405c5b311dd1e1e32b87868b370dbc5d642898b360a2435947cf8c02180c24e45c78606171c6a346f390422ce236cc33f0cca137454246d7815a2e42330c94b129a22ba296cd590db1148679e86f310e50f1e3e78b6e877b165436882898e1239f2106c3bd17620ee20adc4d9126d035e062821480633ac44e08eb280130cfc2778871001214342e9803116620cfc277887100121434332886b0f82061c2e988e516720dbc26889bf15b100c626e805100620dbc59c4031878600c40658b38809716cc296402b809600aa004c08d1672035c0048b7481af2ce433084d106de0294277833f17ae056c59c84d10ba613bc38782ad01ae015c45d415b908a032c09e83c7094a056c46440c581ae26ba004cb3909a20dbc3328187113a029411684ef10d6))))) (q (q (q (ReplayFast.packedGroup 6 0x10be54987fe828b051429944099ea21022054c42d085e27cc43680a8885f0aec216cda91b6629fc27b88e8884f13b42e3440d96762bec20644138f3a1344252440d934e198a01cc03910fd10261de897287f700ac59843dd87ba1dca0fcc4d503f10fce17f82f287e33d642d043e39ea2170a1efc5bf12dd056e065815a87b3089c5f443d79d9e067c5b44177844e05da1d3cf31074d0f1e6b18b10877b250438143a792823d121cdced51dd10e3e76986ec86c73b4c774435d8b6e1b3a005c00b0d9d0d3e2db86cc8647002c366431b9f061c1a187cf8308a50bfe7c186be85f33e1438342eb9f0a114a16fcf850d7d0b4e4f4876c854b0a9459c414382862cc2143c82911ad09e63278b3084df1cac59b426d8d0a136a12ec6251675093e2d9838e82e71df459b416d91ea104a070c0e11661004e007801282bb0c3c59841538b76054a0abc931166104962168b30815302242a740a7832e05ca044c30309f100ae01580a701122cec09280a7011202a4015412591fe20d417f869910ba1d02054cb3b106a100442f881e814f02a40448b3b106a00ac4178afb166e2ce4065815b014e0bac26c805b024a055c28584f513ee0d72054c02b011202a459d8afb106a1d24470887d167620d442a8851080223fc34c40a9967200ac044882f16762bec41a8b3707de032c14e8093085e10742218445140205f4422408982da2ce40548089005605742a6421b9a8e0c0c4b88cc4840f230453a899e82db02a40b688e110520efa0b6c657167213c412c802b01521d24470882902da1a144e485e30e961b4c12f81510f822e1c0a38a8313c2276c103885310aa236a103c4b307ee0c8a0b6c65716721014278802b01521d24470882904be145424687c1170e2a0c4f089db0aca19f4426881e82bb12ac24c4123924e048c10d40ab848a18cc14340a99672032c05486810d0a13642f181f902a214340a083d50d7502a659c84051672032c05584f1011200ac26a865705aa0b644cc8627134e097405481a5170102ae0558405167102ae53c88bd09e22ce406586ab0bce02aa0abc5e3135d048e1b286e2815713540fc89990cae0afc10388b306d102260558b39166e022441488e100561d244e480cb024504ae27481a482470fe4259884b05d209b2044cb39166e0fe406584d900b6145425186850112093c22484ff04e624fa044c82901562cdc79687110cb610442788a231cba2ce459b80cb0a2a37542f58cd90aa216dc6d486cf07d61a141fc81571eb21364251813b09663acc7778cc505d20224488812b1cea2ed42e68a1504de09e4409869f1326399c2208e7d02ba3a24745876f07ae27ac0b6817d024505765c28ebb0a423e14309860702ba0b7c1fd809684db1c44278863105a62a544838bcb0a1a05f40d28a7b1116179c1a7856082ef0be45cb4143917a207a084caa5156102ae32d80ab0212249c5d6410984da0d8c59c8109097a02ac4848a710bc6256419f889082132ce40158a3302122ef40558ab082132ce4055802b146613643a5849d04ce0d52055c0ab021200ac136874506e60bfc28d40ab96722ec41b9810904da00ac1b1890914e228cc0658143008a0f143b984c714be2e3c285896302ee1a04342865705be02ac4cd41439672032c5d8836b0056178c519831b0976122c24384db02850c6e084837314e2297c2858b3901962ec401588290bc628cc1cd86810d0a0c6c13986a685bf09cc2f182df02fa1f2218dc97f01f5050e369831b03f2050a1cdc02b02ee28ca1b1cb3901962ce40158a3306c62ef40864363805628cc59c835b16f10d7e22086ea86470fec10a426d8646142c3268b39005604245198b3710520fe4501836b06e61d2c1918a291802142c318826716f629841ae838104da1fbc33380af0dcd022659b863105d20fe450185e3074e0e6c35d850d0abe05f40c1808906b90c8e59c802b14660c8c59b83f90966099c3be83190ed50c8e59c802b021228cc59b8a7107f212cc52f837309a21292187cd47022e0c0c46f8cd90d8e3312084cb39005604243448a3282132ce4084802b10522d5c5ba410982122cda182ca970ce10a9e5298b28854b0d6c25742799b5217ac182419b96720ddc13c410583362cda07bc3270a7d00ae0158acd020900ae59c802a806b086419b8294805700d4015836f101d00ae01a8b3901ee2cdc25983ef020a20d401588e10356206c3e682d305fa077c3a188ff142e10ba07bc10500562b8401a8b39106a06ac2ce84ab04161b84250881b05a6077c3ed402b806a04144ca883500562ce41b184d5019603dc1d181f913ca2cdc57082a480572ce40658035176613541d18105166e20d42cd892715c2175419f802b11221b843dc8a55146e1ac42198772854b06ac40d84ef0f7219241b4826314821712147ccc50b51088e1e38ac682132ce40658426820b2cec0828035051e140432b8260820b00d459d86891671015626f879680a71bdc402403580a6015459c80cb16762ce45e98657080a1f6c2f181510a1a280408281bb06e207f401a405380aa2cec029865d16721934369833f0a0e13443a5883280cf28ac262405380aa2cec32b833f0bc60a94470882909e2054450089eb0e261f0459c84d1080a20b4153845b110602bc440888b00ce088c2b38685028e00f40298109168a0b5c2e281fd0601) (q (ReplayFast.packedGroup 6 0x1a7466c45838b061614320457389aa0fbc54a85728b3b00ac2f58ec7166e3ac446d858913f6139c19f894b08ba39740568da90e0911ae31985ae816f02dc235403581621f22003c00715f61fd45578ab91672082c268859d067e199c20c87f30c1e29e43928a6d0b8d001e55c800706e622843338ab9155e2ce41058bed0196001c1b8836b16f613c43138259006a0542327cb37096605ca01ac48b0d0a051c3e28b60800f2bec5578ab91672082c333859d0fea032c19f84d10ee22af41d187f307622cdc34086130c1e1a145068b31006a2cdc16c8327090622bc31087ab040e001a01ac027016600d456c85c88b3b2abc55c8afb0cce167459c402b80562cc218bc2d900860c5a2b0c7d10c5906e659481b90ac118a60658137952a12fc31885f881d30a2c09c8137111a243431480e8875f2cc441a826911b20ebc49a45f985d22e4a13cc52d04f233622cac9a10e1216521e6c9b5079a193a079c0f30bf11d06414897a88872da422189d48e730cbc0d0c5c3034118b66d48b6913aa29640dc862c8d531aa451a88f28177010c06584b705b22d2c31986b51746076c18e80bb0a851afe45a86be8e530d7c45186f9065e1bfc56482f90d061ca2395cdd50b2e196c662472985be0bca0d0c7d11d8e068214ac66517f20a52377c03d15b2122c07d467f96da0fcc1e68b688ae71f7412785728bf3199419b845d0bfe233a1ebc9e513ad0e6645a859507ad0cd62f7815082a716ec19a83990bf2054c33f41c98ff229440e444a782e2076a1f8c7a107e22d121d6c3ad06110fc62e58567072d0d8e2f7830886572cdc19584cf1d8e0d8c1f84253894e2f9425382530f7a1ff437784ce8ae712fc5448a770ae62a62291c4f109ba0544291850d0f821232382c13b19b235643678a7f1326110437c87050e211c7e45a899307af1be40e5871e83430f5c0d083628e3f0cbc38847138f82136a388cf3d08220c6a338c5950ce1167e4ed8ec689ef01f45c8400795162a443508567000d0d8e7638eb1166e072c1b184f70b3d06be0d785248e17243c15747078f821e0a1ebceb113261f447588b3703960d8c1eb84ce8e0b0cbc0e583630f9611ec7678235057a0fca381c50d14cd1bb603387fa8dd716cc0b88c0d0f4d19c63598b690ce11ba64ba83088dc7104479e899306be1be418d832f11462da433289750edd19c62a486708d9b109c6ac890b0d991b866d48e5d07e62da43aa82bc852f03c414b46cf99b214b46ac85a90d9b15e44368b508d9704ec1a0446d8ba611b21e7c5d3067e28e2123c3cf048d123645d848d1229105e56c83088813237420b439b9146239c1cd42db9ab2351c16d43a7874e1022111ca5903721aac11146c796d210f63558ac687c729fc40182ba85b7240421e8edb1dba1f2c3628a050b9e0b6a198c33107c51b0e19183d987b2186231bc68f0c310aee4c882bb0e7218da12bc89304ad1aae52c8a5315c91a8e19786a288a70cbc0e5836308a61aaa35fc1cb0ce11a8e27086a28cfb15e453f43f19d9e0cbc48083f08ce31be4197831a881319f4208840887e717044ea43bd8ce2298c1c7431b95920ef418d868307e50b4e1a8881705a51af648086ab8b82275476743f195921f1c7a7870507e21aaa359c4510ce11abe0bb89be8d5710a41ff82f28d4b15342ee46478c8e0862351c0f50e0a0be417982df08221a0a34ccd950151154e2a98b3087b313b41ec84268d1f14b42a888a687e33d4c1f8430f9ea20c3a175cf5105d51a0e7a883f08cfb3cc4385467b9cd21a92214cf5908510be67ac82f886373d6418d43ff9eb20ffa1c7c6b3071d1106220838e8ce31acc375408981122b8a334cb7315c5193e35e86c281ef190c52380f68153193c054465d97422cc22dbc64f0b6d17864528340850f0a1c598426d8bc209b2327c1770d95193638f83668c9336544c388cd16d503a607483848c8f0c742a345618ac20c1a316cb65057905de0bb84268c4b0cfc2688b768c47007c00d817d0cf516d62df84be8887110c2da45538d12154a2e3cad9016600d2253c253094e237440045c39d8e11440e545b7844e25aa2d5cb3b0cde300c33145618ac22ca22d0c33f15b1167610587da828b336459181448b2f13b418185cd01122b8c54e89930b2a110c17d4579811236ca1fac3f51749159646f844e892b067c24a456194b22d922a9c06714e222fc2a98761143a24bc5c787f10ae1154e45f879f163a19b4582875f145a1ecc3f48b8c8897112c3a3454f925e297a2a4c451114503666ca8b451602068c06c45338066351a293cd4701123654054452186de21ba28fc141093d14262df89fe80ab1754343865f00a903ae2dd853d0a8603ac2bc82188a03143428082188a0f085c4c487bf15051406507854489ff03742dd8bd480b3178c02c8371055113e62d88716856729fc4d0428385660a0a27bcecf14a62da227acb3909b20a92034c799025a01b4034827a89d3370453f44df907e237c4bb44db8bca27f44ec405d80ba076a262c5e50d4214643a744af89ea262a255c9e5134e2a3a254ce75154d128e4218c06893316543578a5914a62b9453f448d84c60a7a04fc09f1db511162288445166d114e6ca87cb08f6111448b442d9b2a109c6ce8d591a8e03242164445912a277c3944289924e0a22221ca5903722d92219c89912b5) (ReplayFast.packedGroup 6 0x3bbc19f845b00de0434057876f1cba0f2412988510d310e7e1a684d11cea0ab402b80c5117610ec3b785251db639741cf43d9880e2b521cac4d1067e097c02c8183055a20f422d435793421afa1a1c06d0d91037e06f8b3884eb137413a891504310a86029850b0cce21ac3e0886901de2fb451b8a3514ae17cc26e82a101a6123459c821900a20aaa150cbed03b103be1a18afb00a60cfc2b580ef072a142c333846d160e2adc2b185e5163617fc1ab8e5d0bbe172c487847b14b239d40038ec705422cdc75883d90f8618e431e8b3101a623fc46f8b391dde0a7c268890d08920e7a1ecc50b0cce15ac23680ef067e158c2f28a6086872fb40ec42a18042008c00e863f0fd5076659888df05f903be59c839515f611ec52c80050042008c5568ab70a16014c19f8e75000e3b1c57c8af30cce13441ec80ef068603c407389d308ba397423687c90ac6243c59b8eb1015e0a842f2802708123bbc1cf88eb092e0f2440681d90fad0f661b983950a16014c19f866707820e342f2805f0ad6243c3fc88df166107662c481d8873f26f47968da91ab233642a8852d0c6e02242ee86d50dbe0e645538dd515390e56285866709410e3e06687b517ce24745f44387954e0e621bbc4f30aed0d7653f82539e5a2a9c7638252820b0fbc08243378f52248a18ccb370632205218bc3771289094e3e889b5071e1be439c8710833300ac7638eb102d636a40c3416b8546165422086f908a61c420a0c3030eea2d446ca83d9019102261ae834f0bd63654066405381122ce4029836e8247261c466867c80a72cc446f8bed05fa2ce404480d300a60f8444784bd02462fb412a8b3111be2be4579839f14f222e43f184568247014c5848b3701a6048c01e82b10331048e0298089167207cc2fb84d50939014e029812316721224044816b05b210e40b8814109da202a0a0c66715f6022459c8485091216cc0a087da82472ce409183ef1435048e02980d302462cda0a0c21908ca1c5a02ec2d9007a0174456412382e20b6459c808908aa0e740cc85f71015014e59880d3011210e459c88df072a014c59887630eca240a029c4d50b722cdc12980891662034c59c84d50b722cdc5f6825512fa22e4226868703622be425e84b7095a2a4c493891b0b16014c53c87910ee62adc5568a37146a006419389050faa20e43d288db028215bc3f3869b0c5e048a129c455033204d401e88ac846304d401e82d911f222b425e88ae82d710e400f801b01120f9459b81990cce02242778231132e007c00d850d0aba243c1f28b370c4616cc0b582d900462ce459888df17da0abc33680cb0fb20ac42c984348463022400f801b07ca2cdc59888df17da08c412a83171662008c00f801b0112237c5f6866704a6010c044801b003e169c31c850d167206c40b582d90aae0cdc25c847e84a7094c3ec897c862f066455b897d05fa1c5445c87e30fbe11343b98b21040108c6044801b003e169c31c83e5166e2ce40d884ef0cce0e1c04d82310fda11fc18b8198870f02240b585b305b22ce40f185f709d90cde59c84b71662237c1ca8634862f2ce44f280cb0991095659888c712f9014e549891b156e014a0fbc4270b0a14b20cccb390112199c0cc84c714160b6427780cb03ba143423641dd811a04cc07e405395f206645038af31412022459888df000e2fb4333897d05fa22e4522841501a611345468a7d0d361c845468255098e2ce427781b10ade0c5c02987511002077454688010f820e5c26a858283bb017c37b87c1121e0e5c26a839d0ba222ec2238219025a1244534405389de25a448c87c100a607e20ccc0891662237c5f681dd12fa0bf446388b9089a06640fb85ad0ec6240a0fbcb3112fa237c17e80d316720cdc0fb89270f2107760038bed0e42077219bcb31118a0b8446f8667064e241418e8337045a07e43f38122866f13bc28687170b0e249c40485630faa0cdc129431d944e13e20fbc4ef118a0b842d884b7144e13e418e838704322d7c5968a688333034c59c800717da06645408909014e13542dc881d039a20e421941f38b6621920eec2d91672022459888df17da199c27781710b6606c44bb80cb03e62fb459888df12ee2ce406582fd011216cc0b884ef15f6199c19387170a7a023458688fd03ba17dc3ed41dd845a16cc0b882d911be078c0ee80451526249c47f8a5517de254c431836483e707cc59c85f709d907ce0f183ed0baa07cc58581f712d2134c5e043ed97da2cc446f82d9134605c404485b303ba01141f68a9314aa253c4038b0d0f1e0d92276cb390b4a168c26a849c87cb18fc2d343d98056356218bc337094215ac385425389de1e0c48c87e08407010c39d831681133bbc59c8125198a13b40448d95019a2cc45f688df0cda0b8417e80d3152637540038afb1d8e2be433385c9072610e44938391156e2ab447f8d471e5a29ec53a8a6b19b20c2c1818171027615cc29387b50b1a2cdc7588a9d04ca067472e899308821be4388832f03961f2c23d82530e5a280410181e2833b198447e408996622fb446f866d05c20bf40698125198a2a4c6ea800715f62be45798667005621740ab8a43050e217c2e48439124e0e446ac8d47156e23fc7968a6b07b2336407083e502762ce4777808909aa15cc54e859d166e2c540ce826513f2248c17d4585998a))) (q (ReplayFast.packedGroup 6 0x22c08c879d00ae0d1a018c093107e0b64003863f017a02d404c80c11672032c4ef8d951dde2c7c00f801b1b522dbc563867b006218fc0498eef1672279427a8a031cba1d642e08f2d079a1acc0b786f904f61c44165832f10f6278c2e140318afa198c2d58115146e3cb4076889d02de03dc72e8a7b04f6170416583cd0d6621ec37c81d30e222a8c19789510a9200c41f940e181c2034c60440e1907e076204bc00707fa0f2c5d784a316420b6415a8430807303bc2858dd51dde2ce405f88df1ab220fc58f80070cb61ac45148a35146e23cc0ab8279019619b41438a43198a3cb466c85a901c2351c30c8b3f0b6a12fc2b6813b0cd2397453d82fb153a1a7c1c88e750fa2025c2858a290b6a397459f80bf097e29ec1c88e750fa20a8c2b6801b003e15fc7968f3d167220fc0658a371dde237c0038193125e06fc0de8b4f0bca2a2c54880f10ada16d446f883f000e14543188ba70c0e15143e483270f8200e44aa40f1872e08bc3e0817f10fe075c4448a31039216240ba409784d208a40ea81d30236145404b86130c0e03c40af411b8546006c00f857f1e7a08bc33189cf109e3acc43d86710db2125437140f1810a1f22077c0ef0fea13c4310856d0bca1a9a077c007107e19cc46f885f0cd90266058809904f5030630b860b0f9102fe05f80c101a6302205fc63f167220fc00380bf1452132c501837315d902fe05f83fb01262ce425980c101a6136441f800702de03bc501841f01e2142c2f182be81e3106416c80bd04f60e8416582c90a561c9c1fd816f112e016c43d80af024e266c178813901e2144459e820881e3007c00d80eb0a86056409840ef87de2ce2076cb3909b220fc00382a50642132c2858250818320fc46f82fc817f0b6431f883f11c200ac04980bf000e02d414d816f04f60b2c43e878d05f902fe19f802b02fa178c4cb855b0a16024c41f800713ce0b6405e4007800e2ce201ac0b50ada05bc04384c30e9e00d203fc8b10e26258203ac0bf07a219d2029ca01030605f42f184d1067e052c3ce8be080a318842f28997082d001e0298afb00a2001c333833f09a201d422d811f0552179415580c10c4101d63338afb067e0f640768075001e05e45fa807e80eb014c57d84030cce0cfc1ec821500a201d428c85e501821882076cafb0806014c0288667067e0f6406080ed15f60fbc59b800700a6014433380c10416190c570816900fe003c19f83d909a2174c1558bf514722b6408f809112f21172076c21500ea14642f2862080ff2bec1f78b370182082c56e8ae10cce0cfc1ec800f0e9e190c115800709a22fb403f892d11e501fe0b48a5f05b21f0c53d8a790ad601fc36d808509b6297203fc343170501463338afb00a60cfc1ec80cb01820dc43ce805105320bd43a7816700fe121c10586430a8615ac1a681250f8901fe19f83d900a20dbc19f83d90f3a0dc41b982f514be29e43a7816711420cfc2b1855901e2021452440518f3a0dc40bc856d0e9e1f22003c66715f6014c19f80cb09a203045f680ef00fe0dcc028805300fe199c57d833f07b21e741b88373038a03bc06580c1000e0bd452f8a790e9e059c59888a10ac615642b5808501220d3452480f113ca121c10589cd0c86013439180ed0f89014659b83ef0f2a2cc402888df11422d841dc866d05c22a1a078c4d11106215c028820c80ff071402980c1067e01fc28c85e50c4101fe3338afb067e0f643a781c5018201fc2f2862080ff03bc065805315f61344060833f0cce0edc51c8ad90ac6156454280f117c22cdc13a8219055a046c03f809108ba063c10541c581de199c57d8053067e0f6406584d10182174c1b782ab1472146456c850317ea2a142b18b3701e22f8413a8219055a046c03f809108ba082c0c7c64315c209fa077c66715f6014c19f83d901de174c434836f0a32140a077c667067e030407784db0c41063619f84c482eb3acc338414b867e01642bd40ef8cce2bec029833f07b203040bc879d01de1d3c2aa851881df15b4350862081832bec029833f1cea001c7638f3d17da199c28582a1145228dc51a8f2d08222cc46ea8b3909a23bbc1ca8d5911e607645b088df19b2034c662813b0d1e242c31b86c307b203041178b1f17f215b43348da90f922b6c3508a9d0d9a02c40bc88010ff20c445978dbf0f3a071453f83a3166e3ac426783568183199c5f68afb00a6142c1508a37146a28a459c83951ab22d8466286c311e6336431b813b12161a3c59888df0cda07640698eef09a2375479680ef067e39d4003834d029603bc1508a3717da28d43338afb00a6142c5148b39072a23cc1a6833f07b235645b08cc50d86336431b813b12161a3c59888df0cda07640698eef09a237542088f2d156e39d40038ec71e7a1f0406081851b5217743668a9d06222cbc1e483ef1d620dec096805104322c5c1a182b2818323cc77784d1067e3b1c060818d031e1a343ce83a304ea2cdc758839f094a1fcc25d81750d15052e2ac87c913b2052c43a829f0891052e6d485dd02960fbc758834d1ab21b0c66c86370d1e04ec2688411067e39d47638f3d1b5217743668a9d06222cbc1bd845d025a014458b8aeb0565052e3668a9d021a052c1888b2f1cba0f24129886709d10ace35f8dbf05650dee1f78eb11cea028c21d876f06f63b6c72e83868793) (q (ReplayFast.packedGroup 6 0x5c431982d9166220fc0038e751dde3564296812511be17743ba8f3d198a01ac54e85a901520d0434f8aa70fa200d425984c7095a2cdc75881ff09323cb41de86f90dfe020c1cd832f15921a0c1ff82f308523d3c3e3809914f20d4c45c8333013a2cdc777809f1d123a2c4ce86fb033e2cdc598802d11be13c441f80071d8e195c10580c10bca2a4435080b3168e15bc1d98ad304ad030659b80650446030453089390905027e767809f120102765948ac70c920b4404e80eb0ca20362050c74b002a096a04cc3411ab213c46a380991d8e195c2f489010e02027456381b8813b36fc6e082d1119a277c163836281333b3c480844505b5020e6ca80a90fa236a431680ed1a8d00d659c812501961364278800b0c660ec40ee829506d60dc42868b7b006a1f0c04c402d80162ce4122802d02b61364041863305b205c455f88ab04b205dc14182b909e20a4428685df0bde14fc0b68a18810728a459c80cb09b2002c12282d901062cdc0328add02e20a643e783b10bea09f2041c2450fa500b6005802d166e024c12282d90f5500b61228b3916622394319806b005a0d82035cb310cda20fa016cb390d0a1a04005863304462cc403086210bca13c4148865911ca091417081b3005a2a7c13f84d1067e1a840a386ee80c32cc447f81c8805b2cc441f81d911fe09d2005c22316722cc400580610d8223fc31085e500d62ce41118061166200b42598b370d8223fc41a88d9098e081c0328621103e251c58a406b867e1344418840509e2047a030c22316722cc40058659005a131c2598b37040e2b8403284ad097620d413f88d902b61364030806b167200b400584d902b6196425d827f0a1625d40418263025e1ba410c85df0b96101436b80ad08f22d0a041cb39005a12cc005806102b6131c59888350cda28a42858b3700ca21740b88b150c6629cc4f883270f36143a035c6210bca251c2f68483064e13c44ba82910dd20d34097813d08920bbc37e816f1366158c1d287ce80c31014547400b9672088c01684b3166e2b847588a23098e2cc40158f3d1ab220d473a8e5d1baa3bbc6d4800703b204940ab88df0bd6057413a800b089e07fc6628d470c32177447f83eb1e5a2a7466c84110d3e2a9c09d85970af229fc3e883bd0dc21be41cd832b0dfe0cbc0cf87bb15920af43418b2907fe1c0417989ef085100b659c827f005a13641d8837300c201ac4508a3516722cc441a88df0cda0b8413f84d90762096409281d9000e13c41b982950bca2ea42ef83ab114228dc04e890f04e6230c3d8812c80d72cc40168125106a237c3368a4302a20b8459c8b31106a09fc26c83b10eb213c41b8836b052a0a0446c856d0ad60d3407e88c3012a14342fc808300d62cdc10a812d00ca2b8402f83a511b61564240894704ed0276015842103a621e2030cb31106a018459c827f005a13641d8875909e20a544ba8259013a177c2e583ab01aa112453d8147069a03a43e4409d966222fc4ba815b06d6136414882870dd20d341d280a10259018633688de805b09fc14a802d067e088c59c8b3109e2000436088ff0c42179441a881f11ca0d1413f8559050e1f04146814b015e10142688778805b2cc436088ff106a207c47288f3049a196459c8b31106a23cc115827f0536088c59c8b3109e220d4479822b068a1b0447f862115162a442f2881f05c2239452187630b5a09fc46c809d1662230c0168061067e083204ec6e9122600dc04e835506d60cec4e1810e85371014268833f1062045214ac6070c12107a143cb310ab2061404e86e9118600b4030820c849b001c41587bf096102761708913006e09341708913006e0d5404e8214821f156459b87c100ca0bdc1d78677140e043a140c6030c02107a13fc0cb167109d65988007107e21ca135c03d144909a610c88b304c60bf212dc46b04ce08520ffcadd145221ca0fec7a3132e07f40ff892a84a700ac565846b1041090653c826a845f128c50842238c66265459c840506c21d5c26a849c841727740fa835084130b643754205966220fc0f7c8df05f90726561859081ef289c07b41c581960d3410241bf87d22cea0c7c135124106263e880ec830704d4492417f869a0b6407e417993762cea07bc03f161e03da0bbc4e505b224cc140417583160624173416f973a14320b3c5d30b41058626a82e90c99057e3f1895082b3356430a80a90ac1052e41f80070dcd03c62a587a680f72cdc03d89f10bda03c209cc5b302e2302c3d3413199b204ec0bb40f9949a03e2093c08d050a01f403684d6823f0cfc268870f145e0a5208dc5f1023609ea03cc0790f3217c408dc6431082198a08cc611042903e607c8954822b104c59c40f78b620dfa076cd9501d903c62ba80fc81df2a8c398825a81db2da4111867e81c3282c55a40c19566299205fc1ef08e102d6022877b126d026606a8308812f2cec003857c81172cec0038bde80af2cc4018cdd5167202fc6ac883f163e12cc01c8d9501260b0407081d916c20b6431f80cb198a03e405a84270f6a163454e80311baa00e46ca80bf1ab20b04070883f16c2331421387b5153a163404982d9000e18fc05e80b50132030459c80cb03b23bbc2d688ff0cde14ac04b8eb31d8e114437980df1cba0dc41b5875908321a7c1208f2d085a1c7a018c5a909b20aec132803102c2) (ReplayFast.packedGroup 6 0x135402a898502e61c5c4b388d116cd011e59c8279000e14ac05080610be6032c0fc804706e6249c5d64047844e37540158d951a8e2ce413c80070a56028403085f319b2045c06082bb0e66397413880cd069e0fac3da8a9d0d3e032c00d850d1dde142c02381711e5a066414e820901d6150c2f385bd00ad0306185812480af089c0158d950576066415f836909aa192c32f845916fd006e5988b3904f20b6413585c503ce29ec0d481a70036021c10a8015124e106a00dc0070a56028403082d90be6032c00c88f90182006a023cb3905b2024c25980470196226a023c27916722cc40cf800702e214ac140850b008e015a143c9b71382198a141c9b9138a198a140c0070a56018405085f317dd09e659c8b3100560b640b88b370082024c3e9863f0966094c0d585b303ce13bc0f983e504f6210429e879900fa001c193841d0996211c06580a114aa296c38683c50f021a5a121c0e10485082653d87c304d614320b9c1ab0411029e59889d1014e05cc5ad403b9baa0fac01d8e5c84473cb4208820a81cb00ac6ac83230d8618dc66280e519b1083e208822282c72cc40158d5902ae2aac6a380c682a72cc44e880070ac904de5dc8b38823f3acc59b845106bd042e7968330818f032406386148083010459c40c38676157a032c8df0a0d01060208279166e2cc410784f10c6209641fc84b301260b6432781710632047c20e85291052237c032865b129101965bd816300ca259409b86850aa60efc333888b00fa238c43f810b01861f045a285ef0abe280c2b385cb02a509e60208b3707f2184423587d3063209e410a420f80822cdc598820f0e820b8432d80cb152a0ba41fc884b09e218a42868a7b14c217940a8427996c62522107c041166e0fe4308846b0fa60c64420821512922d820c0cb3113a2083a020cb3703022ce440a831f01261074598819f05b212cc59888df12ee032c471804100ae2c62134c37301bd060659c83ef166d057e53c815e8037006c00e8268819f18fc02080fd0f32011a040c0cf010105d60c0817b02e9094e3448252841f00ac13c41e9841e07a4187427f8cce196443e419983322cda0c6c4430c5901e6549818c80e301c403c40b7932e157c2fe80b684fb1aa459d424d849a20dc59d424d849a2cea12dc02b04b509de34484df167509d62db822e80af015c59d427388060c5a130c6af0d990976003857c8007194c0018a4e84af257459d42518a3a2cea01dc03b167508ce3da858d0eb508c632a8a0b084a085a10fc007043d08be6ac890b0d31088e56481e18dfe0784341820f841e0bca10fc0e90af9083e17f800305bd083659d884909f507fe0ff8b3a806300c459d4205840a2cea01cc0391675001e0038b3a8417000c394420780061a8a0fac0030d4907a600182ea83c3000c17c41c98d262cea0dcc4ab167506de00181e08367000c12e4125824a2cea0cfcb95167506760018bfe82ef14dc59d41738d5a2cea0b2c00316e9058e001861c82bb2c1c59d414b80060ce209ec20f167504de001862a825f000c2a6411f800611ba087c003133103e650f8b3a81db2c9459d40e991fe2cea071c8d5167503664548b3a81ab209c59d40c191ee2cea05dc00304c102ae001861e8153123c59d40a1946a2cea04fcad31675026e4d68b3a812b0ac459d408590922cea035c9ab167501a65148b3a80cb000c1c04061946e2cea01fc92715260e4c1c887dd007e29ec0b880ba807f2cec25b89271526172421f858114c21f7453d82d9008605c421581db05da032c35a803f17460f7c28682190c8618e431e85410466026c0ce837d121a0e5c0b182b080930c4c28940478c7e23c201ac49f0a8a036c0718ae903bd00b616c856d04a2087c24f80db04b62ba43d640238cae0b52001c02d0446000c49384f1083615ac3e18b3900061364278802d0042008c00e85fb075a1f3a016c02d16722cc441f80070446000c4938633008e2ce416c8405006a00ac3198b3902e20124598883f0006088c03080650e4a29e42478a370be50196015822308d62ce43a584fd166220fc0018927011a178c12d833b000204ac10c85f304d628dc57a4061967200ac23581710c6605941d0879d0fe5012626c805b00d2016c59c84d9005611ac3a584fd04b2178c12d8267067609b41b581b702560f0c303821907aa147a023c27f024a237c16c84f10b922a4c20d8ac11566093c3e184b502e2011c09b834d064e1f1411884c7043222bc0f4893701562a6c3d78364806b032c59c402d96722cc441f80071446088c001892714e216040ff8963166e12cc1fc817305b2024c19380cb01f1002e39b898e80072ce45988223001600d446f806b003213c4235865709a20cfc00180610c4201444ec879d05ea106404282dc80072ce42688b31005a20fc13f8223007a04942718b3700ca237c0018007030604d443880af1746025443e86e703ea131c02487c11566136c3104035801605c4111846b0c660b64598883f006a018413f81d9024a18842f2809f04462ce4598802d107e076401a806109e20004205836b067608bc32b84d10fb6014204fc09f09e218cc1118b3104560444508850d0f86123a04fc215006e02742868150813b1e645d5403580162ce40508a231cba2ce46ea802d1b5233642a8808907d6002c6ca80cd044604ec278841104b2)))) (q (q (ReplayFast.packedGroup 6 0xc11d40179672003c20d8a610bca015a009c4990e561eda008c1091671003e01681c316722cc40698373025e18cc020892717ee24b44c4801111be19b400788c1116e217c42e885104d2004c59888df1312010427880651506221413781d30f8228f44f4894713da09fc43e85390f922bfc2b78b4705a61a6a009c657080a13443ed8779094a015c0578a0d0052208c19381d509cd003e59c8b31005a070c496898916c211ac0078eb107ee252408c400f967237546a382711b2a0334319802d124e00446ac8b31018e0f1c0fa8a9d046604bc0e1892d13122d84662842d1cea01044d080bb005a2ce459880990ec604bc6ea8633124e00440e1892d13122d84662842d1cea351c1388d95019a356406383c703ea2a744d08bf706e636a40b882d9017218cc016892700222fdc4968b39025e2cc40e189891e7a1d8c73a8dd516c2331421680d300260b640b88017009e39743e88043001e138c7588d4704e236540668d59018e0f1c0fa8a9d134211ac1b98da904b201042788055046a2dbc202800300ae04542e58029095a2c04058804680872ce40978dd50c6600b449380111662070c496898916c233142168e7501a6004c2718eb11a8e09c46ca80cd1ab2031c1e381f5153a268416c8171002e1e14119846b17ee0dcc6d4804109e2010c479876304560d5410a8f3d065a1fdc18682351cba2dbc3e883bd0092011a021cb390c6613c402182490cae02aa021c02d00822ce40978dd50c66249c0088b31038624b44c48b61198a10b473a80d30026138c7588d4704e236540668d59018e0f1c0fa8a9d134204ec66c8a231cba020c1cd82330f0a1f441de8da90d960b64282846b06e613c41aa8215065a247c02140b99b7e09ec04680c10cfe2b1c5b7823501720152060cf3d16720104023802900ad026659c812f1baa18cc016892700222cc40e1892d13122d84662842d1cea351c1388d95019a356406383c703ea2a744d087850466034c1b9804119b204ec5118e5d0fa2020c1de839b013212b45784099827633646ac8b39025e36a412c8d471dde37540208f3d0086081c0a2809881771104531835e8173288c44f40b1958e19fa02bc33f09a2054456c850c80ab3cf402084f114b215ac5b4804700521a9a027c17105b22ce425b85bf03b6017405c864680932da421e89d4808f3bbc02084f108220e6c19784e103c2195c5648f2d0a521a845cc4043967204bc6d482591dde37540208f3d040e0ccc1538098802f034c039809d16c5004e2358b39166200b40e1892d1312249c069837302e20b64319825909e20114021803716c2004c04681110f320b341628355042a2ad447187f7067612b419385ef129e006c1ed84d10781004e59c812f0c6600b401b8b31038624b44c4803d08d6034c27880470b7607040098b39002e103c3fb83130cf2086416182e3022a12b406e4013842a2dec0094047806e00f42a3850d09e2011c05886570f91011e3198b3909e208641898b7b0cae02aa00dc0dd003500462788010802708ac00980ab15461f0433381d30dcd00b6598892d125e262401640359ab20db419b8ac6805b07bc598402382e20b6432b8633011a0444051827b069213da00dc64501750046000802b08d6178c13382d900462ce43a5879d177a096c19d8011065a14c4294826b0035008e0878b38803700ac0b8857b0256181438c40019672006c000817d0ada178c3a580c304b5000613c8b390056006c0238b31005a1ccc50584f10c660154104846b05b205c40118b39003600d401587331672006c1108279005a282c278863300aa08242358b3105b205c449380c10e5e0794574824f000210944c48b03019625dc131865703761e2201ac74b002a096a011c035124e030439780230b76249c505863302e200041278231084a20ec32e80cb12ee098c024826d124e0964278804f0d7604d40948985099a256419386fc8093012410c402395d2008c0ef40358e96005412d402d81d600ac00d84f10e6618cc02a820904f2011c2f48f3d167204bc6d4825904a639746ca8d4704e203341a78dd507d610447968227198a0c0c0a087b5153a1a7c777802d02063ac401a818b02f606445808a7f1326082c5b487d11cea0e4201ac01b00aa00b40a3802d00ae015459c801b04b200ac23584f10c660b640b8801d04d600f42dd80cb01f6191405d80350ad2014a0a3c023043103ee256814f01f5040e16c8171012612cc06580ce805b00ac00d846b09e218cc32b802c81d7015459c801b04b200ac23584f10c6626044c1876f034a0b0c322802c818300f438183c480af006c2028b3880ab00ac16c8171003618cc046827b00da01f40238b39025e099c2788b310cae10140d980550ed6124c19e846680ab00ac16c81710c66023413d801900420b3c039884103f2238454187c104bd014e342825909fd011e015801b0c662ce416c81710cae10140d98047011a1e6413d807d00da118422f8493090a0cf4081803704b5011e0158b390036195c235840500a6249c0ce884109e218cc0168023000606cc12c8b3105b208240ef8219006a2ba4135803d028e032c2f3833d06ee07f424588e112ee22b200dcb3107162ce413c873305b205c4003852b0a160284030801b0be6032c02381ab0b661cfc0f981b114aa296c58581e3008a08943b9859b03f2) (q (ReplayFast.packedGroup 6 0xf02014c1650511008e02286e501fd007e5e8819c8037356434786d103ed0066000843e802f01041c5800701b203a42954015802e023416c801b002a05c401182c50c661e6400c80210e36007c59c840503662d8c47d8052802f00dc00d80151e5a261c3e5822d003200ac5938d591baa2ce47778f3d080a096401684d108221e1c00b80370286003a00bccd90052028c0998a230196023c2a8852d0c6e36a45c585991cba04b475881f511be28c454e869f007639d400b8a7f0d9e331445f866c80772a4c1da8522806f006c420801f105100a600c80a3026613740ba88d3019600a4177847508fa05bc19a401f811a1a4200dc38b003e001c59c80370196028c0998bf104c607e426a812d00be006c54987fd002a093c3d78cd91ab218dc29685dd1b5215440448eef1e5a08b46ea89770cda2a7417482e10fb20c4475886b71a8e3974493839106ca1a7c72e8cc502660104003852b0a16233404689370e0a03840228ec712ae209420640378082001c29580e901b1007e00f801b124e09f403085c8803f007c26a8b38803f04cc33280a50036008400f808d05b22ce40e280cb11a605d445d826305de2a4c02f89770ff224dc01b85d901fa1f043a7814d0f91006e0108019067e0134420803b011a0b640b8871b16721344024850b0142018402780a50cca006c15b863d11e605d409980cb027e17bc5f882930ab1013e027804d108200ec0468b390092142c268817105b20cfc0108019000e046c038806d00fa0b3c02a865f0bbe0d0c233855900ca100c203809101ad015602688410076023459c800700920064010804f02e20b6408d82cf01960b1403e806d00e2142c268833f003e019c026884100920154074820480ab0134420803b011a2ce400380490042013c0b882d90236032c162806d00e2142c268833f003e24540628263055a25dc048805502fd019e2318065122a098c541897702fe1f0402a406591c2072202ac8fb09760fc2027c015009a210401d8b39009201840508eef1b2a3cb44c38021008226c44f280e31d8e1f6c6ea86651b5217cc065820517de336408687611ab20ba42a8852d1cba33141608eb1071e08cc2d4822f153a05aa024c0410a56001a01dcb39009200ac6ac81810c32375459380e5007601041e9804d108239d400a8987045a199c33287b915ce2d4c6d481530bba2794035806104a22ce477785f30196058c5188a9d021a331466c82610dbe39741ae404d9cea0054796822d00820e2c02686670cca14ac6d480a100c22ce477784d1009e00ac0728181007620bc59380cb02ae273c0a98d591baa23cc09286190bba3b1c6a389e514622a7466282e9021a1b7c7588e5d0e0901361c5833f167213440038049011a0b6402685f1053a0d0a027c08d05b205c40268643053a198c4f281268093001c020882f139e27943ed402384f62e6c1424015967229c4020801500d2271c2a78ae702ba24b40df833f09a20414200806e802b008c00a8a2b145a012442088f2809310140ce402d80da01f4014c4050cae0cfc2688466802b032c09980a3080a195c0118041121229c45c8847508fa01f403b8a2300521b4c3a5802d05b20054070844a80530cfc06584d514e214ec4e582990982299453683830a32017c09083c10e6e2634014811305ae0372014c657131a1cd408989d901ba1f0418082391161008e02080a302661354023802915de03140114029808e195c5ee80cb014604cc26a80411212007c00c8029145a0cfc5c8877906ce27c403b8a2305b2038403d853503a202d41ba4029808e195c5ee84d5019604cc0518bf104c601045c8877913e201dc29d833f008e032c26a8a710082019c4e5854f14760a641c1898902120f0434286810cda17b417089a913c2278c1a586ed0f7e00a443b4047808201a44e3808a80873cb4107402d86aa020410a4029848a05b42f8402593260d7a00dc17105b2284c02640178fa22da44d0820a80272ce45bc8bbd0219004612c8b3109e2003c235863302e20b641248b630d2a1e740018011003200840468799013a1f0c38d827b01fa00dc2b382c5095a0d5400d400f8d822cc459c80d30eba004c007863309e23ac425983f70e9a2dec32b80aa801f2ce431984f10cae02ac12582490f3a2cc42788b390c661b043b18765025e20a43a088510cae02ac012800f0a363cb46ea8d4704e2086c2cc85cd03ea2a742088f3d0eba034c77782d90082000c06f87cb011a186c72e869f13260d7c37c81e115920cbc0e58ec70e92019443d89a50b3e2c52009cb310d821d8c3b28be3008227441e980e9128619b45958621049a01ac42d866b0f160cfc38940118006003c0088017167204bc598800f14be0234010801f05b20104360865b0e82214406987630eca1e341a6882303f6090a008cb39001e106c73a8003011a261c3e58021003e35646a38271025e36a4044817105b218cc7778dd5008233640658a2302120d3408b86371cba12cc0fa83eb1d622a7434f80110052196c66281f1002500a604689870f960b646a380411b2a01cc5b18cc503e205641114017811a2ce4598817105b218cc020846b022201cc3cc8b630d2a04041218037064e1fdc10a40138246088c3e8818c80232a9c6a381170025000e00b8b39002212b40b882d90c6609642788a7b0f8615a4286803d03b6) (ReplayFast.packedGroup 6 0xe5c3c18a310a9624dc1c48b28804b0de455d804d141a13bc59888df0092001c2d9806500be01fc52d815f064e01ca00dc15700462cdc0038b3100920164012850b0036014c114800f1672032c0cd85b30ea61482029c023166e001c598804900aa0162012c023001e2cc402d8b3700ce006c01289e50629009649486dd0092095446f800700de00a445c8a7900a61dcc1dd830512bd006e02d8f2d16623bbc0118b371baa005c66c85511b2a0334012801b0b1a177454e82651d62003c0338e5d132602ec37c804904aa2ce4065813b000e36a423b8277198a0d04040803708aa3b1c50680c10dba24a404b83e70422084c2978f3d0bb6072c2088ac7065e1af400c40819662001c0118b37009200a40298097166200940118b37001e016c03380b7141a2ce4003804908ee142c46f82fd0fce02640e681d310f629e42178a5b0b1611a40f580808183013c02a4097832a064c0cb8096816f001c59880490052190c59880491672003c13b80cb000e008c59b84770a161a1c02d81b101e1025e012805b1662008c59b800f00ce01bc0248a79113222e412a88df042e1b7437a877307762a5c3ec87fc80cf2ce40658049000e12dc35c8b4108ee09dc16c80290a16190c07b405b80462cdc5988049000e027a012c00f1662008c59b803280331bfc07a81e9013e042a007c43f1baa005c66c85511662019c2e685dd153a008c75880b71cba00644c98eef1e7a011c7968411166e36a40ab8d950eea012400380b900b202840a4858d0d3e025c2f480250df2024419780110a16005473a800f067e1f441478b691ab21dbc2f1812a80332cc459c801719b204ec0118eb1008e055c6d48d9500ce1dd46ea85510b9a177454e8049000e2cdc05c80590142052466280b71cba163434f809709aa0a7453c850b002a29fc11789df00322eb44be85e300b60cfc1b987e30a020f741dc4097998a3cb409d8cd91dde375476380c114fe08bc3558445012d03062088f3d1dde264c05d86f901220e4c1978e750341025e00c84a9012d02de5988049000e008c59b80590a16011c59c80cb096e02dc587864300be0f5a05bcb31008e005459c84b7019601240038023166e02e402c80a10292063c286850b0a120862011cb311672032c02480070966008c59c80cb026d008e02080470172016428580a1029218fc0118321031e2c3c21b4023966200c45988049000e010405580a900b2090402a822914f218fc04980470a16005459c84b301960fbc134811512a205a4011813511e1019e598804902623314462897c802f019c59880b7002d019e59b8b310092001c03380b980c20162033cb310092019c0cb85f280cf2cdc0348b31013a019a05bcb3909660fbc1ce40b585c215c2059c007045a1c1c0eb4095864a025200bc003002d011e00180468163000c10640ab80060a1a054c0030505018600180608143000c05040a58006054a04fc00303fd0276001821e8063000c018409b8006081204cc00302f100e60018038800f000c003409780060e6204ac003074d0246001831a811f000c0dc408b80061032042c0030249020e0018b528103000c0bb407f8006097203ec003012d01ee001825680ef000c4e74073800604f2038c00301f101be00180ec80db000c417406b800603a2034c00301c5019e00180d880cb000c06a405f8006198a02cc0030a55015e00180a880ab000c5e240538006027a028c00307a5013e001809a809b000c04a404980060e2a021c003010900de00189b0806b000c03540298cc6000e0018b38803f0ef408f401d803a06d401a401d998a33646ac836d0c92173a009c52d0a66045a008c39b0a922cda007cd950eea0f8c0c4400b80be1bdc1c64003801603440db80028017000c1ad80128007000c598800b11c20594194800e8007000c0b28b31002a18cc00885e3080a01640a5805706d62dea008c46b0c662cc400588e1000605942788f3d002a101419f84d10cae052c00f824900222ccc3f287d90f3a1d8c03f805112da298424b81ed1545002e0058eb107f2280c1b883f716f60672005c4f1021e01246ca8dd5025e36a466c8551177a00a400e80370006002a01bcd59071e2a740218036805333642a880491b2a0334014863309b204bc6d4800302ca2cc427880151baa013454e87b517ce14b44ef85e300b61402026cb3102ca00542868bbd009213c401b80430bc61a9a021c13b19b237541178cc516c6067201bc0031cea39745538dd5025e36a466c855101120fac34f8bbd1b2a04ec0148f2d02ca2cc479e8eef002a01043e88993077a1be4021832f07362da41f9876f0d562b1c01b8341033a2d8c66240499baa39740978da919b2154404483eb0276000c73a80291e5a05945988f3d1dde010401585eb1052055c6ac852d16c2351c31b81f5198a2a74367869f154e29fc39587d1077a18b437c839b0091000e20281651662013400a819d049609243ce8002809b05941c94049865e010a01dc5eb14fe18ec5a8402d9b2a178413a87d10d8e19fa014cb3102ca00b41b98029002a015c0168165125e24b4065826906e6101426884a5097a0b94020890914e2179451d8b8d039a075451f84e6806f178c32b833f016605f430680b6805b059459880290cae134419f8405002a041c5c785e50d42265c016836b06e22dec0ce402d852e))) (q (ReplayFast.packedGroup 5 0x174477804b005e021c59b850503b6131c0d6871d0ea6016411b80630172009419380db003a108c01482af0c861f043d38777127a197c2ac40119e5a2cc47778dd5001e351c1388cc5060617342ee8a9d000600042168da9002619ec044831104ca165459c80170092032c00c8e5d0b82007c37c83f300220cbc09d8cd909de05c42d98d95000e006c2598b3700560c9c48280710e2e022c01087cb119a3b1c5b28ecf060e2404011402b800e2cc40248b39001e005c065801b09662cdc02c80b90032131c04d82d9003a00a432185a7126e011452d8a5512a100961398b3880471b1404a401d80d208040de8a5512a1006e16c81dd0b4e190c22a802880330b6425b851704060c7200bc0031b52003c6a382710112375466283030b9a177454e831116623bbc59c8049000e010402380b91e5a3cf402c80010822142c050842d0be6099400b8b390062040a00bceb1002619ec2ca80bb0df20244197801107e619fc72e803f1ce9004e6ca8cc5027633641a0801c800733140078d47019236a413880891baa0c0c2e685dd153a0c445988eef16720124003802b0bd6237c009826500062cc400b8b3711be01245f98c08800701040658047002a02e417e806d1e5a01dc02c806900d60804763874113ca08740de84d5021a0b8472e80031d6200e452580ab01520fdc54a83f512a229ec537400380061c1200bcb311672032c028836f0092001c00c8b311672237c024800708ee01dc041804f006a0d6400b801b032a02fc0f6876703ae126c3b4401b9662001c03b803511be0d6400b8b390196115450686b90a161364052804900d208040de85d3003608b444381d710f61f0405783970306143200dcb3909d629544a94019809a017a00bc8df000e28443c680be80272cc401588df0bd6003c6a38cc506062ce40248dd5000e36a453f8b5105b235b46b78b23034604ec065823f0d9e1cf42e7801502660ba404681dd126e0dbc47d8b370976073c0e380a300261a1c23b80170006029a00bcb451192142c31c82cd02aa04741c240139672032c003804d00ed003e6ea8b311b52005c66c813b00462cdc0078019002600cc6ac8085198a0a3c01d822e8033003c0118b371672032c1b780251662005c011800f0036375466c8551166e004c2e685dd153a00cc6d48089062209947588e75134202ec0ab8d951ab22ce426c836f02761a1c13b82d900de331414785e10fb2006433f802d0c922b1c72e89df035d006600785d309de104479e8b31167206c40118b370066237c26c836f1cea3ac40658eef009237540038011065e138400c8333067e059c1e785d7016601d43e087bd158e) (q (ReplayFast.packedGroup 4 0x4c00188e5002200f400b85c915262bf4127806b047a02d42534017967200040078009067e19942688017000601ac04d40178c42179426d8ad9030a2162008c0010012000c4728a7900ae005c030801101dd005e0008b39001229e421f833f09a210645368ad8800f000433280070ab9003e0008009008200dc001800e8027061c00040118086163a007c09d0135000e000800911be000400a8041011e000c59c8001002a010433280ad009219b4047808509b2056c03d807711da25d40b08219162a276c07940038006142c03e400382e22ce400084d9015a05d4332833f02b6143406586a1119e1f244ba85df0b961f0410c829f0006253414589670526130a003c6a115ed000e59c84d9095a11cc1234001810a003c59880031ab200046ac800f166201240038b371812034c0ec4001808e0002003c0190001000e59c8003166e005c065813680072cc40248007013e001c598804900b22ce40078003002e142c06580131d62004200cc0071662012404f401382e216cc16c84b3012618fc1d4805d11c602f409c87990431004600b84ef000605c42d982d91672032c0098b3101360044024800700d60162009cb37096612fc04980ce80232cc459c80490196003c000809b11be005c27781b102e216cc16c80070032004447c8a95007a) (ReplayFast.packedGroup 2 0x598800116720024020833f0cca1344009800311ca005400780110a1a005c00685e50c42142c03089750aba001c10c87c10de20014400805500d21764058879d0fae002c0738026801b2ce40008665067e002400a80110a1a005c00786e90a1613cc3108625001a0dc403c4017895e0002008c0010012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000840040020000080840000000000000000a00080800004202000a0000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000840040020000080840000000000000000a00080800004202000a0000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000840040020000080840000000000000000a00080800004202000a0000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 31, 45, 53, 58, 79, 87, 101, 103, 170, 175, 183, 205, 218, 230, 235, 250] 0x4000840040020000080840000000000000000a00080800004202000a0000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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
