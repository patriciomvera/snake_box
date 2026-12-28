import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x19631c61883)) (.fork (leaf 0xe619431823) (leaf 0xce595242))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1b23544c859)) (.fork (leaf 0x1e61cc31853) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x107145) (leaf 0x14227c1081f)) (.fork (leaf 0x1de2c45788f) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x14624c41803) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1ee2dc59837) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1a232463889)) (.fork (leaf 0x1ce1dc37867) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1ee3d479873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x116a2b)) (.fork (leaf 0x1ee1dc39837) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023f44087d)) (.fork (leaf 0x1822c4568a9) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xde1ac3382f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x5602c)) (.fork (leaf 0x1762b4558a3) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1a224447889) (leaf 0x13b846))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xbf57723a)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(conC h 10 (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 4 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1111c5)) (.fork (leaf 0x1ca1b434865) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1e23bc678af)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1121dd)) (.fork (leaf 0xea1cc32855) (leaf 0x10960b414))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xf61cc1d833)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1a233c64851)) (.fork (leaf 0x1da1b43584d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023f46e8bd)) (.fork (leaf 0x15229c52889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ee3a473867)) (.fork (leaf 0x19a2b44688b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xb6565234)) (leaf 0x1822e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d633c658c3)) (.fork (leaf 0xe21a433849) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16629451883) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d639c718c3)) (.fork (leaf 0x102a03) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1762dc598a3) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf61dc3a873) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x12222408809)) (.fork (leaf 0x17a2b44682d) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1aa25449815) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x10615f) (leaf 0xc6d8623e)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(bitC h 45 1 2 (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(inc h 6 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ca31461845)) (.fork (leaf 0xe61ac31823) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1722844c889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb212423809) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1de2bc5388f) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21b435865) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1922a444809) (leaf 0x138840))) (.fork (.fork (leaf 0xe214426811) (leaf 0xb255d2b8)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b633c668cb)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1822844f891) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ce394718a3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1be36c4f89b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ee35c63897)) (.fork (leaf 0x1de1bc3382f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2402803004003004)) (.fork (leaf 0x1d62bc5588b) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1d239464869)) (.fork (leaf 0x13625449883) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xc357f23c)) (leaf 0x10e1bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 0 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 5 4 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ae31c61847)) (.fork (leaf 0x1ca19422825) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fe3bc738af)) (.fork (leaf 0x13e26c4b81f) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfa1d432835) (leaf 0x1338b6))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822c4578a9) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b235462855)) (.fork (leaf 0x10716d) (leaf 0x12c828))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023e478881)) (.fork (leaf 0x1d22c454889) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15e27c4788b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xba56d236)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1a23346584d)) (.fork (leaf 0x2d03a03c0700d219832048) (leaf 0x1288a0))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ea3545a875)) (.fork (leaf 0x16a2a4528a3) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea39471865)) (.fork (leaf 0x1021fc3b86f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1da394668c5)) (.fork (leaf 0x16a2cc52835) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1f23646b899)) (.fork (leaf 0xf61dc39853) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xca15422843) (leaf 0x420740c815)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1d632c5586b)) (.fork (leaf 0x16e2644b893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xca58d240)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(low h 52 [51, 50, 56, 60, 36, 116] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ca324628c3)) (.fork (leaf 0xe619c31843) (leaf 0x122894))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1b22644b889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x131832))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x7e0dc17827)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x19e31c4784f)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x15224444809) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1de3ac738e3)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d232462889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x10c177) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1822c456831) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1de1bc3584f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x10a13f) (leaf 0x73066)) (.fork (leaf 0x1762bc558a3) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16228448889) (leaf 0x12964b276))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xc157b2f4)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(filled h 50 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ca1a432825) (leaf 0x124898))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1de3ac7386f)) (.fork (leaf 0x14227c4d897) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf21d432855) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd613425843) (leaf 0xda19426845)) (.fork (leaf 0x1822c4578ad) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xda1942682d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1622a452889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ce38c53867)) (.fork (leaf 0x13e2444788b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xb8569236)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d636c658c3)) (.fork (leaf 0xf21a433829) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1662ac51883) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021fc3d877) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1e62dc59893) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1c23646b899)) (.fork (leaf 0xf61d439853) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xba1340e80d)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1de3ac6586b)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xc8589310)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1ca354668c5)) (.fork (leaf 0xea19431845) (leaf 0x123896))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1e23bc758e7)) (.fork (leaf 0x17627c4d893) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf21d439835) (leaf 0x10760740c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x720dc1a833)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1a233c668c9)) (.fork (leaf 0xda1ac3282d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x15626c45883) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb4561234)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1d636c668cb)) (.fork (leaf 0xf21a433865) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1c22844f821) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1d639471863)) (.fork (leaf 0xfe1ec3986b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1762d459893) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1021c437831) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xa611421803) (leaf 0x11620c05803)) (.fork (leaf 0x17a2c4568a5) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1161e9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xc4d82302)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 5 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0x1ce1bc34867) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x114a27)) (.fork (leaf 0x13e25c4781f) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xf21dc39837) (leaf 0x10d613266))) (.fork (.fork (leaf 0xda14426845) (leaf 0xee1cc33863)) (.fork (leaf 0x1822c457831) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea3746a895)) (.fork (leaf 0xe21bc3382f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x85)) (.fork (leaf 0x1762bc568ab) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x15e27c4780f) (leaf 0x125e44486))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xbd5732e4)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ba3346288d)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1da3a4728c5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1a233c668cb)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1c23646a899)) (.fork (leaf 0xf61cc31853) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xca15426845) (leaf 0x13e25c0f817)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x16e27c4b893) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x121812)) (leaf 0x2023045e8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c632c61883)) (.fork (leaf 0xd619c31843) (leaf 0xcf597242))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1422644b889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1e61cc29833) (leaf 0x103e00260))) (.fork (.fork (leaf 0xce12423843) (leaf 0x15a29416825)) (.fork (leaf 0x1de2c45782f) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1be33c6384f)) (.fork (leaf 0x1d61bc3582b) (leaf 0x129822))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1da394628a5)) (.fork (leaf 0x18628c41803) (leaf 0x1378be))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1da3ac728e3)) (leaf 0x1ee2dc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d232463889)) (.fork (leaf 0x1ce1bc33827) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x2023846e8a1)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x134838))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1da3345688d)) (.fork (leaf 0x1622b454831) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x10113f) (leaf 0x6704e)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1d239c728a9)) (.fork (leaf 0x16224446889) (leaf 0x128649276))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xc05792f0)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 0 (by decide)),(filled h 38 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 4 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ae324638c3)) (.fork (leaf 0xd219422825) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1181dd)) (.fork (leaf 0xea1cc2a835) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x20230440841)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1a233c48851)) (.fork (leaf 0xe21b42682d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1722a453889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1d239c63867)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xea15429845) (leaf 0x11b806)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d21c434867) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ea3cc72875)) (.fork (leaf 0x16629c51883) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d639c71863)) (.fork (leaf 0x1021f43d86d) (leaf 0x114621440))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61dc3a873) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x15222414809)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13065927a))) (.fork (.fork (leaf 0x10aa13) (leaf 0xc758730c)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 6 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ca334648c5)) (.fork (leaf 0xda19431825) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1da3945686d)) (.fork (leaf 0x1b22e44c889) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf21d439865) (leaf 0x106e06262))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1622b41882d)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1b435865) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13623445883) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xb355f2bc)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x14227c48821) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1d6394718c3)) (.fork (leaf 0xfa1ec3983b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1da394568a5)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1021c43786d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x16625c49883) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xc3d802fe)) (leaf 0x1171bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 5 5 (by decide))⟩,(bitC h 29 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ae33c63847)) (.fork (leaf 0xde1a433863) (leaf 0x12581a))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1de39c6786f)) (.fork (leaf 0x13e26c4781f) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1be36c6b85f)) (.fork (leaf 0xea1942a835) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x20238440861)) (.fork (leaf 0x1622bc54831) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba35462895)) (.fork (leaf 0xe21bc3584f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x20238460881)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19e2bc4788b) (leaf 0x125643484))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbc5712e0)) (leaf 0x17a2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ca38c52865)) (.fork (leaf 0x1021fc3783f) (leaf 0x11762744c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1be35c678c7)) (.fork (leaf 0x17a2e45a835) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1b235c4c859)) (.fork (leaf 0xee1cc31853) (leaf 0x1308b0))) (.fork (.fork (leaf 0xca13424845) (leaf 0xea1541a815)) (.fork (leaf 0x1622bc5588f) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ae27c4c897) (leaf 0x133e604be))) (.fork (.fork (leaf 0xce19431843) (leaf 0xcb58f240)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 7 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ca334628c3)) (.fork (leaf 0x1c61cc33863) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1722644a889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x105603262))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xee19c1b827)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d61ac2582b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x15226444809) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xc214426811) (leaf 0xb155b2b4)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d236464889)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1c22844f899) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e639c728e3)) (.fork (leaf 0x1021e434839) (leaf 0x110619430))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1be35c4f897)) (.fork (leaf 0x1e22c456831) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xde19c2782f) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x2102202402803004)) (.fork (leaf 0x1762bc5588b) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1a22c448889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x11e88c)) (leaf 0x3783f0600bd1682b04e03c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 0 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ca1d432845) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe3bc758af)) (.fork (leaf 0x17e2844f89b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1c237c6b89f)) (.fork (leaf 0xf21d42a835) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xa213c2684b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ba3646a895)) (.fork (leaf 0x1da1b42682d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023fc60881)) (.fork (leaf 0x1d22a452889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1de39c63867)) (.fork (leaf 0x19e27c4888f) (leaf 0x13a844))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xb956b236)) (leaf 0x1822e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d636c6584b)) (.fork (leaf 0x1d21a433849) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021fc3d85f) (leaf 0x115623444))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1e62ec59893) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e61d439863) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d638c6586b)) (.fork (leaf 0x117195) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x120890)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xea1b434865) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1e23bc758af)) (.fork (leaf 0x17627c4d88b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfa1d439855) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd214424809) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1a233c66891)) (.fork (leaf 0xfa1b43582d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x110a1f)) (.fork (leaf 0x16e2bc53827) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x101153) (leaf 0xb5563234)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1d63346588b)) (.fork (leaf 0xd219c32829) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1101a1) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e6394718a3)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1e62d4598a3) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021c436831) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x14620c11803)) (.fork (leaf 0x1da2c45682d) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1aa2644a893) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x11f88e)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1151c7)) (.fork (leaf 0xde19c31827) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x2023c4748b1)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfe1dc39837) (leaf 0x10de14266))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x2023c440871)) (.fork (leaf 0x1622bc48831) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1bc35867) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x87)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x14224447889) (leaf 0x126e46274))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x11d80a)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da3746684d)) (.fork (leaf 0x1d61b43582b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1da3a472865)) (.fork (leaf 0x14622c41803) (leaf 0x118629450))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1ea2d44a835) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1b235464859)) (.fork (leaf 0xf61cc29833) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1de2fc588af) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xd619431823) (leaf 0xcd593242)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 8 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c631c61883)) (.fork (leaf 0xe61ac33863) (leaf 0xced96242))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e23b4758cd)) (.fork (leaf 0x13225c4a889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1e61cc31833) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xda19416825)) (.fork (leaf 0x1622bc4782f) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x19e32c6384f)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ca2b452825) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea3b472865)) (.fork (leaf 0x18624c41803) (leaf 0x13783e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1d239c728e3)) (.fork (leaf 0x16e29c4b837) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b232463889)) (.fork (leaf 0x1ce1bc33847) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x2023846e8d9)) (.fork (leaf 0x1ee1dc33837) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1de1bc35867) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x5b036)) (.fork (leaf 0x1d62b4558a3) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1d239c728c9)) (.fork (leaf 0x14224446889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xbfd782ee)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 4 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x19e324638c3)) (.fork (leaf 0x1ca1d434865) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1141dd)) (.fork (leaf 0xea1cc32835) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1722dc1c837)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1e234467891)) (.fork (leaf 0xe21b43284d) (leaf 0x12b826))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622a453889) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1d239c638a7)) (.fork (leaf 0x19a2b44888d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xb6d66234)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d636c678cb)) (.fork (leaf 0xe21a433829) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15629c51883) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d639c718a3)) (.fork (leaf 0x1021f43d875) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1762dc59893) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23646b8d5)) (.fork (leaf 0xee1d439863) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1322240c809)) (.fork (leaf 0x1da2f45682d) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x10815f) (leaf 0xc758723e)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 6 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1aa334648c5)) (.fork (leaf 0xea1b432863) (leaf 0xd259d338))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1da394668ad)) (.fork (leaf 0x1b22844c889) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x106605262))) (.fork (.fork (leaf 0xd212423809) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21b43584d) (leaf 0x12a824))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x112a23)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x11e23445883) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xb2d5e2ba)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d633c668cb)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c22844f891) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x17a2d4568a5)) (.fork (leaf 0x16e2d459893) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x108a0f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x640a813024043084)) (.fork (leaf 0x1d62bc5582b) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1d239454869)) (.fork (leaf 0x16625449883) (leaf 0x12be50278))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xc357f2fc)) (leaf 0x10f1bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 0 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 5 4 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1de39c678af)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfa1d42a835) (leaf 0x10c611266))) (.fork (.fork (leaf 0xda1342580d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e22c4578a9) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ea3646a855)) (.fork (leaf 0xe21bc35867) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023c470881)) (.fork (leaf 0x1d22e454889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19e27c4788b) (leaf 0x125643274))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xbbd702de)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x19a32c4684d)) (.fork (leaf 0x10a169) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ca38c62865)) (.fork (leaf 0x1021fc3b83f) (leaf 0x11762726c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x17a2e45a895) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1f23646b859)) (.fork (leaf 0x1e61ec3b873) (leaf 0x130830))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xba1540e815)) (.fork (leaf 0x17e2c4578ab) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16e27c4c897) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xcad8e240)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1aa334628c3)) (.fork (leaf 0xe619c31823) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1422644a889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1318b2))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xde19c17827)) (.fork (leaf 0x17e2bc5582f) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d61ec3584b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19224444809) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xb0d5a2b2)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b234464889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12689c))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1e638c59873)) (.fork (leaf 0x1822844f899) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d639c728e3)) (.fork (leaf 0x1021e43b839) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1de33c5788f)) (.fork (leaf 0x1622b448831) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1be3646b897)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x79072)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1e23a472869)) (.fork (leaf 0x1a228448889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x11e80c)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 0 2 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ca1b432825) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x14227c4d88f) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf21d432835) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xde19c27847)) (.fork (leaf 0x1622bc56891) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xfa1b42682d) (leaf 0xf15db256))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023fc78881)) (.fork (leaf 0x1722a452889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ee3bc73867)) (.fork (leaf 0x15e27c4888f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xb8d6a236)) (leaf 0x1f22e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d21e434867) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c62cc51883) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1c23646b859)) (.fork (leaf 0x1e61ec3a873) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xca12422843) (leaf 0xda1341680d)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1d638c658ab)) (.fork (leaf 0x115195) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x120810)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ca35462845)) (.fork (leaf 0x1ca19431825) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1b627c4d893) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfa1d439865) (leaf 0x1328b4))) (.fork (.fork (leaf 0xb214424809) (leaf 0xea1cc1a833)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1e2344678cd)) (.fork (leaf 0xfa1b43584d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x10ea1b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1de3a473867)) (.fork (leaf 0x19626c45883) (leaf 0x11f637270))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xb4d62234)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1b63346588b)) (.fork (leaf 0xd219c32849) (leaf 0x12781e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f23d4798d5)) (.fork (leaf 0x340380600a113826048020) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e6394718c3)) (.fork (leaf 0xfe1ec3983b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1de39c578a7)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1021c436869) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc611421803) (leaf 0x12620c09803)) (.fork (leaf 0x17a2c45682d) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de3b4758cb)) (.fork (leaf 0x16a2644a893) (leaf 0x12de54278))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x11f80e)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x10d1c7)) (.fork (leaf 0x1ce1dc34867) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x2023c4778e9)) (.fork (leaf 0x1be27c4781f) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1be35c6789f)) (.fork (leaf 0xfe1dc39867) (leaf 0x10d613424))) (.fork (.fork (leaf 0xda17426845) (leaf 0xf61cc35863)) (.fork (leaf 0x1e22c457891) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea3746a855)) (.fork (leaf 0xe21bc2782f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x7)) (.fork (leaf 0x15e2b45588b) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x12223c46889) (leaf 0x126645274))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xbdd742e6)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba3346284d)) (.fork (leaf 0x1d61b43584b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1da3a4728a5)) (.fork (leaf 0x12622c41803) (leaf 0x11862926c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1ba36c668cb)) (.fork (leaf 0x17a2d44a835) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1e61ec39863) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x4207c0e81b)) (.fork (leaf 0x1622bc5382f) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ae27c4b893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd619431843) (leaf 0x121892)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xd619c31823) (leaf 0x122814))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1722644b889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xea1941a825)) (.fork (leaf 0x17e2bc558a7) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1de33c6384f)) (.fork (leaf 0x1d61ec35863) (leaf 0x1298a2))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1161a5) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1da39462865)) (.fork (leaf 0x13224444809) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ea3cc728e3)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b232462889)) (.fork (leaf 0x1ce1dc33827) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ee3cc71873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023846c8a1)) (.fork (leaf 0x106a0b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822c456891) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1be3646b8c7)) (.fork (leaf 0xde1ac2782f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x10613f) (leaf 0x6a054)) (.fork (leaf 0x1d62b45588b) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1d239c72869)) (.fork (leaf 0x1a224446889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xc0d7a2f2)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 4 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ca1a432845) (leaf 0x124818))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1de3ac738af)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ea1d439835) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xba15426845)) (.fork (leaf 0x1622bc568a9) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c234448851)) (.fork (leaf 0xfa1b43284d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1d22a453889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1de39c718c7)) (.fork (leaf 0x11318d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xb7d68236)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d633c6588b)) (.fork (leaf 0xf21a433849) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c629c51883) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e639c718c3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b235c6a859)) (.fork (leaf 0xf61d439863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x19222424809)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1de3ac7186b)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xc7d8830e)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [112, 72, 40] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ca1b432863) (leaf 0x123816))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf21d439855) (leaf 0x107607262))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1622bc1882f)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xda1ac3284d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x13623c45883) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe615429843) (leaf 0x11a804)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d6334658c3)) (.fork (leaf 0xe21a433865) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1822844f821) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1d6394718a3)) (.fork (leaf 0xfa1ec3583b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1762d4598a3) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1021c437851) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1101e9)) (.fork (leaf 0x16626c49883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0xc4581300)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(prev h 5 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ce35c63847)) (.fork (leaf 0xde1a433827) (leaf 0x12589a))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1de33c5786f)) (.fork (leaf 0x17e27c4d81f) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1be36c6789f)) (.fork (leaf 0xf21dc39867) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xba14426845) (leaf 0xea1cc32863)) (.fork (leaf 0x1822c457891) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba35462855)) (.fork (leaf 0xe21bc3384f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xbcd722e2)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1a23344684d)) (.fork (leaf 0x1d61b435863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1021fc2f83f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x17a2d452895) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1e61dc39853) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xca15424845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622bc5388f) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13466127c))) (.fork (.fork (leaf 0xce19431823) (leaf 0xcbd9031e)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 7 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ca354628c3)) (.fork (leaf 0xe61ac31843) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1b22644a889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x105e04262))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x620bc1682b)) (.fork (leaf 0x1de2fc578a7) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xeadce252))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19226444809) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xb1d5c2b6)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x398370680ce18823026) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14227c4c821) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021e42c839) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1ee3646b897)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x610a212422843084)) (.fork (leaf 0x1d62ec578ab) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1f23a472869)) (.fork (leaf 0x12e25449883) (leaf 0x13c848))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xc2d7e23c)) (leaf 0x3783f0600bd1742d04e03c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 0 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 5 3 (by decide))⟩,(low h 94 [93, 96, 90, 78, 126, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ca1d432825) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1de3ac678af)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfa1d432855) (leaf 0x133836))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xda1ac2684b)) (.fork (leaf 0x1622bc56831) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba3646a855)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023f460881)) (.fork (leaf 0x1722c454889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ee39c53867)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb9d6c236)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a2334658c5)) (.fork (leaf 0x1d21a433829) (leaf 0x128820))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e63ac71863)) (.fork (leaf 0x1021fc3d83f) (leaf 0x13683c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ba354668c5)) (.fork (leaf 0x17a2d459835) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61d439853) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xca13422843) (leaf 0xde13c1780f)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d638c5586b)) (.fork (leaf 0x13e2644b893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xc9d8c240)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x10f1c5)) (.fork (leaf 0xda1a432825) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1e23bc738af)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xfa1d439835) (leaf 0x10960b264))) (.fork (.fork (leaf 0xd216424809) (leaf 0xee1cc1b833)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1a233c66851)) (.fork (leaf 0xda1ac2682d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x15a2444688b) (leaf 0x139842))) (.fork (.fork (leaf 0x103153) (leaf 0xb5d64234)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d21a433865) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14e29451883) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf61cc3583b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1622bc568ab)) (.fork (leaf 0x1e62d459893) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x18620c21803)) (.fork (leaf 0x17a2b45282d) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x2bc3783f0600be1682b01e) (leaf 0xc658523e)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 63, 15, 111] (by decide)),(inc h 6 3 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x19231c62889)) (.fork (leaf 0x1ce1bc33863) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1be35c4f85f)) (.fork (leaf 0xee1cc33837) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2023e440879)) (.fork (leaf 0x1e22c457831) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xde1ac3384f) (leaf 0x12d82a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x4e01c)) (.fork (leaf 0x15e2b45582b) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16224447889) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x11d88a)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ba3344684d)) (.fork (leaf 0x1d61bc35863) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1d2394628a5)) (.fork (leaf 0x18622c41803) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1be36c678cb)) (.fork (leaf 0x16e2cc4b837) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1f23646a899)) (.fork (leaf 0x1e61ec39853) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x102145) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2c45782f) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13f84e))) (.fork (.fork (leaf 0xe619431843) (leaf 0xcdd94242)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 8 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x136e2a08a911585135647084d489b324644898ad689af0b4446084d591ca0c52268c329061d1326561853f01320932261c69712d219b2260c72316b61c7225ec5e5157e038c259c105020e0c4a258ca7114ce143a257c8171386263224ecac304ae2c34129449982aa1e1404c854304990b4645e82d11181125655f848d079e0c3c1768340891b2afc1e7808301b5024655f83cf0122036a245c399072e0c3a1eec3dd1215121e1b88377062511f67b98f82871f0e3c6d5447b871e36a2239c38f1b4d11c61c78da488c70e3c6d1418f831e32f2230c18f1975110e0c78cb8885f063c65b4429831e32d21aec35d195d10961ae8cac88470d74655441b86ba32a220cc35d194d0d961b28c90882f0d9464743ef86ca32321f6c36519150fae1b28c8887d30ec461843e7876230ba1ebc3b118590f4e1d88c2a87a3063460743a187422ffa1e4c3a117f90e961d28bf087670e945f7436f97c20ecc1b78bd2878f0ecc5e743c5957a20e21e1cab90d090f0655c85e885fb2adc17e409d957602721dfcac914fa20cc4d843bd8c421ef21ddc4bf09922b241dcc6910e410ede00387c90f5a1ff21dac6510ca62b5a02ac05500a21fac31e43af8632177c2ec43939b8220dc6e1438f9b3e00046d0438192d625b41884365990a0c6c643435d994632940aac69d0d3e2b0c0aa8ac886ab324c5828c9486a732fc6608180831f32c418f8cb281cf039c62d400b801631ac62d835300160e141d88c6b031e30846188c43001631b46258c5486a730d457f8c36831f316c60b8af91831002e1da818f076230cc1c28c25075e30541d08c0506ba0d541b28381071e0d4c0058f811efe2e52005c00b17450d4e1a98bb0871f0e3c5dd438187022f221b2c36517b10d561aa8be886bb0e4c5fb418f87620e140c683a1074a311c6248c37186230846118c1918222ffc5f883b706de0d745e88bd3179a2f040c78bbe876f2f843178bdc876b312c62c43b387662ef418b8bbe87670d745e043b1984e0c746144385831a0ebc609418d87620ecc1c2836f06ba2f8c5f28bdd17a22f4c5e68bc1031a2efa1d9c3a517e50ec61d08c00875f0ebc1d2839317e90ebe1d08c02874b2fac0018bec87432fe418c8bfa87270d541c28be686ab0d941aa8bd686cb0e041b28bc687030e3c1c08bb8871f0e3c1c98f7f1efa2e4a1c9c00b17410e3e1a98bae870b0d541b78bd486ab0d941aa8bc486cb0e041b28bb687030e041c28f7d1ef62e421c2c00b173d0e061a98bac86df0d541ae8bc286ab0d941aa8bb486cb0d941b78f7b1ef22e3a1b7c00b17390d961a98baa86bb0d545d9835d06ca3ddc7ba8b8a86cb002c5cc435d86a62e9a1aac35506ba3de47bb8b8c86bb002c5cd435597520d4e55d8ba480172adc5cb400980122d0c005434f80122d04005433580122cfc005433380122cf4005433180122cd4005400780122c940054005800a2b9c003431f800a2b94003431d800a2b8c0034003800a2b84003400180022b7c001431b80022b74001431980022b6c001431780022b640014315957a2ae4569431395762adc568431195722af4567430f956e2aec56642fb80162ad400442f780162acc00442f180162abc00442eb80162ab400442e9954a002a171caa100150b8654b800a85bf2a5400542dd9476002a16dc94500150b66426800685af212c00342d39092001a168c847000d0b3e4228006859b210c00342cb9082001a160c83f000d0afe3fd800a855b1acc00342ab8d62001a14bc6af000d0a2e356800684db1aac003426b8d52001a132c6a7000d092e352800684931a8c00342478d42001a122c66b0005090e334800284831984001423f8cbe000a11ec613000d08ee3088006846f183c00342238c1a001a110c60b000d087630480068433181c003420d8c0a001a104c603000d07962eb800283c3175400141cf8ba6000a0e6c5d1000507262e78002837f172c00341bb8b92001a0dcc5c7000d06b62e08006835716fc00341a38b7a001a0c7c595000506362c98002830f001c2c880048307001c2c7800482f7001c2c6800482db001c2c5800482d7001c2c4800482d3001c2c3800482cf000c2c2800082cb000c2c1800082c7000c2c0800082c3000c2bf800082bf000c2be800082bb000c2bd800082b715dc00441438aea00220a0c56b001104fe2a68008824f1364004412589ae0022091c3eb001103ee18d800481df0c6400240ed862e0012075c315000903861898004819b0c3c00240c785c6000205bc2e1000102d616f800081670b7400040b185b60002057c2d9000102b616b800081570b4c00440a9859a0022053c16d0009024e0b58004810b05a4002407f82ce001203ec165000901e60b1800480ef0584002407582be0012039c127000101c6092800080db048c000406b816e0012034c0b30009019e058800480cb02bc0024063815a0012030c0ab0009017e054800480bb029c002405b80ea000202cc071000100de0368004806701ac002403180d20012017c05f000900b602e8004805700c40004029805a0002013c02b000100960028025000d008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x14190444b88962b22229c453159111462288ac8889f113c564416f863e05ba26fc33309bd01be001806e8cdb0c6c336425184a22b0a129c2531585093e1278ac285ab001c16a425584aa2b0a3cfc34f15450db61b68ac486c70d8c562479b80122aa23caca4d15951e4652a8aca8f1729445654781949e2b2a284c509159515e618c85d887df00242bc43a584b609e42cd40c187de030463c8c7b18e231bc6258abf021a316c62f8c4f074a0f5e61a8623186d03061eb8c5b0f022afc6258c4f074a30d40608c368b8b07cc15882a2865f39942e28e66865b0cb4197830e8f0f2dec485472f99e61cbc67a43fd87fa0c3a1dcc7270771092626082490e560c52019c03306251e1651389fb16f91bb63768bde87af0f5c63146dd8dba3d1a3c1c6dd1e891e061eb8c648d7f1afc60546ad8d5a306a3bfc043006e0d0a3b9cf211e461dcc2678ac88ef708ac583822e8eeb132c25b8ad48ee73c845148f228ee338541bc8e168edf35143ce8d468e9b39944738e668e970d0407583428e931cf40f78315000a0c4a3a3cd85056a360a3a2cd531aaa35146a38d39164634c23a1ce15113e385a3a0c78715851cb655f80db15f60362394ca8314fa2b2418484528e270d2457483448e0b2b0c12a86b108a2018430b470389b2242a37fc8e311be2b5a272c4e515951bee2f280df957e038c57480de8ddf2b0c12c82548daf05fc14f46c7958617fc2b14177898e05dc24746c38d861b1c18842b5856a1fc456146298bfe18f2226c69b0e310f9e0bf829887a3289c2a543b1827a08b21c2c13d03610da62db85b906cb0da4562435d8daa1b5c1884355889a2b220c7c6d10d960c420c6cac30d261e5c3c540e7922e246c2b4860480170d54377818f06ba0e84650836507ce0f44005818d070a0ec46408c6f190630d462580e7186a31bc60380cb157d039e6078c2301ce30dc63886291831039e6188c1f185e311462a80e718cd0f461e88c3f1896314a1f3cc4b07ce3154634800b19051bbe1a98cca86ab337c66e86ef06aa333a377c3a1193a1094230841786a633221d0c4170dde0f5c63483a107ce315a377cc7f07ae318c62d8c7d18e22c0463743d78742312c62943a586de30ea1d0c36f07a231021b7c3d70dde1bec1d083a50dda0dba37dc6bf18191bbe3568c1c8ddb2f742dc8bda8dd736440038d928dd3373c0028dd08dcf377443646e59d4224d474f46e19e2e12b478c46dd9e86149c7a046c19ec60d3c7b243e99ed600247b643e787a231141f486ad070a30821e8c3e70d821afc1e846c18d5a307a35fcc07157e023c60443938d7e370c6e08393061a2b2235fcac51b8220d46e146b3810e2afa358c24d158509fe6a2827f1a8d1abe565858114991ab660b860118311aae7078e231c4a385470b8e09166237fa354c66115951a9e40b88c48d4b1a4438f46a3859e0b044c446a193f62e0234fc1550c021e0c126469d8a960c42346cef508ca3bda342c98f16e6264210ec21d047a18fa1cac1f115a9092638c82490e390e2e1ca838b06251a0e3f586950e3119ee561814b0c0519be5268aca84af095c561450d8a1a2b2a335c6210fca18f2334cac5090e0c4c025856e8ccf2b2c53e895f149919964aa89570621149e53285271595198e0fa81f7061d1986530894d14a9197e57a822c8ca704dc0eb81b48ca3096c09b822e8c6314b412f822a8c5b0544126461d83ee01ea30bc45b08ba0c4a30ac2db057e0b8c56b46138186031418746118822103c187460f958a24fc1b6460d9032245c53088bc8c1723045b988c28c131904106863c8c0f2b2403a80a7089d181624383428c07096c12a45f3849a094c03a85ed84ba0c4a2f4c08d01b5179e77a89c71ded175e47e89010629175618a85dd09aa230a2e9c73715ad174615b85cf82e614ba2e6c6dd035d09be6a2826f1a8d172e71d88ae8b931e943cf8ad68b8f1c845a3871e8b8b23d447783148b87258c4b0831086cf0d9c56245af927216ba2e0ccf91a1d16fe6a282611a8d16f646d8b4d11a916ee46d8b4f11b1161656187eb0bf21da42c245b58d8216ce33b866c8b5f1fcc55443bb898e0eea2d6c2090442190a2d4cf2b06663cb22d3cb1d053115d610e85748b4b20cc53e88d28b4724cc29445a19c6e39322cfcead06623aba2cccf4d0b311676599850e8b371e445614335866a3d5a2ccc3351ea9165e4e089bf15ad15c61f985708b2b26dc56445938c862d1c32245918d8a27ea2c7cac5097e0da22c2c585158516363ab866c8ae32b2c29f85708b072a2c2c1458b94fa14a42b2823706291626394872d15ad117e77a845f1ded0cd67a883351ea5161e3b6876b0621161653f85838d361e1a2c0c7690ece0c4204fc6c513f5006600c809e8aff2b244af83be84db08ec13683148afb20dc564457b847a0c522bbca7314f62b5a2b8cacb03f215c22bac2d90629099e6a282671a8d15ce40c8a61131515c6291850e8adf2b141b58b2b06cd0dae1b58ac48aa30cd42a8456d856e0a822b5c50b159515a61938323061d134619584d08acb234c16688d68ac72b0c54087868ab3054c224454f94ce293a2a6c1ff0539152e34b87188a930c6c33a86c30cd915160f982a08a8320bc469452f85422c8414d452991b22ddc46b452192ce25a418844f594fa2b2a272c53f0a0d1376493893115ad) (ReplayFast.packedGroup 6 0x4bc0a787a2910f04bc0b887a284770d0c59483468433086411d864285a72644169898a910b253c4a883109103270c4e2831490ff17bc2ec43fd83b6010c0d943fb87f60ff22f4c5e9157d21f655f808101b521ee2058409061d21e6254813b10ef06bc58781b090eb075c0ed831290e70be4438c4a90681207e43d887d13151876040861c903b04bc0d84815959629844a98780902718642bc481192b6257418848079236245c55f849f008a0d0a217cabf01c62bcc06e43ed8cba20e46a886e1071e358c1f686e7108234f42178df50e92211c6a986eb1c421f442d08d671c66391c40484431bee38347118e351c92213c72f88531ce62154743885b08f6219c76383351dae109477683e91e0216643728822900b3b3c77548039d9e3b92239cec11d2a11ca400ce6b1cfd1ffe7208e5a8ffb390472a47d19c3638ba3a4cdef1c091bae6f78e0a885f1bac21746e78dd61b9a370cd4b1abd1b766a58d648d83106469a465d9a3e34d22f5cd1f1a750d4e1a98d0e80a30144675446399a633aa211c05119c90f4e6698ce487270e4c40f8e5687270e4c40e8e4287270e4c40a8e3087270e4c4098e1c87270e4c4088e0687270e4c1e9842308c636d21c9c3931be10f4e2f583d3100e35d22f5c5b5100a35822dac42910063532214c419100234da20cc4190ffe348220cc3530ffa34421a9c317085233ea18bc0510832339a028c3eb06a6335201ac00f001a0c5c028856900690f7e49f83de8b1b1cd40f387488ac31b244a8831b0d2e19e42c64547863625743b585b489a725042f543e5953a19721e3ca9b0fa102961f280a48603134c18041598a8e0562050c54701410bfe2b082fe82431584090436f86de317c1e386e118ed0fae1b783eb0d8231822d4c5a90db9208641086dc904b16a4412486790422092430cef31e0d217e7788f0690bb3bcc782485b9de23c1242bcec91db921567648eda90a73a2c35648519cc239e2427ce631ced21367308e76909738dc72748499c723932423ce111c4d21167098e269087384c714484188e237ea406c80d1bf50e3e6b5838e907f35b41c7480b9ada202a41ecd431aad20e66a08d56906f350c6ac48319a2e34aa416cd191a59002e0058d069057002c682436f90560dbc61e482b987231421f4cf5b07d111867ac83e8884b3d6c7af44179eb23d7a060c0c119dd0f260608cec801703040058cf087430f2466b40c19056105c230842501820e8464f482b8792336a413c3c919b10fa67ae83e8866b3d3c19a46dd9e7e1b72412cf3d0db91e0e79d878290473ce43c145a99e2a16a2410cf130b511bb678886ec8dcb3c3c37646bf9e161afa356ce9d0d5911ee74d847a8b3f3a642cf86e51d4d167e2cf8eb4903f38fc40ece2d102b3864409ce0310230e4c6f644719b7a11c2406cdbf08e1110e6dd8442885f36e421746e99b6e10ba373cdb308450e4e23186e70dd236c41c98dc48dd31ba46e946e78dce37821c7cd7f071d202e6c0838e883735f420d48099af6106a1f6cd7907d91d1e6bb83ec8dd735cc1e94463900e118c3758d710e8e361a375c6eb1b29201e6ae88059a92200e69988019a3a1ffe68687fd99ee10a6671841986a633421f5cc75078d0d4e37083530852106464b8c7307d50d4e1a98cc28dc33174360cc3918990ece5e683b288fb2f2c1d943e988fa0fa43608f6887d30fa47b8447d88fa1b843608f668dc30fa47b745a98b523ca43708f1e8b5316a479946ed8dda3c9c3708f1c8ddb16a479846bf8d7e3c943708f1a8d7f16a479746ad8d5a1b9475546ad8b3e3ae223dc47b0dca3aa223dc59f1d6d11ce23986e51d4911ce2cf8eb288e311c423983931b9911ce3748dda88e31b9c6f44443888611c41c98dca88e31ba46ec44438dce379a217c42f08860e4c6e444438dd2375a217c6e71bc9108e211842f0726371a217c6e91ba9108e3738de2871f0e3c21187471b1d108e3758d9c883711ec20d87471b19106e3758d9a87db11cc1f687471b150fb63758d9887a711c41e987471b110f4e3758d9687930f2422180c11936108a1e4c353198d0f1e1e3842f08360fb464c43c786a633121d9c3d30d5a1afc1e483b3078e1bb23fdc047157d1fe64ae86790eba19b23fbce911d1e246a0cbc1970332021430245d391c6237c2e984d48be717cc56147f582fe0a622ecc3190bba17622f0c3190bc21762353c8f70d4d1a9639386a480f70c64040807a8fe31a844fd84cf158904a618d83f7026204a23ebc3190176026403d465f84b604dc32f86508c5b2a045618a7d150618b456445b3863616ca30ec3190c3919863308aca8c072b0c0a3860285cb000417783f505c91f5618d8185029e04a23e7c009155116be00485ae849b2b0c220844504990b0e15a82c289870c6c26147c98e6a079c6388c6f0c9e1d240898abe8f7718943ac83ae8a230a64588829c8a172b2c2888b210a1502e618e80b88a1f143c56545078a0e2b2a224c44915911e3e3c78ac28f1b1e3456147898f122b0a199c333147d1ee64d98ac88f6726ec56447b1936a2b223d7c005109d1eb64d88ac88acf26e4564434f869e159a0abc1551576055a04dc6011576026a04ec60101391eae00082e48f4b0cc44a447a3863604a235ac31f0d69036606c8abe81c7038c55f40db81b62afa06ec0dd157d1e8618b80348643))) (q (ReplayFast.packedGroup 6 0x1982559c2ed06952ac618786130f412abe4b2878d062915f62358ad4861b0c342be4aad868a2c9c1a14aab91ce1542554c4970c0907b60f481ed15a902ee05d80bd061d2a9e1e58ad4954b1d2c3bf83129547246c4854aa1946a3b5a54fc99f11022b2454ec15112692a6e23689c715912a66313862506212a5e09e8988925f24bc4694a958eca2a4e5408a56826704c4099898c8e831f8c3a047b195921ecc5ad87b0951f29844a68a64811f023c55f4a83893e297253ac99f00060c4a538c75b14ce295a532c98d16aa264a52fc76514fe295a52ec04503611816192860494b7010406e4a55826a08a207dc07f06a903b607680fb0e25294e561825515ee0942528c12f04510e0e1c18ad4949f21ac4348586877f28cc1df4a4d80820c4a084c10905a929065408a7d148129164a68a7d14ad29065648a2f158528fe6ff8ac51c3e38843a18deb0e91267602284a50681243e30d88c691e72b2c486878a9137036c03180dc8923124446141ef99e633d40f381ef0625214e0d88079036501f6114807d0455042e084810b15a920d609681450f451dce3f2889a88fb0ad41588642884704ec01e817d03610c3641a830d15890fae1b783eb133a316a1a9c47d1dde21844fb88f2808f1dcc6708abf008e312c21185c113520d4a420c47d121d208623e88f28ff711f441047f78fee214a239c7fb0fee11ca35fc47d0d7d167e3fb859e904f1dcc41346e791f21b9a374c8f90dd1110e47c8442879323e442043b38ee60f221d0c773074101461d9877300a103063b980c08d831dcc1d986c088531dcc1d9842887270ecc47c8773072528f61d98773084516d61d987730b6a357a51dc77307660d4a18bc77307660c5a1f5c77307660faa1b7c77307660dba1f6c7fb11f211f43fb83ec88331dcc1d984191a7520c60058830905b002c416486788fa219a2d4c47d0b51209623e88248ddb11f437646e588fa1b9242bc7fb10ad21563fd885488f71fdc23d46ad8fee3a343564a398ff63b1251ac7fb1d8d28be0a887a294570ac42a24a29830a06241874a25959228860a98254943f06440c9830e943716fc6a94a179402281c56b4a158fca1b3c3de4a13917e2dbc4604879808a21e2508c03b0475283e6a2827d1a8d203618688da90170ddc0208346883723e43fb87fb08fa2b0c69885bf0cba353c36e8d690836202c221880d1bee211c70685a11c46213471a88531c92215472e885b1ce6219c743833508f626cc76385991dae208c7768f010dc91fc63f889fb144e2b22502c1790531280e3f2872293ff2534440899093fb062c4fcc2af053d27de7808f030bce3b8477449f5902e0c524f9cef5133e3bda4f8c2b1017e0a724f7c9530f21279e1b9837515a92766243830706d9275e046808f11792756043825d045d17a655f8045079e17a24e9c2af0541272656287711c4526ee19a88230b3226ca4dcc52303fe08b24dbc78916ce1d024aec7e30ec625724dac9c708de2b22415ca61101e262a005c7731056002c670894480170f2400547fb9d76103475e4773992604f464a447d8ee62b145178f2287670ecc3fd847c93673d841f449b18c3617e42bc49ad82fe26ae25f848e80732afc062803901b526a63978cce934f12fc22443a98d1e1cd439043a382fa25ea16bc3a90746036a165c2cb05ae23624cfc9d313a20c522e8c0bf0ba12676638810d18dd25de4bb85669337186c30f8310932b0c442e186990a9125fe4a98a5692f700e43d041ab835606ec31f48eb8c86068c31e42cf859e23aa338c311031e1a24338497986121eaa4bbc2cf0f591936326864b15ad08764b3821c8e4f1c9c347872292eb29f44a149738a7e144a4b8c727062925be540896b8bfe234a4b3c221041218fa4b2cd450f4e351a4aec5f90e810dbe625836e92b311b4189404788fa011c1d9494f9c3e25266f98e08928f3bd44e98ef6928b33cc0ef8cf4928713542de8529105217d418a49418bf60c42338c3810ce10aae348856705561c8249acac906aa2cac228492991ca17d446b49279da63ba2492c7a90629248e679873d19e9248668d8d228f1b35143d48d468baf39942eb8e66822b0454189424b8f1a092c3a0491f918a08dc45e491d92a62064504828a922b07ec0fe830e922333cc39a8cf4921f2b24770845f10b63bb478088f2921b29f42a18ac891df1164477490989660372483c69b144e11340d58720843b087446049018bbe0c422f2c5e501b5040e259810291ff31c463788fd8226046418944df8cda0c420f1c1e309bd19c618886710cd923ee72e8e7291f336b440d8dae86170c2c3d548f79dae23d67768f0091e7219c37283351046105c2cc846091e328b43cd48ef88ae2b523ccc79906291aee35b86bb062123b66918d3891d70b6446c457b8bfe235c2b2857b0c8523a649d85ff0b6e18f2145c98b0516264a46acac30d1e1e5c3c748d1855a09943c748cd8c8e2d3432048cb8a4a1422463c5fb0af1230e25a848e91631b4c14c48af854e14ba452c2a50539228e561869b0bfe2a2c3a0489f893e01141a0489d84a22c24129489b8f86226635c87bc912f06cc58181b6912b1d2c43a81b29127047408d8ad4847b08f430546cd8d9a1b241884891855e0a8a447c3f707ea0c3a331c30f0cc6221a206c96f159610344b28ac8911b0ad4300863c9117) (q (ReplayFast.packedGroup 6 0x17ec1d788f888db2afc0438ac304ba08ac118813d08da188c30d899b0c3e037c1c0875d0cda017c5c4446d92662b0c12e8abf010e08ac485886b12362df455f808715860974118813d04562d041c083110cda0554128805f158d06760ce86cf11621b4c311829f12160a94159804512360d1c58f848713ce052c2348354833b22e44358859157e2b0c562819d10d621644998abf15922e340a58233090e1c4c2568b7f08a611b42c38b7d0a9a188c5b8890b0452246c09e841f10162564342446d959224cc55f8b8d0296121c38984ad16fe114c119815508da19b45238b8d02aa29b2523c13d04522dc42a686211216246c0228346833b291c2c38b7d045a08ac07d84870e262dc414c819c948f21644998abf15922b0c525891b07aa0f2c48586230c42266c4528a4717162b242568b7f089205545364b8b8e26121c0a58355089211a43ba4a4b90b22afc5258ac91586121c0a583550892095423484cb16fe0a944f384ad069d292e1a3804481f72b240a580fa948f2b241d8822d0cda05541aa844900fe2e2a45cc86b126625b45238a4b0702266c2fd890f121622b446b446d92662afc188899b0bf62d04487890b0bc2246c45c88b5101608a4189861708da2a5a5c6cac906aa11240538b8b96fe121c2568712875f1d7c1d74b8982aa09425c0cac304b6052c5294b7f897e1fc2576cac506da2bb41b24b7d8eba1d7c1884b7b90aa2a04530897e96f32afc0828ae096eb0f545534b6d96da2b225b8c0d301a20d1a5b7c4cf08ea27ea5b6c4cd0ab123e612e808715fd20f656589531079030647c80c1162e33a2060c0c11a012c5e6798cf5162e338226fc81109bd2dae4c48b831315193e3278655062907960f282430621101e0fa8407145d2d9e04682291632089a5b2c5ff11d50c1618287aa8ab32b2429f855891972b2c24588ca96c707740ec8ad496c3254c2c38a5696bf004c0078ac910f614fc0a8835496bb0c4c2f6808b00cf018c033805d01712d6e7248f011cba3bb47398b2f1541169e667846319fa33fc4a28ce107a50a6e2d3829a96b3246c4604b55950e1e6a5a9c18f0e3122460f9889096a3167c3a68e6e969b184c14c4b4b845a0194042848696932b2434d8a270f592d16046822891b7135418a882911b527fe52c8ad6889b1fac22649f594c222044ff8a8f0cfa27d257ac22d15ea08ba5a1cd4504f2351a51fce1f0ee228fa591c533069d2156434886b0b0120f65308854906f20f441b8d451a8e34f46988b231a5d28d6531898a93a707fc1514857841627c2170c98b05c2263a42acacb0f022db43c846458316274a1ebc1350fa906fe62d83d706dd06b60df81ad0c891c163828ac88fef1fdc42b46ad8d5a215a3a3c6ad10a91ba63a386e887670ecc68048f98182340a42bca3510ad11c651a8ed88887110c47c84711bf92a462218df8946f110c6fb447b9d1211ea267c4cf144e2b222a1ca910a862b0a267c4cf146e2b12582c16b16092c463328b109613005458442ab85562b225a0c5df121d1f3e51687ce91e714fc4794a2595022b0c53e890d144927be4f78aca91631b3c458488b8eb2177c409417582e2222a027c04f02e90e5e20483968afb3bd477b868d0af90e8e06283a292bb257456143c1811e0f0217ec81b05f9118e4138462967f0ad43f1852e95f31d4c57c49b7936e2b0a59ec86b10d20c4259bca7d0f212cd625384a315a92cce0928ad4880b1014203830e966329845654b2f9d0e11ea593c5430f212c962fd852883130624029c0530f412c7e255834e96230c440c786950ea229b2587cacb10d60e043ca4b0b817e2afa584c87b12f12c1e4a98a610f212c16440867f131929b633c866c92ef25dc18a479f94da1e7a581c829120e0c52580c38115f525ce105897295ff07fc1154afb94ce1d545494995932a0c4257cc5df157526560b1815f0ea226524bdc7f710a913f627e8933121505d605e817512f528ee2f38ac88d670c5c51d85c1128a338227ec4fd09d2018c48d86b3158d2bde24f89e71559272e76589ca95470c3c057893315460d024e5ce471cbe39cc74389ca80bb0174030822a95c32afc04380de947339bc2cfca391d06167a4e5c47b146a3b5c4d98a390b3e2b84741489d93963bda035c89d1585019e033806b04552bce059830e80c7018c034822a95e3008c00d8ac3056217ca4b8c72b12e12b9e3b1876106212b9645b88bb131527de011802111fe2afa4d9cecb1da63bbc4308867066a26cc2cc882313ee1b92571ca6b0f3d2b867378e511cb1200670a8b311c2d11ce400847295bf24dc31e41b5836e2bac0da4add959211740a5893492c71b2c513896313f52b6e188886887d72afc6258623186e0faa56cc17902fa0c3a569c6811416262a032c22900ca08b2568cac31a5e1dbc567cd391a9d2b3655f8c4b07d527261e48d67108e20242d08443109a37dc3fb8e0d10aa388c42d8e3510ce392419a8e5d136639cc2cc8e87104611ec37288f7946a23da355c6ab13911f3e3f987ce8bdb096c2f64ac7957e011406c40e1889203842284ac1943a28b437f4abd958623ac125857a8b07160c5614563958617f43b48562957717f42bc4397872e2ae6176832312f10cae55f80bf01e210ba0c9c193001a0cac01d8ab0956f188455b47459aaa1d146978d38956f24cc3c34ab594fa) (ReplayFast.packedGroup 6 0x2b144314b839dea2fac77b4a6d85b22312330c69914d904560878114806b00ec01a463b87aa2e0a2e2c0bf0b89120e3308abf09061884499890b16f518e62d586390c763052445c3110c6717ec445462f8b5618bc3198c1494e3257c53e8a70985314e4613c5190a1d0b363a487d085830b3416088c4984b2b0c56485830bee2c0e5648a8b16062d22611c7510ea60c42610c16909aa17d42d146618cc207fc55f8483090a120414c8b7b0c4624cc4854661959219845654c1f81a603441a04c1d8fce1e6a1c9c3930e9a11ca60dc0970625306609a87a2982f161c50a466d8d2a19b2124c3b9062a16ac1244c1589aa14a22dec8290b790a9e153829e98271f843de4c11856a0a7a607c651090d300e6708c02929f38045628deb0ee2253a606c6cb0d2a2e5a601ca3d18051bb637689ba9817031c1174c0982aa04f43d14c07941627d2602c20317f5300e2e089a90d65300649e879a97ff1e8c119822c9787205c5e14bfd8b560c52163c7350e7a0c520accd4504f2351a0abc2c302ae05641634bfb825e1e8a5e9c94b17e12f3e152829e9143228418a4baf90662eba3d0c03d0f420d641a24baf927617fc54588d2971b208c2cc4b3386820d140918b328a2b2b2c28a85390a1d2b3628a851b15a927265d78acc909338ac5e98848908338ac5e989c886a72f4c238835310822e32359cbcf175e1aca4e5cbd313950e3e7158bd3071d26ce5e989b2883738ac5e9841a808f2ebc5e7804690432f4c41047d19c561f42425ce2b1095168671585a080a32ebc02846c1975e2f3c3604429975e2f3c21443939c562f3c5d78d6f072528f65d78a3c8b6b2ebc5e785b4862f2ebc18b436f975e0dba1f6cbd31c560fb22e0cbcf0b8110665e78baf083120c65e7883080172f3c0058d171a590cd65e983348b332f4c2cc4bf99c5638ca5fbcbcf1a292fd65e78d1297e738ac71a466194fa1982219c13b0a4610ca348cac90d220ab42ca4bf195921a444e285948f331e5c3cc4bef807a00d24ddcbd3104a26ea5f6c5bf1a5d021609b81b5010a08b25f5cb93063a267a446cac302962b0c12d867b111a0942122c241048a262a5f4cbd31d961ffc73a8b2f15422d444d94be7808a03625f2c13d131a2e1454b4be39aa2346c32e4be1895a06ca52ec4ad1416297251ac67914692f7e13a8ad48dbb1b743744131808a04c25eecb2d067d2f6e189848705ce0d1a098c131036312a40d84bd9890e08ea5d4c09300fe06da0a2c819175104ae0a2812b0f452f5e254833e97ab04ec29a48019bfe20047004bd397a62b247a48a8d1e952f4e7a485431e9520b65e78d1510592f4669f87448d9b05542a189af126909f636687e50f7909e613e827906252f3e68482011a15286e5618d311a7a286a5e6c5ed0ef52d6e7748e6f16b52f2e021837715592f265508eec978f2b245e388290f612f1e0c1816d11012f1626c88c48f0b1b3c3c24bc39386264a5e0c65f01152efe37086e695530c4c0208aa8896b0c944f38ad5096a0db2045c5ed0626022c1174bbd9a3616fc6918ace97770ac40bf80bf0abe0a8a5dccac910521ec416c85bc976f31c463786590cae2b5a5dac93911e12ece56284c7064a0d8a12bc5ed04ad2ec65668baf986a188c61b4bad9a4a34e45c74bab946e38323acc7570eb20c42139c48704e6279a5d4c91711892e9e08588930c812e960c588909747023c04688be9193135446488cf11d51f5643d87d48dab1b5433645958b2a2ddc2b343d18b560f4426083110bf606aa5d0c13d0276262a451cac30fd6228a1f3c1ff07cd00be01f802f035d0e2e70a838b1c2d2e7e3748d4f1ac5141628284ff05312d6e2cf8ed2947f1bac51f480982a204a2374cd6f0dd10e3e6b788371a7e0e3c6a983c91ace211c40485a1146e2134706897b1c46216c71a8b5b10411b9e6b786e6973b35bc404483f9ade20fa5cdcd6f071d0fb66b783ec97331b3c3f2871c87f70fec24b848e8a3b14741a749fd8abe27f24e4cd6f1a5220dc69e838f1242272247bc54314ad21266f98e0f0d56210c71a88491c92213472e897b1ce6216c59788f710411aae70786aa8a9f153c5654b9792ae29b25cacd4504fe02ac56a49219aa61d143b789208a6b14d41144b93953626d41894b918d221cc43904b8f8b7e353a5c6cecb1da5292e4da8a4a8413239410488d891d31fac4744b838a3e0d3a3dccac90f5a2e0c3dc4b8b94c229123e3c7c10f8e2b5a5c4c0c707612dee48d8917113d2bc6002831494eb1d6c3b94a4b953629d2523c06315c1269e04380e484a72b0c158825300ea1ac24acc07708a522e64f387128d6f17ec31e44f78b0e2912258c5b1089911b64d38ac8875f057c0b186b70cee1a5426f419d812e2bc2063c25f04b22b5205ac863126611b4485891b0002031c27f850509ee06744af8a7d10d60ebc55f8859158a2dec27780af016a2b0c47c8ac3101612c41b884870bda08b409b44b1868e0112236c001018e13fc28284f7033a257c53e886b075e24cc55f8ac516f62b0c27780b3016a188c310899b0c3614442a6818f11f20ad451387cf0d2e0f4439085b90b5618bc4a18529063e0aac3988733090e163c37f8a0713f50ebe2588b7d14ad06765bd84f709de141427f80af016602d4063800110b224cc55f8ac3158a2b240ce8ac3157e11b4458818f0c46)))) (q (q (ReplayFast.packedGroup 6 0x2cf433c898b1152168a2ccca1b1ace2e7451b8e0d1c462fcc4258e51109a25ec42d8867066a10941f4859910461b947808eed15422cbc7398e5d1c9238ec572808d0a4a1ba2383cd1b1a462f446b38b9d146e38347118bf310963944426897b10b61c1c71d8e491cba39cc5978aa11dda3c0437289bb1e6e13ac47c8cb68f5b2b2c53e86a88e0f197c2928b5c8dd304f4118457f958a121c189830306d5074e5648ac303a6257c53f41d395962b0c09281731592133c0e981c7157e01142e8852f0366188c25689330fd617fc4a589fb0e1a18f2155c1ff053d068e34b87f8824b2b240d18a7d0d5221640ff8abf1592068c4af8a7d099e15fc05f82ab157e15fc05f80450dd207fc56481a310d629f4267814109d61554530897f19662b0c51588f910c621b45628713068204940918487018e04dc11642ab90ae22c42a68ac3056a21541558c248aff2afc0228ac90346257c4358a7d19c2333c2678c5b037e24cc5e38bef07a6312c38387c90b2a1eb451f882f0c46186c2f4818f1c7615fc2a682b507a223d2374cac91962068e42c81a28d233b7c5648ecb0bce20822e0c5c10bd5068e564894b15962b240d1869b15861a5c55f80450d2202fc158852f0da62d2443688690682246c3c146919592068c34d8697157e3cdc0228ac910d61ba45f786390c362cf231cc93312162b6c48d8b25069a22ac45484ad0952264a0d1cabf0346258a0f2c91b079e182a0d1cac910d60114267893317de068c64886d316920d3448d890b0c6e18d438c41a395922f1c4998ac311462a2c4b087eb0bfe1e242d1869109aa2c0c31c81a303ca19224b1cabf1e6e2b245e384cf0b2a01145f786e9147e2a2c4b087eb0c362d4c0c782ab0c5d1ba66988ac31cf601146f58e5119c2356c564874d199e0e840608bf7105a3c2462d81bf17de169c1e98c4b0ee22fd43e48d2914362eb441b883f1ace358c1e48b9d0dd228dc6f988450d562fcc425884d178e28fc30d8963095a27241ad8a869393392c72e8e731391258e4b18b3c947f21a451f4bc782f630824e4cb2f0d5a272251fc9331216246448d834d1692063c4e089bf110217ec47585930fe60ed2370c2b104160a72360c6c10b7e1b824e4cedf1592179c4be885b1d9630ba3c1c9331336242a383c933008a133c34b8b3d0bf6186c485891b069a31e438487070c7915fe3a68deb1ab6333c1d080c1105a2fdc4e485a717ea34a441b8b9b079234945e88d67173a28dc5648abf008a32c40ff8bef0ee2211468d85eb1912358c3748df30d562fcc4258e49109e257c4358cb50b7e24cc73d8a7d1dbe133c27d84eb11f229842f38bf112fe2f1c6598d310cba1b843738a3f17f2391472f8e73165e1ab442d8cb70afe1a5c59e85fb0c36242c2c9891b0c9e03722bfcac90bce39ec4af8edf1e1215fc2ca82cd138e1ffc6358e6f1d96167c5508ed31dda3ba47808efd0dca1e0a65bc0450c460a3c4858085123621b42438346996b2b2456188a3196725842c04cb192be29f45338a570ebe1d7459e4caf958a218a5a4c4ad12962dba4b0cac9151620bc4b08b48995b17ec2c947af9052205c3d74cab8b4e2fd2654ce2117f1329e44d8312826305e40984c8d8c4a2cf2622cdf31919304e3678c12945731e43698a2a929f253c6224ca5890e25da651c40908162b6464747c98b821f2467a4c5f98e231bc62f88fe8f0716a435f83350f0610942cc83e89943121c3894c9f90d621a45884c9d808a0f54255834c97df2b14431471b98ce1c6a064c0c917dd1c6e59e8751181906ee15b82a2834706ec0d1871a993728244a589fa8f93333c3e44c9399261b9a64cc0050c9d225e44b81b704df04f44c5426784ce09bc5534b8f971e2b0a64bc1d9036532562388eec9927313c37046618ea21982166cdeb158a38043b882cc947f37ac51f4c91817e28aa647c613053132367048c64823b31c408e8c6e99170ac42a24c8995a216fc6a741b1808a06c2643c1d319c11f262e086b30f9233ca1a9ce731c8a2cbc72c86ad14720d4a642cd671739320e77a8b931ded10ce1f98617086522365c0888c99030d7433289fa98ff33f45fa434d869a0d022e6c1e70b9931f618c886b10d231ee332818f13f531e6256895313f520260bc880898ef031c1154c75825e28ba639cb2f1cde2a842cf89b298db163467a4c6b895210ca634cb1118cf177c62b4c659c3e2fe2631c04503653186043848698bf0c7c327434d869a0cfa2f8c5f10bb10d7e1da888086b70d6c1af8712870f0e1c0634c5d8406081418747a1864e1e8262cca370dd22122553c9e7154e25da62bc7531361315605f8a2a96330f2c4bb424f9632093a629c6dd109131462e08d249307261c4c188bc989f170432e4c4d8d7e31263c18598942f285c4fd469d831e1a72623ce1f188b2fe47224c438b561c6a620c173036930fe2558ad4987b05640028aae987704dc2434c2d99e633d40f7831d058d2b466928ad097c72a8479b8c2c95a334bc5688d3917c530e672c8a3894ff29fc42a8c3794c2295a61acd630dd10c861898487064130ce2e08d251a7130c60218377068930be5508c2d9dda3c04615c6e513752bae25689fa8a9f2b2c5be854e950f253c5fc497786922bac1a348f5855625da410c85b154223d441048f1950e23c260ac81914c2247a241c483097e) (q (ReplayFast.packedGroup 6 0x338467483eb07a62fbc6948837084a211c1478e7b010a1d342678f09086a188c57c8c9e886b2b0c6988a1b190a28dc7068e2310962afc02280bf18b624cc4858c4b123621a443587c9069a2b4425484ad186a3b2c63d8df316823824728875f18ca213479b8bf712f639747398b2f154226cc2cf8e6f1cb2391471d8397177609a21adc623051e049459584cf1266242c5858abf123621b4434886b008a0d344bb84ad18f617ec2c9835b09d213f465b435b8f5609a40958487010e044c06c4297872e25e47288e3b09fe39747228f371ce639645978e6f0fee167c23889b304cf3bb422f8f0110c230aa042c125010a13ec27684090816133c134844d024a102c204808504d239ec1f984fb1d9610d477a843d081a08647708ccf074213346708ce9096e132c3a684cf1e121dc46f58d5b0182002c57d8ac31a620a5c62d843906de2afc6258c7907a632740228ca306b61f244368bef091a38046928ad104ce34a471d8d3f0e8a2e7461a8839079228dc6f988470d5638242d08bf518ca213c722897b1cbe216c7398b2f15423bb478086e50b520cd41f48c490d7e3bf47748ed30b3e39bc7288e58889b0a643698ad918f221b4220438f90aa2a4a042cf37010a39ec09283f31d9610d477a84090816103410c8ee1199e0e842668ce119d212dc265874d099e3c243b88deb1ab603040058abf193a01146478ca30c262ec4369848d07a627ec71d8bef095a34a41ad834d1c020f2c1c78933157e011420684cf024a133420580850812323c36989fb095a0d3448d890b0c3e37ac6ad8ccf074203040058ce119d2312c5d883d317de34a441b84250c26328c2468e3b1cf60fcc76584351dea10f410c8ee10e9a3c24126829718b61f247288a7e871f346c0408d2301be2e54728838e887f174c111c5ab0e390216092843f0446102c204826909ce10342268125087e088c205840904d2139c36986cb010a291c243886d10d220fc4bb444d96de21b4373887b08832afc523820518761c4a21fc1250816102413484e70aaa13e420684b709962b0c55f804508722dbc43686e7069a1c4c43d83cb012b01ec04080c7012a30ec11844398da61b2c1348abf008a324429782b505050a5e56182b10192132443d4283926621b44348b3d13360c642fd8ab10b7218f2134c613157d088e204840b081a02f411182690da20932134cb6f167a1b9c18c887a849b31a443442238c262afa10cc219024a1aa42208445096e132c2678abf16923274022834d0796088c1058269024a132c55f8c9d096e011410c8b49069a0f2c111843f0d52082c48d84cd099e24cc658871b121621b4434862313360d1434b8297049a0a941418bb515a90a5e0d9852f056a1c8438c87350c5d09a64a580c710da27ec5038a01068a098c28c8aa7054a1bbc00389330bfe23c437f85a284c7082c47c8c3b0459093664e8441088a12dc2658255049a0184243826904c62a9a111cabf008a08645a4834d024a1334267894b10da27ec1a28a0714020de4561869b151611343f585ff175a16ac3908789052e174c383822303c9086655f80450da21b2c369894b04323154434899b0c7108660928abf008a10fc21c86a90da631ac4a5821903fe02fc15086cb01e20374434883f92361e0a10ccac30d362a2c36584cf12661fac2ff89df10d21e244cd82190c8623ac51f8685137a20a41364639978e28fc31c47d58426004c3ea43af82ce1d9c1d743d787ee07ec1eb41938022003c0c94443907e110a5cdcb9b08850f2641f83c8884b2e6c1e44335866a109220bc335082d212e5f9884a97ef2fcc7254bf597e639221d9c3b317ed03060608bf6973b35a45ce4bef99fe2fd21f6c83107d92106005884094ff29fc56140e7863a039c48f44b5896a2b123d0c7a1159519c65be8670977707d463a48f18fda23c25dacc2915952c261058bba90cb21945624a758c4229d2582c17b160925460088b088cc3254433040bd8ea2303201ac0bd00692eb63f98bb48b2b16545644b6f895a2dba1e2c30d07890f0e09e83c295a32eb456846a9959629f435440c982fa03223d0c5250916142a373c17d0f41049609288588d831b043734b678b3e1ffc7374b0395861d8c2fe87e10b0529fe6988a1b175a359c6b18b9d18b119062d58640945714945b34205840a27260408228937702043eb496398e231bc64c88fe8e832b0c2ff8740847f2b242ca823f0d0923d67398e511cb90c0e18187aa8f672b242ca87b3151a1a7a450c173112116d62da86e690af39cc72c8c72905b1ac4030825490472a1460e482191421c1a092c1250c42208456481250d9e2d2455f8045069a246c499890a9043218c56247af9a9e1b721c3c3870bd91eb67288e588e0f135444087af06291ba62c38b8a824b216409245a78c46074a2ccca091032262a0e9c917037f24cc485412595921eb455f8045024a074c1578e7b1bd605cc6ad8edf15921d3466783a101822fdc4168f0904161744297829f037e188c0a0855512662fbc2d3886312161dc45fa8e01123621b4694834d068e202c41b84ad09522d241b88b9b1d9627ac1e485e7108e1c1c43588691592166479b8b7d171516663b88e011bd6333c1d080c1105a2fdc0df85a717ea34a441b8b9b0792211c25d8ac90bce3b2c1b987711bd63b7c3a68f09018e16645378af90bfe) (ReplayFast.packedGroup 6 0x42a042c21900aa133c55f809712a629840ff8125193a132c25b808510da0e3c4348ac307d609342738438849b2b0c14b853f126621ac0ff804518f20d04389891b12161e0c3118299114a2a9c28c897304c602d45be8b9715b2055402d825084332b1443140978c5e39ec79b8deb1ab6333c1d080c10016312c5d8846300aa11341e98bef1a5220dc21281ff157e1d340928f09193a132c25b82190ee20214770850b0afe316c3e48d251a7e1d14436886310d632145538e01146e07ac4238e0d1c46212c30f8419191230d46f98e0918ca2fdc42785d3049a2b0c5e788a507d605f406180968ba707fc667810305063b2c166897b0ba518be56288628c3f31c44498c6e8ba73cdc4e545a9899e0d343678c78809f013c187457f817e0a74154886d154d142e29b8c2689f3023c5ac44e9854a1bba273c0b512f1119e4ab87610ce61a2c36a444d99c2321c21ec17305550d4e7048bf518ca39741a940558902015221ac7ff16a1106e4a68a5e87db2b2454588330f710e364eb822880df012c03743879a36348c2f58c8886b7397c73941eb99e607ac67a405580aa2162141cd1b08522efc5f685b480ab0d6c1418abf008a0154267863306b2246c4358869069a12b4640435b90c62b121acc9330c42242a16bc86b10d202f45888a9915f10a0e02a86cf05060a5402a429784ce2c6406342838bd238ec6f58ccf074203040058d1b1a4e20dc1418ac30b7e34c469e8d5303f2133c092886d157e312c5d88463008a01543a68f091cf6218c5628e01099a1dc40818ce11d960f4c5f78d231a720a5c55f8863158a21a456181f90a7e21b40228b8116f2121c4bb834512362dbc4ab8782852f316c49986210f92242c48d83411136202c5a48c7919063b8479b8e5108350a0e02a8295099e21b455f804500aa21ac434827084e7239446c427195ce24cc31085ff1216246c1a080db095a178463d4267818e0e341c341ab84e609c44f341419a8a351c13f8bde820712a461882d680ab01545628862813331b4679409596b63bf202ac859199e0e8409284cd19c233a425b8e7b1642356c3a684cf1e120504060800b1bd60864042835b0ee23b8404a8d1b1a4e20dc21280991bd6356c66783a10182002c04a8d1b1a4e20dc2128b21010a0864770877106b604942668ce119d212dc5958e7b0e9a133c7848141126617fc55f8c4b0bd22ec471d83d310da21ac4318869052e2fbc7008f371a46211c69f87450b42321451b8e0d1c462fd4427805510d221b455f80450aaa2c845bc810310d22afc022831910fa2cf40c7891b0d0618d4485410386b2242c48d80dd101603c408583ad0f5613a45ed813704ee08b202acc5b0f9217ac6448c351be63824632805510c63804434886d0bd238ec55f8045099a1fac68d87711bd612dc73d85551642356c2678f0902820c6443e8c7d01022cf40c783cb095a038c34a8721172a30c4389844103560b5c28c8b831d962ccc1f6810f181e34ba02ac103099e0e8c3738055095a186c63d4103820605e45dd8bfb026234bc21b8ecb1dea099a04ccac31a6216fc69e8d53190a28dc4228abf189617a45d88e3b07a61684436886b10c62fbc7008bbd1c1a30d47118df317ea38244278c651c8a397c7398b2f0fee0a0c5618e7b164203241588c550da605e404c81028507316c3e4865d177e0b3414185e91c762afc0228e7b0aaa2c84784887d18fa02041e584ad018e11043bd84eb1e6e2fa2141c3eb10d221ac43680451cf6133c784810300221b9c0be84ad0a5e31ec15a816305050fae0bc8bba875b2b6429743598fd618d430d899b0d2a2d4a1abcef514963bda16bc13b0a460194219429794c22154129409596420252133ce511081094e540897e82470e5c246830e82070a5c1874097861e0e5c7288e3b1cba39147398e59165e39bc3fb859f012e11c413340979d960c3c1cb8e511c7639747228856812b0d6c2aa8219024a12dc59584cb157e01141f58ac3012a2d7c18d81790a5e2ea4152886d10d22a9c3c184671236202c6534095824a0864042835b07d62b0c436809518b60ac429784cd0da62b0c15880c912662afc022886d0a7e2cac267886910c621ac04c8ad912f2025c55f84cf095a2dbc63d895702061e0c074891b01b9040e05f831918ce186c187856904a6242c48d889b10162f6a04bcc310e262a8c1ab83590c6e18d438c815506aa294c35880a7012e15fa04ac1250996356c10c808506b62afc1f58ac3096e15546f58ccf0742030400584cd19c233a46258bb107a62fbc6948837084a1dc450d8c85146e211469887c915a230d46f986ab10960114595810309d613fc4a987ab08722dbc3738713069a0c3c091809482072afc022853f0e9a0b5c71d8bf5109e2afc022853f05ae38ec79b8e7b0e9a3c243b8886910c621ac7008e0918ca391472f8e73165e1fdc081891b069a12a41d64103957e011429f82d71e6e29bc26584b70aaa24cc3a684cf1e12242c3c1861b0d96255c63d8b6f0e260d3409183ad130e2b744c188c5090e1bec0878069154e23bc5668aaa81332b0c18c84c9013219940a58b6f0e260dc41ab835902050eb673d8e73165e3b2c55089b30b3e39bc7288e5885af2afc1e782d701b60eb428543eb98ce327a1adc08506b6188c4318e010ee237ac6ad8ccf074203040058125099a))) (q (q (ReplayFast.packedGroup 6 0x10442818c8e92b325642244afd8a4a07fc5a24a9d959214fc54e4a7f929629fa57dc4db1502141a4d8c76913612be656286d106e21c4a478cac911e20c4a261c76b09850c16173830495e32afc020810701b91506179834a871324cc2a0426784b60974133838907220c4a571cac517022b7e189848715a30c1c5764acf827a08a255aca6314891f9e56187e3136d1f663ec87e70dfd2a9e37f8bc4954717b40338137045915ae2b58aca8df721ac59e86650df52a5655f83cf11352a4e3698a7f944e27ea10ac613053a08541d64a3f923628fa3a8c7510cd9014e514805294bf348c50d8d3f124128fe5f38abe87db2b2451983ec92033b7c4d08ee091ab19e448045b59a6216d22ecc08111a9083610685d88b5324cc2d441fd83fa14424f8c1f313e1288648c8ae2935b127c4d649f99266272e26d853f158617fc1bf45c5943e17124d9c30d0891243e5a1896283170c940c5456b8a7e15aa478c617060e114a408cacb14c22042477c08101c5235e355806691ab04ec114437b82820dec0ac481190221e023f6cacb0a421fb2468c135045922ce5df82cd0ff9107e186855880ef024c03b81d4827f107c09f822c913b0c1c22a48618e2606ac116877b10af04e4630484992660dfa420c94d1591154e2c3878089371684426418b83162afa1c1c553093506ae1b883770355062e0c586211266242c5bd437f91d615ea156ca97045d09d643a81d482b335146a3827f02b209d41bf838284ef0ab420d88d0835709dc0d5465798e2195c63745bd89aa16f418a474195862b9c3a04835906a20fe183831280cf17b403383128fdb29f433747d7815e0c3a3e8c0ef0fa11f4e02683668317062c5658a4f10291196235846515a91f46066844a8f932ad456547b9960e2b2a3cec66715911e1e3128af884f724cc310878684ef09ec13b83128f2f1844247474595860af43a14175840605d2234c537029211a422a473182920752373c89d1de9062e0c58abe89ef17fc26a882915162372075c0cd01d60d92033c08700cd131e13282ad0f110f8e2fd88d283171b9c15a86211036131c192818b081a02c420183f915922f1c4998731175e2a2c2ff878d0b46234c1868745176603ac1b9815b02020f7c47583e311020c0427b8a648e632b0c15786e689ef22cc17e418b8c4224cc37382b50e6217fc2af849b064a13dc263890b123607fc435886915ce062c15b82af05120ae455e848f0c862a2c19e84931592037428588928e631b9c1578ac28dcf1cc40588b3b08221b9a1afc9bf13820d7a3c6c5b900ae18f2398c3250e611d16186883306c90e761d583a70a110bfe17f839c8e872b0c29f81530d611cee561853f14411cd606680eb0c1d1cce6918acf18691cc62af863b893e05da24dc49b0c751c6e231872f18fd1bee33b898a8ddf1f8c31444f789ee100c564841915860abc27b80b11676104455f86e7831619ca354c55f017e1aa236ecac90292117449a46ab84b61aaa368c0cd01d62bb235fc92b0e0513de2af86d11586131c19286bf12a6206c5058a61131619dc36e8a6110d621a427b46dd96da0c34434886b12660d6459e8587121e17ec45688d88da3254c5308a948d7f2ca40c5848e8d5704e411646a983160adc4e9468b9a9e2e72341c7a715e209e2131ca3704c519ce30989d28cb71e742cd464f9c46212a31ccbbf0ede0a0a317c4ad1315187e3a18dea8ba71e3450780988b3f167c3a48e6f0fa21ffa2d4c5ff11ad15fe02281791039139e26a873b0dfd11ee4988a890fda1e6a230c5b715bd0fa6557800302b10cd619a83e8889b188c05f88e8871f2b0c3f0874f071d11162db8608888339bc23d41bb83fe02fc0dd44399522383221bc64b0629084610887d6871f2b0c3478797071d106e5a7859a8833298420d43e782fe0f9c57e82aa80ab120c02a4417882e11821f6cac90d360fb21f2c7330e410e3e2cd8b4f11a90d4e638864f18dd0d36398873315ad0b5e4eb8c0a810b021436e8df2837705cc0dd429786de0f4a138c64f01b9098e706824d9c462fd210ccc451c89040e0b989f8812f147c1ea8b1e810b3834711884b109a0d4a02ac859010a2afc0228863158a01542d4891b06b101561268085024a21b455f80450e9a3c2402a82711bd6333c1d080c10016312c5d88463099a33841e98bef1a5220dc50d83c90996327425b8ac3052e16fc0fc853f1a623cdc73d8d1b177a040c5ce8ecb146e025c06280bf0512030c148887b1ca2316c12a8bbb0f9210dc22288cb0cba3bd47708262812f37ac66783a10182312c5d88463099a33841e98bef1a52286c6988ac3177a2e7451b81f902063b2c68d800b106e0f242df86cf1e6e39ec02285e91c760b5c2658c9d096e2b0c14b81f90a7e03245bc85c505622e0404b84870a161c4c0858219154d0b5e62d83590f92246c32e889b069a202c36e8b4919063b84728884885ab1494046822a84e3133c434886b0eb20d645a0891b18f612b41a642639c76314a126c085024a0b5c267886b10d22b9c3f08abf10da12dc2658c9d008a01540ff824d010a133c4368abf10d221ac02280bf04e109361ac85ff0c4224cc13889191236244c2c988eb18260314061834d057e1f3443d84ad0fa6142c64083e5112621fc32d421983320b5204bc4b709963274206887b16de020422080df0a32) (ReplayFast.packedGroup 6 0x1fc418783090ab22d3c224899f02aa1f9459989888fe305ec0b587f08eff2b2c1468291052a02dc0158abf0186218c562821f10da0d6448d827b018a05ec0b5848f145e2b2c43689dd141629745b88c63027a206c3bf87d7131a149c287853f07e928be5178acb052a0a34293850f0a7e2c545644a2f945e0c7c4e2894b1326264440d813d0cfe0d244ea8486945f2b24272853f145e206c05787f10c2528be55f891b068201123f8ca9f152e28ba3ebcacb02d627145f58ac9153a2d3c57984e487532f745b8421f84f62adc4318ac517a62afc3118289051a0a4414a802b017e0ea456589330186031418f84e5099612dc29f850f06b221b4435852712361fc433285fb0b262ed428f8893147e087c2c48a2f0fad1fc6367817b02d602dc14887f114ba2dc409e881b015e263454f8612956f2b244a583f48753133c4998abf063e061c0bd8ab7121621b448d895317a6293c6008ac9099a014c3f286cf0fe22dbc505804518c60b1c1d48aa50e4205544164c0190d221ac3744bff92a62c744c78576910f2b2c29f85068d232b9c60943879e6e3b2c1c38b9d146e38347118bf5109e25ec3488b2f1ce6394472e414d829a221a1fac3f515912f4e26784bf17a62b220d4c1a9199d1f4e5628487099a1f4c4ec4bf1890e0c1c1b24bd9804a008409b88751881194e2568a0b0ca52eb609b8ca496af12b450583fc85e70dc4179402b85222afc06280c316ae184443d8ac9005601cc52e8b1480572afc06280c3061e02c40158b5710f62b24308827b06b2246c5b88b14886f2f0c4c9828b0b2e1f6c47584370c852dc6256804506812d5e5658a4f102927fe2bb8bad13fe25fa4c7ca1d140227ea3f4c99316ae263a378c6810de11e7654287e9144630021ffc73f036903465ff8aca816f034405b8acb07fe10043098abe8ccf0dc41bb8b5c87eb289c5f840b781a2293c05b83f70802199c56440b781a202dc3098abe816f0ffc1fa879c805702dc015830e94e304ec0d840d181a221b2439c49713552186256849713f50226089808901b11dce1e7804510e503460688abe8ce7150c540850e8307060c0b68187151616f2068c0d109511626043848716e114263ed83bc86071f9418140d181a22b2c52788148607162439040d1817e0a541488863158a0a3406280c30512188c2918303018a030c148828d10b2314c2918863158a0d6448d886b10d2142418d888b185e04d40688c188a130a541a780bf1266030c062828d0c460c3c05a80af0a1e1c4c40583710ee62182181c50910b20c0c48d8358860729c45ec834f0a2604d4339800105de0c0c405893310d621825ecc1b117b208a418782ef183d2f663d18a75185e0346116822900ea03445ec48618a86218446b853b15861d0456487e30bfe1a4e349837e8ee71d643b94c538262011418780af0682246c1ac4a7190c62b143198a7110d62b2456d82e50636184a624c91b068131164d58863158930ee09a8a2e986f100c60446bb8d7619b24ddcabf008a036a179c2f3068d00f601e89bb154a06ca617c135002e3174291806487cf157c1f34c1192962b4a2c5c5fb0b16204a260c5ab0e5613023f3c7e7182226da46ecacb0a862a2c287820b158517de2fb88e511b930ae35e8caa8023031401d8010985307e411643898bfe2a2c1c44c2790c621647008deb175530962ff89330fc61884321454f90d221ac2a74c2192be289c4fd4c0f8d7a289c4fd4033913600cc11d4bff92a62ffa606c17318c5302624f8c089817150c5408506937b0c543cc87a703fe0b52414c315110220a44de4c09864a26aa5ffca630f010cb61c08aca810b19740424177865a05da5fdc49f008a1d2a5fcc68114160b4a5f9c8bf011e036a55ecac30b022a0455e4bed8c0217fc1284be9959214fc1f98adc93b327641894be7944e0ee25efcad90531289651288d28d6b172435a406b80be01aa127c24f0d612f3e046822914c214943c84b9593e22c4c62a4b5995022c764a98c36962b1b3c53f4a338d7a29fa2a5c5b71466152a15ec2bd00ae0752029c53f00a5176e2ed85ef0af12a360f989d48a87150c5468ac895272d6440d8340937700f4429416982d205ec26a88be91e7060c0bd835287670ecc67980c10742333c58a8cf490472c745ca405391e62b2a008c01100a51ea65648ac30296294c0538934883b05fc549427784ca09da09fc41d027d18ee192863a8a17142c565478f9462208a2cec49f18f1083e205820f145d141e565859d0a0d020e1cc808286c721b41b142e586460b92261c6c90985106e561841b0f1d1a0e3d4868283ef07dc4dd47d5801e1f5238dc71b19552f161058bce966f2cdc5654bb3803e006c0f7471f804a00840f741cb82aa072c38f481d808a2072021c04316b52ebe4c88c090acd21064a68b3689b7136c29f884114ad2e561408bfe92d72a2c4b54b5b86ee08ea5a9ca6914d62b5a5a8c4cf13f526664cc88d2921b282c53f48f3921a23cc5c387948aa7154c5654aef958a0dac577836c8ddb3bf479a86ec969f2b242298b0d089d2cee12d81d702dd2cce1358720965307e4063822c963f18f408686489043127c631425790422b12108c2571585020e041821096331a04531899086c70c34441836285cb0c241724b0b959221ec1838b6c8cbf07cc32f4b0798fe1cbc6554503881e)) (q (ReplayFast.packedGroup 6 0x295a16dc2a505662b5214ac863167a2b1418d8397061d0a361928872846334f46a940718fbe1fcc56b406d95922afc1718071157e02fc56480c501862b2c499831b0c4621ec1478bbb180a2b0c3f585ff052201b42d88ada80e303140618acb0426188c43d80bf052a141c5618543051a0b6c0388afc80db2b0c0468525042605540368afd04621d4c32d42db8fd6150c29f82da808f282402342e3957e2b2456580c3018a21ec1718abf0c26031431180bf018617fc5648acb10f6122c3f5846115722b12171cac30a7e1e82146c623158602fc14f828d056a17fc13b816b02f61a3c4de878885b717fc4db868f05190a56565820b110d0a463f58628851b1fac4fc428994c2247213dccf319ea1ce439f8ad684d32b244a58a270acd097648d890a84970f34591409f9416027a10dc2f10c960d7a106ca0b0b2106d62568c20816f21fc4fa40b3843e2072042c88106be1902029c81b131500de3df85088057206c1a34019841a34c45618037005602dc14a8291051a0a243118abf1896031405f8bb1104e24cc060800b00322b244a5827b10c637ac5628e0110d221ac3b8805310d621a400c8ac90ac2222a029cd1b0b7e349c41c8d3d1aa60f2442386cf0fca289c02986cf10c62b1413d877110d621a47008deb1592316c73d8bb1010a1f94499894b0496293c53e8bcf027a130c59e85fb11d6162a042ce3b0e9a1ba431d85a11e1229fc5058653199e32ac4b186b3070d014e1e88ac3159224cc26a8bc7128614a44408b770f65011e02284ad0751006655f820d158600ac14a8291051a0a2413d886306b22b1448d886d10d6006430085fb093a2b6c18d8613008e14fc34f86b10296014c435886910da1b3c52780b50a8e137c4b98305027a097410d8313147e00c40da405389ca02bc12e8ca4808f21ac33288691596154c5304019957e02fc499862310d621a443683590d9e00ac14a82910b260b6c0298037157e02fc49980190fca188c475832f0cd616e413d8863158a1dc4435886910da0d6448d8e011bd6394462d8e7b018603141068ac3005602dc14a828d051214fc0428759149e3cdc44384e50a1e19ec71d852709aa011c18e8315102e0b3c059831b061e15a4057895716e2264a059cbe511162752023c52911b2121c023830d0b1e3c22042c20d158614fc01b8abf017e24cc00c87e50c4623ac19783590b260b6c13d8863158a1dc443588691c0237ac7288c5b1cf600ac14a8291051a0a2450a82e3010a0afc56286cf12a627fc4c78c36810b3cdc44384e50a1e38ec29384d50a52021425f8f09008e1f0c4458055063602bc1344085957e02fc49987e50c4623ac01b84d511b20c34294866b0b7221b41ac891b10c62b1413d820d158600ac05b828d0892114c1b2895902a20ddc243826917d60c74057831516e2205c35188bf152e1ddc4ea40539596254c60b8a4f057e0b8c4ff898f188a127a023cbb1104e03040058ce119d22c1c694883714360f244238abf1a622b0c68d8bbd0b7e19ec5ce8963146e011c0424019841a2b0c0a98abf017e030c01b802b016e0a5414682890c46169c00c86010e860d74358401990c62b14266863b15860d6448989191266006449987b7149e23ac56584d50a52107c46c4019902a014c39d874300c2027400c839f01661b3c50a8593057e2ffa059c3591226246448d893310da218c562888709ca143c1cd8527015e02cc5b88b6d1296168c3ce88a9086d0d762a187b8859701340ed81d485832f945328993095a21da10fc4ad093e27ea0cec19d1585083610680bf157d083601b86230fc617fc49988eb09aa168c311828d052a02dc0158037071e2afc2ff87e3126623ac26a86ef184a087c14882ad0b7619cc53b8a890a4e083440b82cb059e0b041f2881717ca2e1435189eb13ca1ef430a83330db20ffa106c3150b5a083432588c1117e2464407846711120f1441d83c706ba21ac59e87bd0cca1a5458885b30f99119e4318ac487cb264c4c6813d14b90e3e1c780bf157d0e3e14682950056302c01b8623055b1f8c2ff884884ef17fc499856484d724cc4b5424b829a232a10fc7610ec62cf2070cac30fc617fc1254037957e00dc561802b016e0a541468623017e24cc61286ef1586119c56187e30b620e3c3478adb12ba0d640b287630ce629dc544869104ee2aec20d85270c2a023c3d388b514020ab201bc31f00560a4414682890c462afc05f893310c62b1410f827b06b2246c436886910d615646008a4f1592014c0708ac9123624cc184844902aa054c3f286cf182e0b8c1f2813d0cfa09ac33f81b5140600dc1b443e589be17ec2c982db057e27fc50e83e481c3184c18d815115b6112407085fb118e0c3404788d312de18b412a806113660c4a2acca2f051a0a4414a80b700562afc0618863158a087c3bf84ad159624cc4358359018a14fc28785270fe222a44cf828d052a02dc0158abf018a030c4318ac5043e188c14880bf126621b41ac891b04f62b2c3bf84ad0a7e143c29387f11036202c3eb886b063e0c2433f89910cca27942fd858912962afc18f8559089205543f286cf0e32164c1b48487022628fa4cfc6130636054456d85fb164a267a517cac912960fd24d9c0410b26046406c499f9366236233fc31f027a19fc4ea804517b51fc629f817b02d60a2c4a589e513d6) (ReplayFast.packedGroup 6 0x1f8c5b247a194462d523cec467189e27dc04c477f85422c4c14e42119586306c108477d9dea273c77b451d88c21474667466399c2198a32ec24d0cba2004704477b8bda08443008a248eef38ec45d476f80220c3a079c37101e51ae60bf82a284931f9435c82488ec31f0c14c474f8abe0fe4247474991de2afa230c46118fe2fbc58b83d280b301643a1433f90360cfa3a0c929049114f629c853d13cd1c96020823a8e4717045cf85b50e3716fc35946ef98fe2512374cc4f128901e64108079150509ce2fa827289cf015c38c434d91c60d3427346e39036254236fc9330f191b6600c82a28d93238c1a646c78a0e286a359cd2f189d1a765618d310b7e19fe69c868a86df0dbc63f8bef162e0a5a331c10b19d22fbc28e8ccf052d13262318c510e5e333a0d3c4c90a0e20dc50d81a680a3042c028465d9c4a2fd2320ce2517ed180e712884a883f2a4420f45eb9522383a2f0ca37083d16f651b8e0e8b6f35445ce45b59aa230d21d9c3b31a4d162e1d98d2880170ecc00540c18182349a283c0c11a511326060800a89771acc2f544678d661972231c6b31a4911865d88462886f2ec4413436f86de118a212c15f02ce058c513869c87c7276456243dd8b6e2b2a1dfc969077d0f364208aca8793008428343bd8c36176a1aec43715950bae5048b70857b07d461d420d92a608320b8ca7d11b900461938010825305c4094427f879a1182133c5f90ec6204a10dc2eb043505360fa814c83bb24cc1f141d58b5623320ddc04f1bd621620d3cc85173505065618d310b7e20e2027c04f10c5042e1b78826820728a44484077958634c42df8230809f013c1d080c100ee013c1d080c10016040c68d8d27106e0f2452f8bb10e3501de5618d3100ee16fc1e48d531a7a34a45d8871a8207319c64f40f385ea1c4a027c86d199e2ec441380c10016040c0798103009e333c562818a81e7147469488370792286c52f8d1b0e9e333c3e18621182501de6988ac3001616fc41c404f958a040c00c8bb1104e030466786c500ee03cc08180771762209c060800b009e0504081810b00ed050668d85bf1a4e20dc1e48d531a7a34c43b2881481e72b0c69785b50eca0f240d38b07084a1f8468d8d271a7a18841de8d530dc61b7c0798a0f168630842c58057090e2b242fc85e10ade24fc33f410b94ea333a079cb4312ca316c4b18c4b00a101de0818bb1104e0304565804f158634bc2da83c9034e2b2c41380c1199e2c1c2128d1b1a4e34f46a9896503aa2b145a18a0f090e09fc00c80450f6a312c4b1805118b6015c0dd855b0aaa01dc56280571686283c24383cb1236050425d83dd06cd01de06e80f300ee042a0eac62118261d843b18b3c834f34a469e892080ef12ec1b3404f82062b145d888270182002c2de835d104e2c1c23382af158a00640b9820b054615542ad8ccf159213340a9804f084a01dc62d86211896014408e81d503ba069c15e8b6283ab07542dc8614809f2b240ba8153158a133429f87430e76180c416860104ce1f4c49f86411592054c264887b009d190633585b906d20754183887486bb34a441b83c914be286c68d8ccf0f861d3c1ae8625193d0af628c8b2880ef054c56284cd199e015c15e81a713aa01dc5688874884b1f0c3a786211825040e5d888270182002c6678ac50b7a356c21285b5106e349c6948d1b0a3a16fc0f98173055e20e408182a11a62030c32081f313fa2b2c3aa80d08c83198c0f98827199e1474562864109f6053430984670c5119063aa86c70c82315c3be89530f01198e56584671592054c43d86290cc51b1e0af815d16791aee25980e48c832b2c6678869070219022dec327176216f45d888270182002c193800d1ab600441d180c919c216e46748621160e34a441b83c90c2a286a2dec425104e0304005800d106e34a465580110a3916d66978ac3001620e441b876f1a36349a2a5cbc70b79053e36487e50a9504a60a78128885310a42da465998e2196463743bf8d2e0efa31cc1f90d55080e0468525040629422dac6390b691a8e25980d700f9005600a800d18ba17622c4cb45026e0c4c2598588814f029c116467f957e011412e80da8ceb044c0828cac8cdb008c00d85ed010e07cc3bd45978436165a32dc5ff1266234a325ccf319ea2ecc39e8b828a6b023429a46499596148c1f981f90ad5190618886750d75144e2af84030a2517162af85c48c63319465488010e91013e314804e87df0f6c26583ee8c5b2b0c3f586950d8d18a6564830916d918564998290866726fc19945bb811a18c22dbca810b021e52130c7a704c22b0a03bc4cd090e06ac09b81d7029201dc0b745ad9c022b143b888468b4f065c0d74591826e30a22c5c86b0b15163e53f8ac88b170e043368b3c8b1300fc07243e58b6e1fac1f24567858e1c8a2b2c1730ad9156608289a68a8f05fc14d451d99c21cbc1cf45098ec21b52283c01b00462d72261cc030cb9122e419892e88b72b24183845b169d119e6558c2b121911862aa84ab0a3905d62058174886f148c1f9850e883f210c42288011c190ffe34a874087a72ec41e943e58bfe24ec32443c7944e1b3c57543c583be1c921d4cb8f18690e7e6748c7e871f2afc02283cf152a2a921c3c3290f550d763f08898865f231448d8bf2806703743a5803285e3082c08142e394fa))))) (q (q (q (ReplayFast.packedGroup 6 0x2b9c34a841a83c7115c25181e28d3b2b14184832306c906de0b981b68d332b145f883128d272a042d445a38b462b0a330cadf1589190e30b889d062518b642a8b0e8693125c19282f506e20d222e0c6d30d9e322a2d2c5f50b250ef61de85a48b6f1cf462145718ae22b2a2d1c7670c5912c60c784b084232b0c15881f30042008c0ce8b0d042113de68d845d1a46338466783d309ed1686345871b0b6d13a656181f309d10f764a9856c80230644008438187020f721bfcf0106fd11c676a84708a0f13dc28385c113520efa2b6ca0b0d7a27ea28ec85d10be146e2f38ee088bf117c51d45078dd613de6978d3915862e7c2e9872288bb10dc28e4455808a2bda20bc58b1435016602c8acb12a6298c3c0875f0eba2cf21dac56906810dfe42e86ec869f29ec3e743338f560cd2171cbc91e12105a165c14908ba1152160c51b069d0ade21887ca84cb24cc5b24225926613da0ecca0b146506b63f789390f41063606e8ae11499061605f856c82570ed418a41299e121b9202cc0591ab6394437f812910b237ac3b8804f02560abc10589fd1e1224cc4358e7b189610dc0d68ccf128a174402285cf08c2316c311886312163804434884705c606146338b250d8e238445488ab0b9632142d082471d96179c4a58b0505820d4c18b879b044a3b7c48089a503b9061602c8859025624cc0c6820b13fa21ac09482af035a173c311886905c637ac02786ff0ee2218c70088471216246c06185d118b6312c6678461008a05cc21b8e7b0aaa3c24006874d1ca2356c2e1831106360c3c0c28ecb0bce19e4132867914de12bc2f38ecb10da246c21b8ccf08c2141c4a288a90b962c145b588430b420d4c25689df03b2118c18b8895068619845e8869d0f3614f411287cd105909962d186010bfe1d0c3638edf190a2eac327884d12f6216c3aa833509761b947808bc9165e23ec1268e3b15ca0bb40234247826206120d6c0590256082c4fe81291416252c6074185808a06120c6c0590256082c157829f02e504ae0948059158617fc54585d102e60114499838918ce16a4435824711c6170c61189950256242c0c687dd0fde22ac26c88a91286210c0d681df066506162548184848f2b0c311899b167e1a644db42259bd6197443941fd932e2662095cac315161a4c4db41298dfe2b242668129164205cc435800d044a0a1c06181fd02a614fc585878705960c6c095824715b507f6434886b03fa2b0a123c31318ce20b2112c0590b9e0abc5618c67193d07f66338b1081fb03f433441858c46030c309890b0ad20bbc62441298dfe01640ff812915860abc0c48185053e28a430981fc825301640ff8173053e0adc15782b50bfe24cc0948a6f0532188c48582470dfe2b240b981ff00b20a6431181d3018a030c43d89331216246c2ff829f056a0adc321825305722bec3398175012e08942858c8f0ad228fc057899d1125091e3f385a906fe22a4132824717ca29744c4412982e607fc4998ac90dfe016414c81290c46030c30981d31216246c022856905de21c204acb830e9a025244cc37307960d2a44bcecb124d1bfe562886284272b5c37f8a770b51045e64181170af906160c28213053d1f2e21587128f3f24643e5879e85c7299c4af8b7d05c521d6514829e90e72a1c439473190ea1cc41894891928a0e7a444c4bb066921ce72288391cb225ec425887290ff323455d8b3c80a32514028487390b62cbc5f144178eaa3c0443984168b4b24ec4a085a490e71b9425d48519da62142433cce917dd200e4018efe88e311c4777485d95422172428caa11ddd212e72f8e74907339744284831906220e2412cf3510cd1eae79a8b8c8eab3cdc43345799e6e209225dcf3717190fde0478578869b237c1a642538eaa094a1f8c15d02be2cf2146c3f10519093e1278ac2877f118c25d43bd877e2b2215ec75f077900461fb82bc801b003400842c98f560b22231c46108c5212663783168dbb2b2426686dc80a3014463f46b7944e1b3c4fd462985da011a2a0c5a1109d062656484090c5105061b8854081a324cc35b4059808a218c562814115860344319835900320abc1058b3d123621b406d831b0ac206243c3805915911e1e564887b0c520c3a0a0cc9f0f0d04a61098128821f15f408783568017002c0a0483b8dce1df41da883a88173bd477b894708de258a095c40b02550b266ff8ac508720b22422cd3908c61dcc628484397c2225a01bc75b006d21066a382611a890e2e012802307150b26126861f0cb90346565875b01a1029605282c890773bd477b86e713e6273c326408981122afa41bc7c5140e2882199ca1914020cca3b9c71f12c50be602283cf05f21dcc5968bd69067044c61247178e1a1c5c4fd4827861a236213ac82d04e917062e086ea902718c472246ef99d21bba3cdcd310f362b0a3f9c2af0547006415147f18eb62ad2320cc650c811b7636e88f084a7298c12947ab88721eaa32ecdf30cb91e6e628879a8faf31442e0467f9a4619fa3e6c1531dbd19762f5865c84c71dc413144d189a2123a3dbc0191ab507b628c81ec8f6b2b0c69885bf19251ece29188d68f571dc412647338b7e1cca3cdcd390dd716fc5cf406b80d201aa2decdf30b79139e2dc84e68a6f288c542879a889f37d4375444b9592112c59c844e8a2714dc28c85128f4f) (q (ReplayFast.packedGroup 6 0x323a041c20b017e0ac404182a1017a1d42086c85905f232ba05ec94b079e2b64314841c812305c405e806f15961fac08680910c4601b4513869b129617fc1f8826515162b6c3a985db02d620a20d8cb9f0dfe06c2048c06f008a024462b8c9e83630efc5cf410d808a0f3c05f832b091a10bc1d6852f021a000417686d313360f945628397008e163a0d3c045091a2f7a0ccc72b044501be02c87410362218c5628859189611745378d311586356c670804503321d3471d8d5b02e22b2c3a081b1189610dc02c845d034e33842c58a1b190a218c2d68ac50ee2380442c8deb175609342a08ac31cf61cbc0ec879b15923b840378c5b147a31c463789f70816046472888fb165e1ab442d8755066a12ec3f38bc91d9612a45f4843305ea23fa0cccccf07a60ea43cd818719e633d438f8911124602fc5bc858d090e135462a85e3065e07940cc833e80df2b0c0ec8ac90a7e282c35e804510c62b1442c820b017e0ac45bc852f033606840378859081a25544ab87a90f06121c43683b480df2dfc4368af9170201bc0ce43b592360d0a0d8c74d0e8238ec0b88d5b1cf601646708859086e11742c58deb1436069c642841f0cba15044318ac51c021dc44a48c4706b62cbc356843f00b205c43a68a6f1cf61114254893310b2011451381d9129621a46578247036229fc4c78a07130e0cbc47288df11c623840388537076a2022222cee10f5a28e47288e58887f10fc76581710e9a39ec2f388251472394472c443f9dc21eb451c8e511cb100f659e87830632246c56c803d061d0ed65c8843f062906c609886d30d96063c0d88783063210c448d83b4842b0a7c0bc821480df12cc03743bf8d6611141df403d913600f23a8c8631589130e62584c28a2b39ec2a0835b0a291d066338c9e8a8f041c037451592f6213a248c91b01b905c6565817108062b2420784110c26157c2448c8f0a8e080445141bf95ca242a037c04106ee01ba0b8cacb0abe1dcc19281bf0ee62b2c2af817115921e2a0dfc49f02fe0e44541848f159204f4241881b037e05fc541813d07222b244b083f118ce170c188818f0ea106fe561820b037e04c41778c8e837f29bc5b589e082e305c4537874115861dcc1928acb1822206c105855f0fea2dec31181be82e32b2c3a08ac30abe05c42b88ac882e3216402c874115961dcc561820b0abe145424b86bd04160c942af804502fe2f14248874f053e131415a8933178e225c5ba84c10686236c1b98acd02e11d063b98acb0abe20e402c86bd144e1d0241ccac90f151d0654587eb126605b43a04773958a218a301cadd11e111164798098830f1dcc4888c3282f724dc222416b830e05ec0b587eb0c0510a62148838912f1af451383b8912b1d341ad4845947a130a3b9cc5b06de2112261cc5b189e1dcc26146d982fe1b6436b429b943e0a6a2d7ca790b5d1d763ae89268be32b9c2f883108b171fbc2c546eb8dde162a359c7d70dd61acc2da44b1944e12c2448c8fb0e991eb659787ac8f1f24c43c745798c8237ac16685070af10b8e765854105c5222647d88728f5b1ab422f461f9bfe2b143d687cb0c3e2522412c85d10a22092427c85b165e213a171c97b05c521ce4bd8b2f109521c676585e710ba213e5e488258eaa1f9c25d8334900b3b2c2f388248ef711c476585e70a3a2012327ca27129615b2112c6410c9e25ec42d874d044915e639e8b2f0c9e39644bd877b0af10cce76585e710ba214419948058fce1f744024813889e204a426c74d0f290b8e47d8b2f05c5212e5e4885d0665210e2b4869886671f3c3f38332878b0f1438c46a593f621ac2e1457990ba21442bc43b98d4a2d1c1dc42e39d96179c17148399472113c4098e588e872b0c10582af0e8520964938efd0f31202647188df1582285a3ccc85f02521e62402c7cd1dfa1f4c19a47998fa61f3419a479387e22c02301c799062a1a3c3c944b98cca12e22e9ce510c0512e657384b885c7216c17145a18d16174c2d047fb97921f9a22fcc9510be1d5419a84bb0fce117c094422591f61d5459782250669132668d84c88af315e43f38888844b2f243f384ba82db05b40c382248fdf10dc448845c8ddf198c08586ee82533c0c09445799e0215e23f3cf0102511f7676988048bd737d42f547d39e1231323aacf090ea91f3e78488248f9b3c243fd464f8c9e20e2301c60310711f2e327884c8f5b180c42647a38c9e213a3cac603109d18c66288bd08a0f18c472344c98992141a1c0c38115951d9e50987948ddb1d9c56546e9803a1bb21a4c34915510e462af839089871ba42614207840e20221a7c93d069d1e7e506879e8993014426445b394b229cc52b447b945a11ea1a2c4ad068914264ab86950a1112e62d983108723100c3c541e389720e440f147a1880626b21caccf319ea07ac1ca45b19596296453987908423006c108428d943e0a32148c5b105211e5654988be833b0674571405180a211723c5c32513591b8e371830e88bf117c44b45b38d2a16ca398cacb0f161e520a3c1470e611e2e5c3878a83471b2c0d1477b94721d323b3c87b110d1d7622f8eca8e7b1eb44254731826e2cea391c7b711410986130892488c7333c2318d1b0a0d1c6e3b4897e83f704d40fd87a28dff27dc1df46ed8042009439846e5803600743e946c78ef62b0a20dcac30622) (ReplayFast.packedGroup 6 0x298c5648059090e1c4c40d88bd123e177c46a84df131a292c36640599592052c07d808906a900ae13e803300b2091c42c8deb10c638046ad8c5b0cc6338417a8417190a2eac4a98a6310d621a45be8ac911ee0a843b881bb108e34c4561822303fe21b40958ccf052e3b2c7708e7b0e9a2d046258b3d031e061c3fc83a902aa2524320884d12f601cc1e783d5079638ec623835b165e2f247288e591472249c3cc8efd1dea3bdc346802a80e7091c7658e7b05421dc401981bb10c63804423827d00b221646f58d5b18b6198c67082f5082e32145d5812b199e0a5c6988c4b030e0ea44a48641109a25ec4a9886910d62df45a0818f131e16cc3a6834f158621b40228a631dc2020c25689db140e011c0398343176e206c71d8377154e311c17d87df06b609ec59786c117920b343ff8a39124e1e6404a85ab0e6e1c72041c2471d9639ec1508771006606ec4318e01108e09f402c88591bd6356c62d866319c20bd420b8c85175604ac66782971a62312c0c383a912921904426897b10d221ac5be8b41031e2cf43fc81550cf20c6c338874d12a6298c52b8ac911ee2b0c11181ff10da01147708c7b146a264416986f910360d4c67a880b068e26741a086c106e612ac166850706b62cbc5e48133008a0e5c3098083113613ec5c986cc826738ec3ff8a39124e1e6477e8ef5005700ac23582db1059022604981ae80e700cc531886b04462b24150812b04a62b0c105886916fa25fc4368933072e0f3c022885912a612b4023881b00e6030c31180c50c262b6414a887b153a2904044813280e701140398c6310a60e3a044c2bd195a0224525412b848e00cc4a98a0b163209f435e886b10d22df45318a5705be0bd4561879f159223dc11182a103fe15b4516898f15a62fe434089331682137c33881550df21c3c388812b119a18fc31189050bea233c34f8bed062a0a9415983b70aee0cc43d282c703721bc425581a108ca1d8427d8934858f21b440d886f114e1c4a095c64d0255091e019832b04462b241f9853f0542082c163803310b2299c2548045026202f4499886b048e21b4434827f007a2df40b1896d0d96295c58087f905821b34213805486572b0c633879285eb319c64f42c7806621ac42c86bd04462b241f980bd0542254c5318a0b0d02094c5bf8ac310da21a40ff853f16fa25fc16084df16810b065618ac902aa1b3422c84570842109c389837706e60b6c38242a1958a218a13fc0b505de254213ec22315920e445628862844700cc4a9854e842b19042e9889110e505c60a5883e82d720ec2d289f281d31c4c40d891e8123125c19282ef00de0d44389406f816a0bbc1c3402b94ce0d5c64185e311ca05a4020837703ca00aa019c06f006600642f4403380de2b2c367817102d618844318ac501d2133c50e8a2d042a058c0b3875704fa1efc3e2839113b627940198a6f0cf22e5c4c881551266202438189cf05be2034225403390b221b4037804510c62b1400c816b01222b2c5f484a90066246c1ac421580de21ac434888a81d301bc4318ac500321f9431081710d9e2b2c074821502c6059c3ab827d0f7e1f14022839114de21b44ab8b97043e1a244998359123617943b388091192307210ac06f10d621a444540e980de00640488acb02e214fc367820b056208540af816302ce1d5c0228b11172e055435880e909220d6210ac06f10d621a4445409f92ae027a0b5c05900de1b3c513821500321e3c0b583590c6621ac5b487bf0f8a246c3528b3d0b8626ec43684ad0d2e1b54022808f0b8e1de41a68766842b05c4565855f10da32bc3d0417182e201bc5648045144e1b3c10a8a6f106e252c2b0886d131e1f6410f8b3d0ece07243dd421580de2b2410a878f008a289c3678a6f106e252c2b0886d10d2087c4358759167a1ef43dd81c90f7e20243b342158c4a158459e41a7895203cc436417182e20114037849f02fe214c4318859158a00641ac891b113618120b8c06f0f8605ae3108a150c661d5c091c86b15b50436163871d07762ff205ec3d5094e155416040919586319c64f40838416069a039c04502f205f4091406f80de01cc03685e880e705c40ec80451296289c5658091158601bc1e78859010624cc657807302d62b2c03780911586020c499886b008a0f3c36580bd0c462b6c656808900de0f3c0b8805903b2011456580911586020c6578859017a21b41798073050e218c7008deb1ab6316c3318ce1199e0a5c6988c4b030e0ea44a486eb143632145d5804f0bc21dc40868ecb0bce082c73d821500de0f3c0b8805903b2011456580911586020c6578859129621b417981ef13be218c7008deb1ab6316c3318ce1199e0a5c6988c4b030e0ea44a486eb143632145d5804f0bc21dc40868ecb0bce39ec40d87e9138a270c1a986c11ca215e210ac80b062639441128edf0a7e19ea0b5ca7f043e21b40238aad05da05ac022828f02f205f424a416b90a6318c243838f0c46184c18d8b3d011232b205ec06f0bd101ce0b88acb00de02445618caf144e216413f80451296082c1e7807300de2b2c0488ac3010624cc513894b10d6082c36986cb11620a7c0618623018a0ad456d86ed0a6e17ec656863d0e1216544e089bf04361c0a039ca7f043e21b40238aad05da0dd41b9821505b6145c29c850f0a1a0e6405e8a5d00e6))) (q (q (ReplayFast.packedGroup 6 0x21c40b89c306962b8451f86231266242a1aec9111246135a1a5c06900c608bc2938be48663011404683cf05aa0bcc563806903dd0a8e01c830e84af166c1fb8330847b17bc2ee81cc81672b6402285b90dea1c040598ab0839b182432389030479050659e89111246241431181cd0bd2135430540e99296254c7708514815b02b45628862815b03a42af80ad02fe24444918c370a962b22076c92b12722d4a074c7b9015b1cbc0bf802b12461c7c5d9849f008a0bec1928a71070a02b4397817f14e20114015871f176603a4217872f093e05fc17d832504ae07ac67a8cf303e2008c1b8858d0282149c5308acb03fe157c36c88590e2603b407780cd0546056c262886306d90a8e1ea83cb0a862dd42a880c715162b0a0a0c3711236127c19281411032247a0a0c7131036247a074cc2d06962b2c0ff894b06ba149c0338a8b158502b65648391097e2b2c4a98a6115020fec561843f01d2207c44f8bfb0c0a206c6168067010e26341d58beb05b20cbc01c80c30c26101405640e9864a1cbc0bf8a7114c2127c4a98045070a00ac38f8bb3054610fc5308325008a127c67a8cf300460dc40a080e90b190a8e616806708660eac299852d11320a8a056c0ad169d10fe192872f02fe29c4530849f12a601141c289111246246c1e78433062a30b41b880e88867205c536898c81d33054074442f864a10bc5fd8858885f1cbc0bf8a71008a00ac0f78c2d010e0d2c565894b06ba07fc293806301b10d2e4a68a6106b9095e022891112460f3c0a081ef063a095c1e7808d00560d2c55983ab0c2603940348aff0f9110a651885ae884f0bcc43642a399ea33cc0f8839505b6157415186d688432afc564811100be0b6c24e44078c82252426187ae87ff188c310852e87f72b2c10081f30cde2a0456143f195861a3c2e4878887db346c21c85eb1c020fb43da43e58b6a2e7c13e8466879b188c3108298877f1f7c26c43bb958a218a1dbc2b50fca0a7a1dac86315890ea63b2897e86f3316c42242578e0e0de412b4217895a085a1ccc5ff0c321d8c0b3c3f701b50296561816707fd026e46f892d0a510186054823500c2026c05282c2870f126c76588fb0e8e0b8c597838715910e3e01585d915b106c66708ccf052e198c68d84f70b7e06c21c3cbc90a3a1d5419a84bb0fce04a4325840b0852249a1becba30a4e2984287424f8c0217fc561853f049d0dee022835d978612bc250838486a30ad43f2854c869f07dc2e2434d8a862a2c540835d15910cfe561853f17010cc6341822e83b72b0c2df8d311a36042c060807703b503ee31186210efd004e0f0847c80232b2c5308863158a004425f83cd159100460c8831b159629844a98781107a2b0c17d8017001e218c5628331064a27bc2a18013002203ec23b8b3d10d207841e6832b86362b242038151065611b449987831152209a198c47909020046192819112a6298417d800f00260cc43c8854315022b0c008832514c20cc41e640119592101400889ab080e054450584510aae157409e832b09d21a142b9881b08d622e2198c191001e004c2af8796865704f4505898a85f7127c40e42f580562afa169c4ad1412085e5058045042d0b1e6f58771009e211a160c91514aa0c3a0acc37b06fa056215ecad914e10aa605f855883b70dbc33f4083992a217c3e78083066900fe01f81db036d0a86011801f1d96320c4254295863a0444087428d83e6191213fcc5b1a361acc5cf8a3d04fb2104487427b895a011443b425388c223b40158d1a8363333c0d84247856a1f843bf422395aa2d8c25281b2802b148c00a42178686121c09b88530b4e08ba105c1af123e1632053c55f0fe901fe03f80a6837701d449a41b991e2133c2b641a3811a14cc1154187842e294a0bcc2c910020932099c7710f9504ae24d8888821b15041ad897b165e216c5e487550fce12ec19a410984f630b448986a681fb0aa408440fb943e0fea044c20b09c9020e3d587e70eba04a201bc08f01bd00ce4ad882a805700ac01987f1006600ac041808914ce1b3c3ad8621142a00dc3e2895312fe263c04ac359122615da044cac90eb60e4440a4083958a218a039c55f051900f64f1810c805700cc01581a3156a1d7c59e402b807a12b40198083123600ac15080c9079e2ba405f8ac90446254c42c825314162b0c105853f05621b8429784ff09f61b4c0bc87a910da21ac4348b7d163a01cc07984bd130501ce0448ac9158614fc0aa8499105a0c3c04a807281131fe43c1403d806621ac4348b7d04460a840ff886d0106246c01580c9017e09f4564895304a62c7456182b10dc214bc27f86d302f22d4407d8ac9054200ac041803310c6088c0ff895304a602fc56182b10a5e21ac4348b7d14ce23dc37084fb0f5200f456182b1006621ac4348b7d14ce23dc42c886d03422be4044403d82f21b4c58e885910da2ba41ea84a904fe0b043fc803c81f71e0c3fc8a3509321b8a04ac0ad12a1020e42c8045010612b4436803310d621a45be874b13ba088c15081ff005602fc5648a6304a623dc56186e109f61ea4484408990c621b45a08b3d0a92055441680fd0d61020e0418ac3006621ac4348b7d16b1020e01580bf04460ac429786d300661b8427d8045159214fc15081ff10c621b413e895304a62d443d48af111361982039cb7d008a) (ReplayFast.packedGroup 6 0x220c57640918026061a03cc523005602cc3368639194100f60ff855f007a1b5a03ac02b0cda185a039c93312e9004e05380c501861844140803d0322157c0ff8079169a039c0488079018600f415a84c1002601cc5e38c0680270c942af80c5018618441408a2712be02440ff819100f22d34311803d0056004c24b8523026a26e43a781fb104602a403a814302ad004e15a84c10636282c59e80b7149224cc00940e7959201cc530831b167a21a40738ac912a6298429f85fb0655039e5618a810e35029e4318ac481231af401e401395921614530842903fe2ebc4e089bf14c21c0c52b821b002501e601e86bd13d201e424b8a610926128405a8325018a030c3088623007a0e0c15a855f03fe06640488199092e12845e389f481232b2425f89510a260c24431895310360cec19e833906da299414583690c1e056c31e8ba7139615d41be80d880f30c9406280c30c220a0401e82b50abe26ac2478ac9098200f406280c30c2221640488bc7180d00f60c882b50abe07fc053817f0a06127c02280c305f629c4410807912a613441c283bb0c2605dc26784bf159229841bd848310360bb44c580e7007906460c88863158906461428a4f0abe2e2c56484031811061e3bf829f0322184a070cac301c20ab20a2cacb158607e40c3850e8283206c122412f9596148459b412183ea234208fc10714b5044e2f6859100cd04260408bcc81db006c010802300cd03a65308a81075102ce216843105de24544e4830e815b282c13d409981060ccc77040398ad20eea004cabf00122b2c0568b170056346c1d989231222175c3978ccf074233d467987390e7e1c7c5d98a6112a60fec4368e7b10b220f4431886b10d21ee46f58ac31a6201dc5628e010aa601142df8771058e356c6428bab09aa1f241e985b114f63b8443384d911da2e7c4a486410f2a00e41e7842716ba2f041d581a5068100e63b88acb14c2248c48885d71c762314623881b102e0d6c6168b2f06e21ab438984a9054100264318ac503fe00ac3978cf3001204ec2918015057a12a45a582ef06461c4c42c400999ea33cc4a280090072163401589231222135404080c3008a07fc0f5873903e21cfc5d9887d0e92246c1e583d503ca088404c852714d629a4102822b09ba065448581ff079a0ffc2ad80f1018e047c161812105890266491891109aa0024061804510fa079448d848d19ea33cc01c858d0632218c0568145118a206c407818f10da21ac33281408073248c48884d50186011467a8cf30e721cfc0118c2d102e1234089832e80131cbc01581ff10c62b1443680ad10b20cc407489570d960c6c0228cf519e61ce439f812f011e002418e823703de050440d82e715b202cc1878613006a00e4197891b01da242c4b382b507fd0026097808f005607fc4318ac510da21641988cf519e61ce439f89111246026418a8113102e072440b802303fe00ac48c8a3f00c604441a5851f0a3227341ca80090211072626a88c482831c7c562831d090e07bc3978bb319ea015438984ad043e29fc38086fd15920c1c330860f12cd04be01581ff10c62b144368859066233d467987390e7e2444491812f005607fc4318ac510da216419880e912ae1b2c0228cf519e61ce439f891112460c740f7814114d2135430581e509b21d2c516821e8283218c562802b03fe21b442c83311222248c26b871f10c62b1418e848703de1cbc01581ff10da216419880e912ae1b2c18d80451222248c5d98cf5123624143a58bdb12ee12b410f8b6f01660c3c40d89930dfa1b4401c8ba30aea0732097c099062a021c40b811305a222fc51f82d90695044e04381ff0056149c52380630c4628fc076890a81d3218c562885910da3b2c0ff802b1246244467a8cf30e721cfc59e835d167a2164436804510c62b1438f8bb3028203a4089891b17b6021c4318ac5008a1c7c5d98bdb158e24cc33a41139266242a074c02b01d202341e78203054503a60a0886910d6218c5628cf519e603a400c811301922de443d830f0b1a0fac2f88ac2822700643978ad9028221ac59e886910da01140ff802b12462ecc67a87e5022616e437b80b31562103409783eb158617e4573825682272cf402281ff00562444491823d01320c545238ae11136205c2938113123622f40e4864681d338ec3978ad9028200ac68d8b170766312c3f78a5f199e0f4c0568b3d10c638045628859058e37ac436864b0ee239ec0ff89231222175c38f8bb319ea356c6428bab049a1e8c4bd896301d22b6456281ff0e3e2ecc05f80c916f20eb443d830f090e03fc080883506d503a662d84631292311c07480b3085e0314309887b025e30141f58155158630f43f585f904ae0ecc3f78a5f190a2eac126835b165e2b0c697876906f220945df859e885f2cf402281ff005607ac67a8cf303e22f7c1d6855b056a08f404c8a47113614645ba435d95920cc4217802306e216342ee843f06ba0014513894b10b221b40228b7314d629a426a85d509ba079426c874b0a6e1bcc10f435d86ba246c4bb881b09aa2e8a21fcb3d19ea33cc011858d0bba218c562802b03fe21b442c8331144e252c4888923087e33d4679872f0046163401581ff10c62b1443688590662011438f8bb312362414396874b17b6087c05986f3047910fe26a860a885f00ac0ff81ef185a)) (q (ReplayFast.packedGroup 6 0xe409a8ac303f2033c350886b158a161c5b0886d0032136c4cb897710160d044ce837100c212ac2f684ed0a32014c21089a6812b1b3c4fd407580720004007895314c2282c362820d00661a1443582dd0b0e2d8416f82e90c4201d43de8a210fb6025203ac6210f8e1f0403a405395922e4c49a817108a500e656180e70072014a073c3b510da04d4007895314c216640738abf008a033c09f8abf008a25dc4ce834106e601842558180827f0d0c074c81b0c5d039e55f837306ea0184275851f02ed014e55f80c5018621ec00783bb0c462b0c29f813503f2033c4a98a610b3201141f586130ad202d44a883051036262c256834306ee0dcc1ba80610a3e146416d867b0be6121c499805f010e28fc4854039826a0004069800f12a629842cc8e3b15923b7c0738ac303222b240008abf026a2b0c067800f12a629842cc80c30776193c5ec804502e60bc427584fb11f201840a6861300722f6c1a38b5700a5039e670864f199e218c6f58d5b1a360ecc03b8c85158616fc698800907420e7c4768b9f0cba16f455f804f0bc239ec7658ac51c021dc44a4884d188e25ec44a8b2f179220141e98156819f0004069800f12a629842cc8863158a1dc471d8e011bd603a46ad81350242346c09f8c5b0216030403b8c851756093456185bf1a622afc1638e7b12363b2c0ad81950002003c4a980d314c2048456181351c7616640748863027e316c0ad8ac50ee238046f58d5b1a36042c0608077190a2eac12685bf1a622afc163886d001239ec48d843307aa2ba41e58ecb0c9e10a4667836f11da2e7c4a4884d188e25ec44a8b2f019e2b0c29f81ff02e6054c15782f109d209542ad825f0445033e670829702ae1dec067841d140e066455f8c7111e6317c1af837101cd06666258392819f000455f81351a36034c71d800f12a629842cc8deb1cf600240748d5b10c638045628771024234c456185bf18b6042c0608077190a2eac126836f11da2e7c4a48c47112a2cbc76582c7109a25ec14b81570ef6066462580cf18de0e4a0ccc86d03fe246c2198ae9053213ac03080e7138a0d4c6258392832b3b84625874d12661504485897b0c46064433188ed173e25246238895165e2f24728818682872b143b88e011bd6346c08580c100ee32145d5824d158616fc698836f11da2e7c4a48c47112a2cbc5e48abf058e21344bd829702ae249c3cc8efd0286200a0c8c2af0b9d061e62d8ac50ee238046f58abf19c2198c4768b9f1292311c72c8a39124e1e6477e8803128e102c23983791165060627581778a320b6c2a6415b958a1dc47008deb1ab6346c08580c100ee32145d5824d158616fc6988abf058e002473d8ecb15923b7c3278ccf06de23b45cf8949109a311c4bd8895165e2f244028157052e33840b982af0a8a312c067884882af2b143b88e011bd62b0c2df8b9f1292311c68d87b5059a1d345b3413f92a629840908ac310c62b14434886d01d22afc09a81ff07aa0f2c48d80bf056227c42ad84eb09fe07dc2e88061075a1e0c499813f12162b2431b8635084904fe56289510612206c57689d7096e31da090ca8110aa295a089ce510e9a30e2074c91b06b1039e2cc898d0d0a206c1a240d394c2254c0698abf001e254c530813515fa04f42cc83cf10c62b140ff808d0a4a0f244368bad042e014a069cac31502295c42a40c7957e0f3c09e8047037d02ee2b48ad91561024605d86ba80e71984037c01b003e19a2024c81b08620e32007c00f15861a4c2d18869167a1e0c45689b0801f03a40008135157e01cc42c807b0cda148c31c80bd03fe121c00a800f10da216455f813503fe148c03d866d0c72121c048838e801f003c55f808101ce2bfa007c06f079e0f2c574886d01220124291800f080204840fd82c10466034c2a2404995622d34309830f0ab613cc27d852f00920a9446b80f3095a128c59a8c21018e04fc0dc822b1556290c27c406f80de21b2074c8631589039e55f80c30a0a14bc11a861c80df04d455f807b0cda148c31c8487012207fc11d806f0082257c51388d710c203ca070c85d08e21f743f38efd0f9a1f4c19a409180022afc05a82e505de2b240da8712802b29c40988015095205f42b4807880f72afc36986bd14e101d617b86be80e703a442c8863158a04d42918abf158618e4336848710da01cc48d835880e708ec022406f95920fcc508823b061e010403a8a9c807b18840704001957e01bc0008ac301ce2b2420c803c80df2afc0ff800115860ebc0738ac900de1a6c05f82470ac62cf2037cac30fd624cc2ff838913360a4455e406183f20ddc1b881128027034c1144001957e157c000840f0822184c28084ed0026055c0bf4013974a0d3c09a81ff05361534040807b05660184115400181ce2b242af8001174a004c0ff855f03221ae2009c55f06a207fc14c803d030213040398a270771000600c80bf03fe27f401e80e71592157c048801300020a7c0c0815b02ee01bc4358310812302fc0ff855f13fa0242037c93314fa2f1c19480b5164a07742fd88e1061a0c2c4b8806f10362a3c0fe89a30b8d05de5648a7d178e1a5c4b48bb912e2289c2e3415b95922b1443283bc82af157c00c819113a5050e2058392826b00ac55f40e78722218c56240b7843a241430440a99266205c37d8a650bf60b3a053c86d061a) (ReplayFast.packedGroup 6 0x32145d5824d0242148c02181a711ad01665648abf158607e402c81fd0312016a081c91b06b1016e56181f9040200643a1805b0205080628882af018621d20fecac510c507ee0bf8a7082cf059c55f4181958601a4210416182c20574258403980722afa09fc181027e1f3a000c2150002089205dc045017506360c68abe83ef1b0c25c41f58fde09fa0f8c379157d02ce01580b283df2a642f84117822e2afa087c10f157d057e0ab86ae80df007403740a582be029208fc11f157d056e0ab815a83db0f7456541338266187a0f5c53f164d0776041800108bd076e0fc8001176907360158afe839700ac4dc41c988162afa0dfc02b0cd906e60158a8c836f00ac32f41b580562bf2074caad01d20d1a0d2c02b1a3610dc060419991f625240cbc027028505de42d824d027e23ec19a8b2f0ff605da0cacce1147a13220c3c85b027e1f9c0c0c177066900ae0158abe82fb00ac55f41778f56000425d417192ea2b2a0b3c001070d0516000814482b718b4565415795022b2a086c00102190536000851481130004044414380021eb209fc0010ea9049e00088248243000417140e7800221c2070c6c71595034e0008570819f0004324406d800201b205bc001110d02d65128aca815300042b5409780020e7203ac0010a1501865308aca80b3000427240538e522b2a01dc581159500d6000850e80671db4565403192a62b2a017c76b1595009e6238112802f10dc03b80c105ea346a007c153099a235c35580230c8500060008abf026a00cc09e8863158a07fc007895301a629840908ac313aa009c436802f159214fc1ee84cf145a287400b80b508120c244bc895908a6206c2438a6506ca183c5768a4b139e16e448f83bf016d005e00b800f004e2afc0198863158a19dc59e83190cfa0c3c309803b02fa00d4018403f926617ec335863d056a1512018c86913362cf45058a6112a602a4499825d04e232b200bc95314c20484019813d1586009c33b8b3d063200bc5648017041e2b62017c0010c9e009e436800112a600cc09e8abf004e218c530803f14ae2a04561802f0062254c019813d026a2afc01384cf10c600bc56280551036298401f8a5710b22a0456181f913aa0114369859d035e049c02984cb067e2a9448d83cb07aa0b5a029ca61007e2914564403194ba31543678b50805f298401f802f148a2b22017cac5004e015440d813514c2254c01f8a5715022b0c0fc8abf006604f426584b7012a00bc48d83cb05ad00be01f8ac5004e133400780551036133c530895314ae216455f8135006604f45408ac303f22754022802f134226bc4c984ad14ba06bc3698aa50b9a171a017c001007e2b1401384cd1cf600246708b2b18b6003c0698a6112a6295c42c813515022b0c0fc8ccf1c763b2c770805916de1b3c6ad8c4b0285009e5308953007e295c42c8abf026a00cc09e8a81158607e44ea8543008a21b44318ac5004e206c0178ac900a6034c3a68001157e218c562800f14c2254c01f8a5710b238041638e3b1ca2126c76587711bd6333c09a8a810066150c4368027103600bc564803118b6076c5d5824d11f61d1c4998ee1158616fc6988d1b123609741ac8e7b0c46356c6258b2f03222f240c34053868e121c030814b0ca213bc27684510102254456c8ba880632b1409e8ac303f22754571833f00de202c618854707b60f641ea84a503da2e22017ca61007e2912013ca61007e29144318ac510da003c5308953007e295c55f8135006604f45408ac303f227542a18ac9005e0a2c4c98075120a009c09a8001157e034c0078a6112a600fc52b8863158a00bc145899300ea39ec48d8ee115922164019813d15022b0c0fc89d50a8638ec76584ed00a6000c01884d5174500c65d98c4b157e011466780db0e5a2b1c3db8c5b0062050c0db8ce0804f08a41028c291746096c04b805315c61a6427d887b004e0d4446440978006135203acabf026a00cc09e8a81158607e44ea854301a6298448f89d7118a08a416c84ed062a000c029402f9592218c562886d01a629844a9803f14ae216455f8135006604f45408ac303f227542a18045095a29744ef89db035e01d448d891f13ae16343288487012e01140d7802f00620d9c49f890b0c46037a04bc6990e260c4c2dc81cb0fa101d65648abf026a00cc09e81f913aa2a940cb809302960ec42768450807f04d4019800f01a6090401f89170512183460a83c3039e1a1c26983c080b32b2429f8abf008a04d4019813d035e27541a18aa5169613b402c403f876a39ec0048001157e04d4019813d040201d456189d50b7e346c66783a1018201dc6988deb009e292402280d31c76003c76587710e9a24cc129868b0bc2293c6ad8b9f0cba218c2a08e0112f625246238895165e39444948e5906ae28e442e80e110a211cc3f387fd0f9a0b3419a87b50fa60f4c77e8ce1124e06dc01f8bd9038a071c76f886d0d3102562aa809680eb254c53081208073020406180da806700cc4a98a61024100ce01986cf007100ce01984ad157e003c4a98a610b32011401c8135158607e40678863158a21b4435886900321d2c1a1858706ee0dcc1ba806109b617b428f851905b617cc12a860102aa1b5426f8c8d02cd00ce01c800112a6025401c86cf001e01d4530800112a6262c40d80550d0a00cc55f8599008a)))) (q (q (ReplayFast.packedGroup 6 0x1b3c3658e3b0066012c4348782809738ec55f83cf008a06d409e81ff040602342928777116e28fc2f4803900c601b42b482d316d500f655f8e3b011a14940ff822b008a080c436804714fe00f45644047957e0f3c046804705a60bb4034861301c900f655f8203072e184c2f44033957e04ec0da40258e9a1502009c74d1ca239ec32e88fb165e2174093813f02261f9c6238bc912923b842458e00801f0eec2918abf07e621b442c804b017a00cc561800f095203241038078801f009442c813507762afc1f98523009602f40198ac3002a282c29f81ff10da0adc29a8e3b0452356c4318e011bd61dc4009823b008203540078c6f0079012e0ff855b0a7600d2019c033157e0eec02d80bd157e01140ff8abf10b221b41dd81350a4608ec02586a301ae03cc215822880970eec55f885910da08ec1e7891b017e2de402581ff026a01ec29183f301be023c4c1861710c621a4436878312ae2d4433080a7027209ac32d822d0a8606ea019cabf10b221b4009823b0089004e09a8523157e00940ff886d10b20adc114808f0a6a38ec03282051ab6218c7008deb10d20eec3b883f31236004c06b81e50f06260c63788e7063600f4266800d02aa00cc0598309009a185c28882e5064213c4165403d8e9a394409a8d1b18b6042c0608c4b00a2297c6428bab049a23ec55f804f108e126c73d819500f600f205ec0bd0a4606ac0e588570399016e15d855b0a760fba025c07b157e02fc431886910b221b41dd804106ee01bc2a381070096039411d893f1236242c3a480e30066023c30587830c6a18dc34a88e111ca159a01eca7f12923b840cb4033899a1a740aa40258c42006401e80cf10d221ac4318abf00b600cc01240cf96f221a44358863157e04d400c803d00b600cc5618ae710b221b41dd85230626198407984cf095a10ac64085fd07ee07fc1144025826a04e40128ac315ce148c0ff81cb045209e40478abb019e2b0a01ec85910da0eec55f810302ba0d644898919157e1b3c431886b10d20eec29183f300662b0c5738c250fc6051401e87bd03fe0afc30b854314ee2a2454586730d9a084c36e829314e22874181415d80822d6a019c135157e0014019415b820e046461240fd81fa279a0aac3d70edd016e436805b10b20ddc02081030475041605f810700820372072c08d079e0392035c087020a01aa0a3c91b0e5901ae0818ac6804f0bd4243802f010e0ddc1b880450206009c17a802f010e01140818059158e309456181f900ce138c0354027958e01640138c25158607e403384e100d5009e022802702060164612414596f220cc570400192920002092c7cb0e9904865618d310e6503e65618d310012313c2df87ae819b21a4066815a81b3189c312886903ed02a6206894b0151034e56483090895033e3f0841a815302a456440cd82ba057a05bc3cf008a0bcc0be85bb016e2f2c55685ed0346279a05bc4a5187d027e09b894b015a1a144e38146800f218c002c023016e21645628005034e320c01781351a36333c1d080c11d96011404f893f0e9a38ec70082c71ca2126c003837110da0e2c2df8103068612b458a8ee1019e338422e8a5f1ca204d468d8009019a0f4c3eb868a800b1b1404f893f000e2b141b8886910d621b40178005000e0762002cac90a7e0c1c50580cf01b20b9c0778b5f000a133c1b08c81063202ea002cac515920c1c1b880050046009457686990fa216e40aa87e501a6280a06cc859020625da067cac515920c1c1b88023004a2db42668153081a2bb434c871703a2093c33540cd90b237ac5d5824d11f61d1c0c38bc91cf62cba04fc02f013e14fc5648ac510b2001c1b8886d008a252c1e381030685027e0038ac510b20dc44368023004a04840038ac510b20dc4436809f165603345648713024a12b4362894b16a1027e2678ac506e221b4002836b15de16e406780d901f22b141b8886d15de001c1b580cf099e00bc434886b000a07e404f85b90d8a03fc3f28b9909ce25c40aa81ef0d6104861b683e3019a2b24389894b078d03663f28b991266034e3048970819f16e442c8371005e015407784cf0d9e01143f281030e320d0c0aa8b6f169210341aa40c78f5e00246274007805e21641c189e113da2b141b8886d000e2b1442c837110da031c067886d158a0dc449f890b100d033e1b680cd0e26127a003cbfb093e201c0d3804507961c4c485881b019a24fc39a84bf08fe120426284851592076c25a8a83070a001c5d0868505c229ac4df84dc818f2b1425f8ac9031627a40028249178d02de56283cf10da21641798044812f15a45ed830e806707e429180d3019e1aac019409183f21eca019c4fd062500be40a802f00662cf202dcac510c5016647e80d880870f3c0468045040604dc1798090804f218c3b88059158618ec700812100b6333c17a8abf10f23b2c68d83a1018201dc69885bf10621c8c64284430b5a009c76f894b03f221643108933008638ec04b80c71455009e56182f50e46346c1d080c100ee32142f3874d1ca207e473d85bf1a6202dc71d849b12f6009c56181530a7e2afc0a280ad1629009e62d8859184e0dbc6f5824d11da23ec5cf8b2f1292009c093405b8c76016a090cac305e1016e0ec805880872afc1638deb0e9a016472882f5158607e473d87710e460bc4081886d002e) (q (ReplayFast.packedGroup 6 0x6406e4001826a2b0c2df8d1b19c20ecc03b8d310dde23b43458abf1c020b1c6f5801d003e23fc1bb800b1592003c7658ee11cf61dc42b7893f0066282c5bf8365061a39441398c4b06ae28f40638000806738046f58ac30b7e346c67083b300ee34c437788ed0d162eac55f82c700163b8473d8771199e00cc14b824d018e01944a48c47112a044c0a1404d8016188455f8ac3000a026c2438ac9000e218c7008859058e007c47f804d005e003c76584cd1dc21dc409a85bf03f234c468d8359020624cc625801710da1b941b2806b061a316c139805106ae23b434580970b9623643008742813700bc56181f904b6002c56482af0e75025e73d8e510e9a126c613897b02ed024600e801f11fe28f41e98c5b0352151a03ccabf0082007c4ab80a91266242c59e891b06320d1c1d380af05fa0bfc1cd406b823e03d43a24007800a2afc003831280cb1d342a0404b821e037a021c1210431006e1138b1b045d00160028858800310e400040059ca227dc3a680230042006c55f8deb02fa01140818d1b010e010c62d810b018239ec431802f0c422b147008c4b01b601643b882c700a21edc6128a5f190a2b0c0908c27009600144a481330a4a3b2c320897b1c7623ec6238b2f0226049c28d8142809707e4076404380d62afa01ec74d11e9009e32e8540802b394409240139292311c164810c801704d4657804b0f92004c5618abf10b2002c35e801480172afc0098ac300961f2429186390086009c5138859002a0ee44b181f901da121c2df8ce118b6198c20b8d311a3623b4345800b088637ac2f087711cf6003c76f874d189607c451e87af0b7a00f455f84071c02218a01ec7a300ca356c5df844f10c637ac1668507112a050c21a803c80cb2afc3108103000a21b43924005957e218c002404b8f9232bc01980131a62010c5e38c5b004e33840ec8ccf052e346c625879d1d96198c20b800b158616fc476868b0886031c20f8caf144e012c3658c9b0ee239446f585bd024a39ec4bd874d0bce1f240bc88fb165e049c0898c47102625245df8e01029e356a025c02719c2004c0218c5b0cc6105c0058ac30b7e34c468d88ed0d16110c0ec8ccf052e031c20f8869195e1d3472885e71d961f244cd81d31cf637ac3b885bd024a25ec019817911f62cbc0938113188e25247008862808704d43a68e5100ca218c7008ac5004e33843e480131a622b0c55f8d1b0b7e0ecc1188e7b08ba21640ec804b11da0b1c667886d1d961a2c3b883d317561f2c07c804280cb01943678a27193637aa032c02b00261f240d28077004e33840058d5b190a110c43185ad1cf6346c7008ac51ca21d3422e8121087204cc42c804b1bd63b2c4368043929225ec0214027804e0eea025c7c900262b0c55f864f10b20052013c7c9004e004c5618abf144e252c327885910d606442e8862310da012c256821f10d21c5c63d870b01a1012e0b98abf012a011456182af03f2303464b81c50382071c499890b12360d0c3a5853d04e9009e3e4801315862afc4a587850d6e21b4256802715860bd40fc8abf0a4603cc31c80ed11ae121c02081030685009e056813d013e2afc02284ad02060d0c243806b004d001600280908027004c41e40478d9e1f843904013808e07640b98abf008a07fc0098a2710d621a459e8c7b031e12b45038a0103660e140ef81c30a120614545869b144e1fac0d683c507fe24cc2d58bc70bfe021446d809b0d69011e0098869031e012a021c5e71d961d347288e7b00561dc455f864111f62cbc09380e702263b7c6238e3b036a0e5c02140138bfa05940b18863157e004c36787630c4a033c1fb8045028e1e0a009c69b151604d455f81ff00f23b2c68d81d9199e0e840608a271cf600242f385fd0e9a0c644318e01158a356c06a88590d362a2c09a8abf03fe01e423d894b0bfa0c644318ac5008a004c292808d036a0b541e78203027a15a417980470d0a02f405f82a90b11004e0ec8abf008a218c56287711c020b1c6f58d5b0d362a2c09a80791d96346c66783a1018239ec00485e70bfa1d340b2831902c638ec06480651c76076455f813510c62b143b88e01058e37ac6ad869b151601e47658d1b199e0e840608e7b0012179c2fe874d017e17442e08ce11a5e0f4c1cf88ed0d6618c42d08439129205e43ca897b0025019662d87eb0c3624cc0b6878306de185413285931236312c52f85b90e1a2abc0d88c8500ca338421c894902f221ec1e98c470f2a22544bd8b2f024e10d41668bbf0506313c63789f706a634bc08c831f07d6025a06aca7f193612b40228deb058e15fc3b88569019e174467083d3073e394435987d70c6216845d5813312f6004c71d804705a9033e5628319144e326c55f81d914fe12b42bf8569008a11ec4a585fd02ca058c34d80bd0fd6012c30d89330f0616540b9865307fa1e34266859312361a643a5808700b103264318ac50ee22afc70082c71bd6356c34d8a8b026a01e47658d1b03b2333c1d080c1001211ec2f385fd0e9a3b7c13480bd017e17442e08ce11a5e0f4c1cf88ed0d6618c42d083ed129205e4623814c817b05940b1861b12661e0c2c989191226165a03cc00f04d225f403d8a7e80d30b9c1894065864e0e8a025c1ad144e1a6c3f5872114fe281c4838bc703062a2c2ff83150b52026c3644033807a) (ReplayFast.packedGroup 6 0x321400e85550ab61c5c38a800112662afc0058ac902e606444578ac30bfe18fc01c8ef50d1a11ac4da8a9b16ea224c0c64047832a2524623873d0226050a00fc01f012e010e77a8ef7136a2a6c0c68295022a045a01ccac9001e3b2c73d802512f63b840c38bc9007a2cba00ace3b001a218c01a8859157e002c56481c91896316c00081a5077638041638771001e3b2c7708d5b026a346c01c8ac903921dc40078ecb1dc200046ad8abf026a346c0c88d2f012e0054642403988ba297c6428096806b38041dd800b15922afc31180bf018a0a1c14780c310da006c01c8c7118de27dc08c804302ea00d43c385b90c2a2b0a021c1351a36316c08580c110b22afc1dd82c700162b24770845d0ee2003c76580011ab604d468d8a5f190a025a01cc01b10b22afc00080bf026a346c62d810b0182312c1dd8e01058e1dc40058ac9001e3b2c7708d5b00a2297c6428096806b133437486988037188c55f8001017e24cc48589131232312c0058ac918b6380442c83bb0ee2356c6f581351a361df437381c900e2014400d847b008604d455f8e01058e00046ad8d1b021603040288a5f190a00740128ee11cf61cf40898142803705ac41d81d4801b38ec0068623157e0004499890b123607fc0058ac9018a030c43d80750776216404a804500662b0c04483eb0c2615a40578347068226741b981a105b60aaa006cabf008a00040ff851108ba38ec0058ee115922164431800d10b2218c56287711c0221ac434886d189637ac55f804f0002356c09a8d1b03fe0694288845d14be32142f08299053a38ec35e8a0b00162b240078ecb1dc21d3473d89f1114a0acc62d8933006a246c1e583d5003e1e0c2be861b12ae004c63d898f145a006a01ac0010a7e07fc14e82b3114a2b1414c8039006a102456c403583fe01d401a851f13ce0d0c0d0403380022afc04a81ff00162b2406280c310f601d41dd80bf0c46113430a85b9006605cc21e8175099a0a9c15c8c8f13ce1a72019cabf000202fc23d86231266242c48c85ff0b2620ec42c83bb089a380416386150b7204d404a8d1b18b6042c0608c4b00162b2406280c310f61dc40078ecb03fe00247708d5b0e9a37ac73d8ce108ba297c642801303ea06544768c6f13ee047469780cb023604643ba83eb0ca2210a00dc93312160ad422e80011ab604d468d8121032a08e40cf8c7118de196432b801b0c5619545a9808f0e4e135a006c00f1d9639ec6f58abf009e00046ad81351a36069452f8c850bc22b14700801d004a25ec3b88d2f00662524623873d165e2f240068113124d00ce09a8d1b11da2b1462581ff0a22338414e80091ab607d45cf8095140a040402d80ff02b203c42b787490ad100b648d8917069100766f58262803334bc47683e4802b042c0608a5f046209f4028400d90be04a409f4007958617fc56489610fca2b0c2c1816115cd001624b80f280031884017800d00162b2409a8d1b19c20ecc00087e1002a001c4318ac50ee2380455f885910d221ac6f582c715ce07fc00c800508ba297c08189330bfe007455f8044803b0e6406e8b3d163e0c6c28486950b7204f41d280bb005a003c00e80211906150c29f8ac30b520c7c26a874d1ca23b2c09a8e7b157e0b541178e3b011e126c4bd80330fd6289c21d84470d3605bc0eb85b680673b840c38bc9165e23ec1268bab190a356c0528267024500b6184840912b1001655f8001003221b40058ac9002a218c002802d127e007c01981050cc100ce56284870c2a16e41b48699060e056c0c6402d958a121c2b780730b721852006c86d005e001c0058ac9001a21ec0ff862100021f8400a8863158a04d455f85ff12661b7c016831f029200cc0058ac9005e04b43ea4033861e0c24069869d12b211a4303809300fe14ec4e5851f01f900b64318ac50c42001400a800b00021f842ff86df157e040c56486990082056c019400d90c62b140068abe803f246c485401590da000400f87e110c62b1436784cf10d221ac00c800b1592132c55f8045005e04d400a8007000a036c2f480df12360f2c1ea802d10d621a4002862501b2323463d85090d2a12b409e8981130a082c023402d8d2207fc0168509027a2b3c117851901561dd2016c1ef121624fc01686db0e3a16e42b78487035604dc00d402d899e015419d83370ade16e4016871d0b1a06bc0d9813700d22b6200fc863158a13340058ac8802b2afc00a891b011e133c000801f009a099c000404d967a14244c0898513ad005655f808f099e218c5628001000a011400a885910d221ac573801f095a282c1a18487026e06bc0f380470d2a21fa00fc869000221ac5738c7b02c621fa00ac863158a13340058ac8800f2afc0228103007100060008863158900060178135158616fc68d8d31106207e40028abf0ee20134670800b10c60ecc5648ee100ee003c765800119061174476868b088616b43108007012e096c16a8e3a800321b41bb8abf008200bc026800b1592003c09a8d1b19c20ecc03b88631c023b8473d8771158616fc0fc8d310002255c4aa8a991ca21d3422e893310b2242c4768c4b1bd60b1c03c891b0d1614941a18bab1c76024400a824d018e0662000c01f003a002c5648863157e000462d810700de03dc081818c80030014017804d0d9e218c42c800102062afc01680410067))) (q (q (ReplayFast.packedGroup 6 0x253c72c844100b22784008819313220c3c2028beb004d004e55f803106e60dc41ba8377005607cc0df88d7090e149c298852b0026011c16d85430cf62b22010c01b00da2164436803700ce00640188abf158a0c640398007159207ac02181e112ee206c058898b027a06e40108041068624cc03a4021957e00c4564831903e6067401087d101d605442dc830f0c2600a401f4021806207cc0ce85ed062600c455f893310360c640f98021029619ec12882b5013a23ac0518079060212b40228aad05f901e601a803103e600ac02189930516262c0f081cf059e04f418a8af502d1019e0188ac51592019c1838b4f01de25da033cac5063201cc0338abf0089019e1a38343103612b4033893300ea0062003c007157d01d60188abf000612b440d802b03e6010c4c9828b131607840e7813d059e0c540b4808d04520eaa033c031157e00ac0f985ed007201d403383130a4e09bc0dc40758062150c56481f3063e052c52982550892094415a830d0c0224cc46c88c880e72afc0188ac903e600ac0df8a110476223c020845b11ae180c29381ea80632b0c018405583f62afa011c02300a9000624e8601000202d2038c001013101be00084f4805f0004017406d80020332035c00103d901a6000817080cb0004097401180020042031c00102ad0186000808280bb0004095405b80020a8202cc00110950156000873080a70004070404f80020e02026c00106fd012e0008810808f000459b404380021e0201dc0010fd900e600087b8806f00043e4403580020182019c001102900c6000883c804f00040294023800200ea00fc0010659006e000803080330004598401380021e42003c4ad008a0d0a000c007126600644858919157e07fc000855f003610341fc840f0822100c2448613169a2b241fa83b710d622c4009801f03e61fca00fcbc7144e21a43c783d1010a13544f0823f164a0c4200dc001000e006400f80010abe076c55f83831266006448581ff093e05fc1dd83250db2201c461801a803f2b0c4748ac5003e000442c8019000e2b0c4748ac5064a24cc2ff85930fd6099455f855f121607fc09a8523092e0d34079857b0b5209dc18f868f11ce00b447e8789010e017413080b8803f007c5458ac90721007e003893300322b0c2ff859308f61fac132890b1232244c2bd85a904ee131c34783f1115622a43c48a0104da262200dc37305b50066000862103fe157c31187f480272b0c3d382910025001e55f80010d52001a00ace3b0cba00f2007ce511121001e55f800107ce001c4318ac4800f001c007401395922b0c4518b0315162b9c442882f0f6217dc440400780022c24003400f87220002006cac51c020072000c8591bd604d468d8abf0002002c027874d1ab62b24770800f1d96003466783a10182005462d836f14be32142f0801f1c76004c00c801b002a24cc00986231216246c00f8e3b10b237ac55f804f0002356c09a8d1b001a333c1d080c118b60dbc52f8c850bc2312c022809500162b240078ecb03fe0024770874d0042008c4fb8087062e016456386b30b26018c32e85ff0a321ed40c088130d1a053200dc0151266004c311890b1226246400f8e3b0efa1b9c1ab807102f6006a00cc0190242113401a8032803339ec013897b0cba061c5e4803d165d004e00f8e3b10b237ac55f804f0002356c09a8d1b001a333c1d080c1002a316c1b78a5f190a1784625809500162b240078ecb1dc21d3473d8013199e0dbc6ad81351a3606c40c88018802700e401b855b063a021c57081110776012c3b8801310c6380201bc039006e38044314037803e38ec42c8deb157e013c0008d5b026a346c0068ccf0742030400a8c5b06de297c64285e1012a002c564800f1d963b843a68e7b0ab60eec3b880131dea3bdc346804306ae11ac54d846f16ea239408a803703c900e600f8e3b10b237ac0008d5b026a346c0068ccf0742030400a8c5b06de297c642865d157e013c2f08c4b00162b2400781ff1dc21d3473d851119c239440b3401f8016000403685e8802b2afc05f85e9077638ec00a8abf017e02540058ac90ee2016c00f8ef51dee1a340218c8308d62dd40f48546803f00046ad800d157e174422e8009026a346c6678ce107a61acc42c8deb0742030452f8c85009e107c0058ac9001e3b2c770874d1cf6004c7008862802b2afc05f8b78801b0004005800d00da17a2006c00103fe2afc71d800d0776218c01a8015003e00e40c281bd0a8e2de4641403988ba216455f80010776218c70082c71c76356c09a8d1b034a297c642801d004a007c77a8ef71536274400a877100163b846f58e7b007a050c0898c47129204841f48b9f11da34bc62a819f033606e42a38c82803f005400081ff1c76003443180350aca21640058ee11592003c765800107761dc47008abf058e06946ad81351a36117452f8c85012d00560008e3b001a218c01a81a510b22afc1dd8e01058e1dc42aa855b00162b240078ecb1dc2356c09a8d1b18b624cc625801500a2297c642801f10b22afc00083bb10c638041638e3b1ab604d468d81a518b6312c00a805114be321400e80250ee2002c7708deb1cf6011c006886b0c3619940058ac9001e282c35e8b3d0cee1a144fd8859157e00041dd88631c020b1c71d8d5b026a346c01a81a518b6312c00a805114be) (ReplayFast.packedGroup 5 0x2001c0630045000601b8abf00620004765886b001e007c59e8869009e2b147008859058e3944436802f03e6356c5648ee1000a0f3c48d8e7b1c761d340258039003209042a18433000e2e541088ae3170206942438003126601dc0538c85003a01744a389f30412135a003c031157e3b2c73d8ac51c020b1c72883cf1c761d3424d897b07960f54017802b1a36356c62d893304ba312c3118017190a007401e8b2f000e044c4a781210cc60144146805b18bd001e0188ecb179207cc038892701f6013415282b30af900160188abf1dc22b240008ecb10d6003c59e8869009e2b147008859058e37ac3b88e5110da00bc0158d1b03e6356c002837706e600e42a1819d18b6042c0608077190a2eac092874d0096006400382af054a0acc33180b7024238ec00a894f0e8e3964220800b13c2050444f400b83ba39ec089400780622afc1b8837703e619ec2f9848700be021c56340058002003c59e886b10b221b4003804b0032091440d897680032afc018886b001e007c59e8869009e2164562886d005607cc00980111c7600140108031157e21b44358859001e21a40278b3d002238ec0028ee115922b1470082c71ca21d3424d802f003e004c0158d1b1ab62e5405381a500ee321400e803d004e00c455f8ac515da0c1c15881f300ae24cc0a9800100a60d9c12c825f0082078c1ed800a804f39ec22e8b2f02421fdc01381dc8043316c4998021157e00c47008ac5005e356c0158d1b0216030403b8c85003a00f41638e510e9a126c48d825d1cf6188c59787f70052044c4a781210cc60abc0b98544805300c455f8ee103e600ac0308497003200a4389402180e6008404080f308b6104c20a8228805310b40244027929e044a010cabf006200ac0f9823b00e60104084400b96ea08ea002c031005607cc032803b0a4e090c3558ac500162afc0188933005e06fc0f9800500aa00b4189890b0006188c07d8069051a0ad45f34011957e2b1417c400f8c36058c434800f12361e0a007c035157e00c40f98ac500420ddc0158371154600c455f801b158a2164017806d10da07cc010837706e217b400980390a8601bc564819d0bf624cc1b983750632009c0438029157e00c45628e01058e39443b88deb1ab600ac68d886d03e6150c0378ac9033a316c08580c100ee32145d581251d960ad4157863d11d6198c2dc8121129219040078747002214b40d182da8053127402f8ac6804f00c4499806f1592150c1bb83710bda0dcc0f98487063e19ec0a5888d056a0acc12885b9013a02841f088c911b20f7c1b1401180622afc5c181b9027a1d340378ee115923b2c7288ac51c76)) (q (ReplayFast.packedGroup 3 0x2dbc09884230166004c3894005800e218c42c886910d6001471d8001005e000c0058e7b157e2b1470082c71ab600ac68d84cd19c20ecc03b8c85001a00947658009099e01ac66783a1073e04844a7873d0e8e2cbc0898070801700dc56440078002218c56284bf006e2b22002c005157e00c4015808d000221b40f9886310d221645628bd5157e00c41e7802b011a07cc00d8019000e2afc018803300360f3c01581f307560bac4058b51048601140db82f3011604f45728782800f01f41148667027a03a4022400580622afc017802b03e616ec000886d0902218c42c848508ea2b1414f84c504960a9422a400190c6) (ReplayFast.packedGroup 0 0x2800710b2218c562886910d600044368abf00f6133c001801b00d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400082008a40800000080009000000000000000044020001820200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400082008a40800000080009000000000000000044020001820200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400082008a40800000080009000000000000000044020001820200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 59, 60, 77, 86, 90, 156, 159, 175, 203, 210, 213, 215, 219, 229, 235, 250] 0x400082008a40800000080009000000000000000044020001820200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j0.mp hpred)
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 101 ≠ false
    have hv : Q7.OrbitH7.ext p d 101 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j3.mp hpred)
