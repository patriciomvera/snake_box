import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1de2bc5382f)) (.fork (leaf 0x1a214427811) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3b472865)) (.fork (leaf 0xf21d432835) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1a632c61883)) (.fork (leaf 0xd619c32863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x4f01e)) (.fork (leaf 0x1422644b889) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xf21642b855) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f63dc798e3)) (.fork (leaf 0x19623c45883) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d21a433829) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd216424809) (leaf 0xbe16c2784b)) (.fork (leaf 0x1822844f821) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e62d459893)) (.fork (leaf 0x1aa1642a845) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x104a07) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17a2744681d) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc21742d81d) (leaf 0x128820))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16625449883) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1f63ac5d8ab)) (leaf 0x1762bc568ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 87 [83, 119, 23] (by decide))⟩,⟨(up h 40 [39, 8, 104] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e22c4578a9)) (.fork (leaf 0xe615c29843) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1d236464889)) (.fork (leaf 0xea19431825) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x18620c21803)) (.fork (leaf 0x17627c4d88b) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f22e45b839)) (.fork (leaf 0x109159) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15e27c4888f) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1be35c63857)) (.fork (leaf 0xfa1b435865) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x2023f44087d)) (.fork (leaf 0x16a2b4548a5) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ea2e45a835)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1da394668ad)) (.fork (leaf 0x12622c41803) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e635c698c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x105e04406))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1622bc1882f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xc217c2d81f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023f4768bd)) (.fork (leaf 0x1aa2744c895) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1e61ec39863) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xb1d5c2b6)) (leaf 0x1622b45282d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(bitC h 43 0 4 (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 0 4 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xb615429843) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f23a4728a9)) (.fork (leaf 0xf21dc2b837) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ca354648c5)) (.fork (leaf 0xd619c31823) (leaf 0x12d82a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x610a212422843084)) (.fork (leaf 0x1b22e44c889) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xf21642b819) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e638c69873)) (.fork (leaf 0x19a2b44688b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1be3646b857)) (.fork (leaf 0x1d61b43582b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1b235c2c857)) (.fork (leaf 0x14e29451883) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3642e85b0b416628849032)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1da3ac728cd)) (.fork (leaf 0x2022043f879) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e234466851)) (.fork (leaf 0xde1a433847) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x15a29416825)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ba1742d81d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021c437851) (leaf 0x1378be))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1b235c6a8d3)) (leaf 0x1d62bc558a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1622b448831)) (.fork (leaf 0xaa14c22815) (leaf 0xc658523e))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1d638c658ab)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba3346584d)) (.fork (leaf 0xea1a432845) (leaf 0x12f82e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xda1341680d)) (.fork (leaf 0x17a2844e88d) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1762cc5583b)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14224446889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b235c6a899)) (.fork (leaf 0xda1942682d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1be35c4f897)) (leaf 0x1722a453889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x16e2cc53837)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023c4768b1)) (.fork (leaf 0x19224444809) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ba3646a895)) (.fork (leaf 0xd219c32849) (leaf 0x10960b414))) (.fork (.fork (leaf 0xa212423809) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1822844f89d) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xbe15c2781f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023c470881)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1d6394718a3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb5d64234)) (leaf 0x17e2c4578ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 42 [41, 34, 10] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0xb615c2a853) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1ea39452865)) (.fork (leaf 0x1ea1d432855) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ca334628c3)) (.fork (leaf 0xe61ac32863) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x6a054)) (.fork (leaf 0x1722644a889) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xc21642b819) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f63cc718b3)) (.fork (leaf 0x15a2444688b) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d21a432829) (leaf 0x10d613266))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xbe16c2b853)) (.fork (leaf 0x1c22844e891) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1aa1d42e855) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1a233464851)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1422741081d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xfa1742d84d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1a625c49883) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1b23544c859)) (.fork (leaf 0x10a16f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1f63cc5d8b3)) (leaf 0x1d62b4558a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e22c457891)) (.fork (leaf 0x1a61cc2d853) (leaf 0xc4581300))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1021e43a859) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1a2334658c5)) (.fork (leaf 0xea1b434865) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x19222424809)) (.fork (leaf 0x13a26c4681d) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x17a2ec5583b)) (.fork (leaf 0xf61742d84b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x12223c46889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee35c4b857)) (.fork (leaf 0xe21b43282d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1da3345688d)) (leaf 0x16e2bc548a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1ae1dc2b853) (leaf 0x123896))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1de3ac5786f)) (.fork (leaf 0x18624c41803) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1b235469895)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10760740c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xfe17c2d857) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023fc70881)) (.fork (leaf 0x1aa2d44a815) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x2023846e8d9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11a804)) (leaf 0x17a2b44682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 41 [45, 57, 105] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1622bc56891)) (.fork (leaf 0xb615c29843) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1181e9)) (.fork (leaf 0xfe1dc33837) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1a232462889)) (.fork (leaf 0x1ca1a432863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x10613f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17627c4e89b) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1822e45b839)) (.fork (leaf 0xf21642a849) (leaf 0x12689c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x19a2b44e88d) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ee3646b857)) (.fork (leaf 0x1d61bc3582b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xde1ac33863)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x122814))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1da3ac668ad)) (.fork (leaf 0x2022043c871) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ae35469893)) (.fork (leaf 0xde19c31827) (leaf 0x131832))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x620bc1682b)) (.fork (leaf 0x13e26c4b81f) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1aa2744a893) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1ea3cc728e3)) (leaf 0x1d62bc5582b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(bitC h 51 1 5 (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 90 [92, 94, 122] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1aa15429815) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1f61ec3985b) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ca1a432845) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x7a0d40e815)) (.fork (leaf 0x13a2544681d) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1a228448889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1f23646b899)) (.fork (leaf 0xde1ac3384f) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x17e2dc578a7)) (leaf 0x1722c454889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x16e29c4b837)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x124898))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f63d4798e3)) (.fork (leaf 0x11e23445883) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ea3746a855)) (.fork (leaf 0x1d21c434867) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb212422809) (leaf 0xde19c27847)) (.fork (leaf 0x1c22844f899) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x2023045c8b1)) (.fork (leaf 0x1021842e821) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x85)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e63ac718a3)) (.fork (leaf 0xea1cc32855) (leaf 0x13a844))) (.fork (.fork (leaf 0xc214427811) (leaf 0xb7d68236)) (leaf 0x1de2fc588af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1de2fc5782f)) (.fork (leaf 0x2a0340380600a213024010) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1da39452865)) (.fork (leaf 0xfa1d432835) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xce19431843) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x6604c)) (.fork (leaf 0x1b22644b889) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b21642b855) (leaf 0x12581a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21a432849) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xb215c2a853)) (.fork (leaf 0x1822844e899) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1762dc59893)) (.fork (leaf 0x1aa1642a815) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c2344668c9)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1308b0))) (.fork (.fork (leaf 0xca13422843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x17a2ec5689d)) (.fork (leaf 0xfa1742d855) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x13625c49883) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1f23646a899)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3cc5a8b3)) (leaf 0x1d62bc568ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 87 [95, 119, 23] (by decide))⟩,⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822c457891)) (.fork (leaf 0xe616c29843) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1021e43b839) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1d63346588b)) (.fork (leaf 0xca18c22825) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1322240c809)) (.fork (leaf 0x13a26c4a81d) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1722d44c839)) (.fork (leaf 0xba16c2984b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f23d4798d5)) (.fork (leaf 0x13e23c4580f) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ee35c63857)) (.fork (leaf 0xda1ac3282d) (leaf 0x11161b434))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x17a2b44e88d)) (leaf 0x15e2a4538a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ea2f45a835)) (.fork (leaf 0x1ae15c29847) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1e23bc758af)) (.fork (leaf 0x18622c41803) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e635c69853)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x106e06262))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x17e2ec5789f)) (.fork (leaf 0xc217c2781f) (leaf 0x12a824))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2023fc778df)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x2023846f8d1)) (.fork (leaf 0x1e61cc31833) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xb2d5e2ba)) (leaf 0x1622b44682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 0 6 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1622bc568a9)) (.fork (leaf 0xb615429813) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239454869)) (.fork (leaf 0xee1cc33837) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1aa33462845)) (.fork (leaf 0xe619c31823) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x640a813024043084)) (.fork (leaf 0x13e2744d893) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1b21642b819) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19a2744888d) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b235c63857)) (.fork (leaf 0x1d61ec3786b) (leaf 0x134838))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xd219c32863)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x17a2d459835)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xced96242))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x2022043e879) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ae354698c3)) (.fork (leaf 0xee1bc33863) (leaf 0x103e00260))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xde19c17827)) (.fork (leaf 0x14227c4d88f) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ba1742a84d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1aa2644a893) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021c436851) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1ee3cc6b8d3)) (leaf 0x1d62ec578ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 90 [89, 94, 26] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x16e2d4598a3)) (.fork (leaf 0xea15429815) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1d638c5586b)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da3746688d)) (.fork (leaf 0x1ca1d434865) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa611421803) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1f62ec5983b)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x10a139) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1a224446889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1da1b42682d) (leaf 0x114621440))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x14227c4e89b)) (leaf 0x1622a452889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x19226444809) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b235462895)) (.fork (leaf 0x1d21a433865) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd212423809) (leaf 0xda19426845)) (.fork (leaf 0x14227c4e821) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x2023045e8b9)) (.fork (leaf 0x10aa13) (leaf 0x12b826))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x20238460881)) (.fork (leaf 0x16e27c4b893) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21d439835) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe214427849) (leaf 0xb6d66234)) (leaf 0x1622bc5388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 42 [41, 58, 10] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 4 (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xe615c2a853) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e23a4728a9)) (.fork (leaf 0xf21dc33857) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ca354628c3)) (.fork (leaf 0xd619431823) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x79072)) (.fork (leaf 0x1722844c889) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xf21642b849) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1f63cc69873)) (.fork (leaf 0x15a2744688b) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b235c69897)) (.fork (leaf 0x1d61b435863) (leaf 0x10de14266))) (.fork (.fork (leaf 0xb613425843) (leaf 0xf61cc2d853)) (.fork (leaf 0x1822844e821) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1aa15422815) (leaf 0x121892))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1021fc2f83f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1c234466851)) (.fork (leaf 0xde1a433863) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xca15424845) (leaf 0x7a0d416825)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1822f45a89d)) (.fork (leaf 0x1ba1742d84d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1a626c49883) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1c23746a89d)) (.fork (leaf 0x1021c43786d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ea3946a8c5)) (leaf 0x1d62b45588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1e22c457831)) (.fork (leaf 0x1aa1642a853) (leaf 0x11f80e))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1021e434859) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x19a32c6288d)) (.fork (leaf 0xda1a432825) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x10210418821) (leaf 0xba1340e80d)) (.fork (leaf 0x1ba2744d81d) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x17e2ec5983b)) (.fork (leaf 0xf616c2984b) (leaf 0x12781e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16224447889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1b43284d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x17a2d44e895)) (leaf 0x16e2bc53827))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x1ae1dc2b817) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x2023c4778d1)) (.fork (leaf 0x13224444809) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1aa34c62855)) (.fork (leaf 0xe21a433865) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1722d41c835)) (.fork (leaf 0x14227c4e899) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xfe17c2d84f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023f460881)) (.fork (leaf 0x16e2644b893) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xb4d62234)) (leaf 0x3b05e0b015a2a85208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 42 [41, 44, 106] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 1 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1622bc56831)) (.fork (leaf 0xb615c29813) (leaf 0x11e80c))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1ee1dc33857) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b234464889)) (.fork (leaf 0xda19431845) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x12620c09803)) (.fork (leaf 0x1762744d88b) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1722dc54839)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13e2444788b) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be35c69897)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x110619430))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023c440871)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xb215c29817) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x20220438841) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e635469893)) (.fork (leaf 0xde19c23827) (leaf 0x105603262))) (.fork (.fork (leaf 0xce12423843) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1822fc5b89f)) (.fork (leaf 0xc217c2d857) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1aa25449815) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1e61ec3b873) (leaf 0x138840))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb0d5a2b2)) (leaf 0x1d62ec5588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xba1642a815) (leaf 0x120810))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ca1d436865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x13a2540e815)) (.fork (leaf 0x1ba2744a81d) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1822f45d8b5)) (.fork (leaf 0xc21742d855) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x340580a012223846010) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1bc3384f) (leaf 0x115623444))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1da3ac568ab)) (leaf 0x3a05c0b015229852028))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xc21642b855) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f63d4798b3)) (.fork (leaf 0x13623c45883) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ea35462855)) (.fork (leaf 0x1d21e434867) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb214424809) (leaf 0xa213c2684b)) (.fork (leaf 0x1822844f891) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1021842c821) (leaf 0xf15db256))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x87)) (.fork (leaf 0x16e27c4b817) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da39471865)) (.fork (leaf 0x1ea1d439865) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe214427811) (leaf 0xb8d6a236)) (leaf 0x1de2bc5388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 2 4 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17e2bc4782f)) (.fork (leaf 0xc214426849) (leaf 0xba56d236))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1da39462865)) (.fork (leaf 0xfa1d432855) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1c632c61883)) (.fork (leaf 0xe619c32863) (leaf 0x12c828))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x5b036)) (.fork (leaf 0x1722644b889) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xb215c2a819) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f63dc798d3)) (.fork (leaf 0x19626c45883) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21a432829) (leaf 0x10c611266))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1c22844f821) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1762dc598a3)) (.fork (leaf 0x1aa1d42c855) (leaf 0xca58d240))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1021f43685d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x130830))) (.fork (.fork (leaf 0xca12422843) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ba2744681d) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xba16c2a84d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1a625449883) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1b235464859)) (.fork (leaf 0x1de1bc3382f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1722dc5a8b3)) (leaf 0x15e2b45588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 87 [95, 71, 23] (by decide))⟩,⟨(up h 40 [38, 36, 48] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1622bc54831)) (.fork (leaf 0xe615c29813) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1f63b4758ab)) (.fork (leaf 0x106a0b) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1d6334658c3)) (.fork (leaf 0x1ca1d432863) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x12222408809)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1722d454839)) (.fork (leaf 0xf617c2e85b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15e27c4788b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ee37c6b857)) (.fork (leaf 0xda1ac3284d) (leaf 0x11161b268))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17a2d452895)) (.fork (leaf 0x1ae17c2b853) (leaf 0xd259d338))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14622c41803) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e635c69893)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x106605262))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x720dc1a833)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xc217c2b84f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x2023846f8d9)) (.fork (leaf 0x1e61cc31853) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb255d2b8)) (leaf 0x17a2c45682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 0 5 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xe616c2a853) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d239464869)) (.fork (leaf 0xee1cc33857) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ca354668c5)) (.fork (leaf 0xe619c31843) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2402803004003004)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1722dc5a839)) (.fork (leaf 0x1b21e42c857) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e634c59873)) (.fork (leaf 0x15a2744888d) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1d61bc35863) (leaf 0x10e615428))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x20238440861)) (.fork (leaf 0x16629451883) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1171b3)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xce595242))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1da3ac728ad)) (.fork (leaf 0x2022043f841) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1a233448851)) (.fork (leaf 0xde1a433827) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xea1941a825)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xba1542681d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x16a2644a893) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021c437831) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1ea3cc6a8d3)) (leaf 0x1762bc5588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(bitC h 24 1 5 (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x1aa15429845) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1d638c6586b)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da3346288d)) (.fork (leaf 0xea1a432825) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17a2844e81d) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1762cc4d83b)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x105139) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16224446889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b235c6a859)) (.fork (leaf 0x1da1b43284d) (leaf 0x11462126a))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1ee35c5b897)) (leaf 0x1d22a453889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15226444809) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xd219c32829) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb212423809) (leaf 0x20230440841)) (.fork (leaf 0x1c22844f89d) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x118a2f)) (.fork (leaf 0x1be17c2b84f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x2023c460881)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12263d272))) (.fork (.fork (leaf 0xc214427849) (leaf 0xb6565234)) (leaf 0x1622bc5588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 2 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0xae15429843) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ea1d432835) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x19a31461845)) (.fork (leaf 0xd619431843) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x6d05a)) (.fork (leaf 0x1b22644a889) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1b21842c857) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f63cc698b3)) (.fork (leaf 0x19a2444688b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d61bc3686b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xee1cc2b853)) (.fork (leaf 0x14227448821) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e62dc59893)) (.fork (leaf 0x1aa1742a815) (leaf 0x121812))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1021fc3783f) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1c234466891)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xca13424845) (leaf 0x14227c1081f)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1822f45a8ad)) (.fork (leaf 0xba16c2681d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16626c49883) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1c23746a8cd)) (.fork (leaf 0x10c16f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1ba354668c5)) (leaf 0x1d62ec568ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1622bc48831)) (.fork (leaf 0xb215429815) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1021e43a839) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba344668cb)) (.fork (leaf 0xda1a432845) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17a2744d81d) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1f62f45d83b)) (.fork (leaf 0xf617c2d84b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x14224447889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c23646b8d5)) (.fork (leaf 0xe21b42682d) (leaf 0x1358ba))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x17e2bc4f88f)) (leaf 0x16e2bc538a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1722dc53897)) (.fork (leaf 0x1ae15c29817) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x2023c4778e9)) (.fork (leaf 0x18628c41803) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ba35469855)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1328b4))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xf61cc1d833)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x17e2dc5783f)) (.fork (leaf 0xbe16c2b81f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2023fc60881)) (.fork (leaf 0x13e2644b893) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x139842))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb4561234)) (leaf 0x1da2f45682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 42 [41, 44, 10] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 1 2 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e22c4578ad)) (.fork (leaf 0xe616c2b853) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x104131) (leaf 0x1de3b4758e3)) (.fork (leaf 0xee19c2b837) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b232462889)) (.fork (leaf 0xea1b432863) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x10b13f) (leaf 0x11620c05803)) (.fork (leaf 0x1762744d893) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1b21642a849) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19a2744680d) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b235c4b857)) (.fork (leaf 0x1d61ac3182b) (leaf 0x110619268))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xee1cc33863)) (.fork (leaf 0x16a2b4528a3) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x17a2e45a835)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x122894))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1da3ac6686d)) (.fork (leaf 0x2022043c861) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e6354698c3)) (.fork (leaf 0xee1bc33827) (leaf 0x1318b2))) (.fork (.fork (leaf 0xae12423843) (leaf 0x7a0ec1682b)) (.fork (leaf 0x13e26c4781f) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1822fc5b8af)) (.fork (leaf 0x10815d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fa3746689d)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f63cc758e3)) (leaf 0x1d62ec558a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 90 [92, 94, 26] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1762d459893)) (.fork (leaf 0xea1742c855) (leaf 0xc8589310))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1f63ac5586b)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xea1b432845) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xba1540e815)) (.fork (leaf 0x17a2744a81d) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1a22c448889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1c23646a8c9)) (.fork (leaf 0xde1ac3382f) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1622bc568ab)) (leaf 0x1d22e454889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ee2dc53837)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f63d4798d3)) (.fork (leaf 0x19623445883) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1ea35462895)) (.fork (leaf 0xf21a433849) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd212422809) (leaf 0xee19c2b847)) (.fork (leaf 0x14227c4c821) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x202304588a1)) (.fork (leaf 0x1021842c851) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1e63ac71863)) (.fork (leaf 0xea1cc32835) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xb8569236)) (leaf 0x1de2c45788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1de2bc4782f)) (.fork (leaf 0x107151) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ea39462865)) (.fork (leaf 0xea1942a835) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1aa334628c3)) (.fork (leaf 0xce19431823) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x6704e)) (.fork (leaf 0x1422644a889) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xc21642b849) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x13a2444688b) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1d21a432849) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xba16c2a853)) (.fork (leaf 0x1422744c821) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1aa1742a845) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1021fc3d86f) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e2344668c9)) (.fork (leaf 0x390360680ca18822024) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xca15422843) (leaf 0xee15c1b817)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xba16c2a81d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16625c49883) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f23646a859)) (.fork (leaf 0x108a0f) (leaf 0x11762744c))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1ee3cc5b8b3)) (leaf 0x1762b4558a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 87 [71, 119, 23] (by decide))⟩,⟨(bitC h 39 0 3 (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1822c457831)) (.fork (leaf 0xe616c29813) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1021e43a869) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1d63346584b)) (.fork (leaf 0x1ca19431825) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x15222414809)) (.fork (leaf 0x1ba2744d88d) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17a2ec5983b)) (.fork (leaf 0xf61742d853) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15e27c4780f) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ae31c4b857)) (.fork (leaf 0xda1ac2682d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1ba3344e88d)) (leaf 0x16e2a4538a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xee15c29817) (leaf 0x123816))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1fe3bc758af)) (.fork (leaf 0x14624c41803) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1b2354698c5)) (.fork (leaf 0x398370680ce18823026) (leaf 0x107607262))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xea1cc1a833)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x17e2dc5789f)) (.fork (leaf 0xbe16c2b84f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1aa2744a815) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023846f8a1)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb355f2bc)) (leaf 0x17a2b45282d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 0 7 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1822c4578ad)) (.fork (leaf 0x1a616c2a853) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3d03c0748e61c832054068)) (.fork (leaf 0xfe1dc33857) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ae324638c3)) (.fork (leaf 0x1c61cc33863) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x13e2744d88b) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1822e45b899)) (.fork (leaf 0xc21642a849) (leaf 0x12681c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19a2b44888d) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee3646b897)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xea1cc32863)) (.fork (leaf 0x16a2a4528a3) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x2022043e841) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xde19c31847) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x103145) (leaf 0xee19c1b827)) (.fork (leaf 0x14227c4b81f) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ba1742a81d) (leaf 0x129822))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x16a2744a893) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021c436831) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1da3ac728e3)) (leaf 0x1d62bc5588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 41 [42, 45, 105] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 116 [115, 114, 120, 100, 84, 52] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 90 [92, 94, 82] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x16e2d459893)) (.fork (leaf 0x1aa1d42a853) (leaf 0xc758730c))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f63ac658ab)) (.fork (leaf 0xf61cc2d83b) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xd219422825) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xc611421803) (leaf 0xde13c1780f)) (.fork (leaf 0x17a2744a88d) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1762ac4d83b)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x16228448889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1f23646b8c9)) (.fork (leaf 0xe21bc3384f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x17e2ec4f89b)) (leaf 0x1722a452889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ee2dc53897)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x124818))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1922a444809) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3746a895)) (.fork (leaf 0xe21a433849) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa212422809) (leaf 0xea1942a845)) (.fork (leaf 0x1822844f899) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x2023045e8b1)) (.fork (leaf 0x1021842e859) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfa1d439835) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11b806)) (leaf 0x1de2c4578a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0xae15429813) (leaf 0x11d80a))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23a4728c9)) (.fork (leaf 0xf21dc33837) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1aa334648c5)) (.fork (leaf 0xd619c31843) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2102202402803004)) (.fork (leaf 0x1b22844c889) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1722dc5a899)) (.fork (leaf 0x1b21642b849) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e638c698b3)) (.fork (leaf 0x19a2744688b) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1d61b43584b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1b23542c855)) (.fork (leaf 0x1c22844e821) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e62ec59893)) (.fork (leaf 0x1aa1d42a815) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e234466891)) (.fork (leaf 0xee1bc34867) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xca15426845) (leaf 0xda19416825)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1822f45689d)) (.fork (leaf 0xfa1742d81d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1a62cc49883) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1c23746689d)) (.fork (leaf 0x1021c437869) (leaf 0x13783e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1da3ac668cb)) (leaf 0x1762bc558a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1622b454831)) (.fork (leaf 0xea1742a853) (leaf 0x11f88e))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1021e42c839) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x19a32c6284d)) (.fork (leaf 0x1ca1b434865) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x13a2340e80d)) (.fork (leaf 0x1422744a88d) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x12789e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1a224447889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1b43282d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1ba3544e895)) (leaf 0x1622a453889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17e2dc59837)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2023c4768d1)) (.fork (leaf 0x15224444809) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xf21a433865) (leaf 0x10960b264))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1722dc1c837)) (.fork (leaf 0x14227c4e891) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xbe16c2781f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x2023e470881)) (.fork (leaf 0x16e27c4c897) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1d6394718c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12163b272))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb5563234)) (leaf 0x1622bc558a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1822c4578a9)) (.fork (leaf 0x1a616c2b853) (leaf 0x11e88c))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d234464889)) (.fork (leaf 0x1ca1b432863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x14620c11803)) (.fork (leaf 0x17627c4d893) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1722dc4c839)) (.fork (leaf 0x102159) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15e2444788b) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ae34c4b857)) (.fork (leaf 0xe21b435865) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023e440879)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ea2e45a895)) (.fork (leaf 0xee1642b817) (leaf 0xd159b244))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x20220430841) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e635469853)) (.fork (leaf 0xee19c23827) (leaf 0x105e04262))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1622b41882d)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1822fc5789f)) (.fork (leaf 0xc217c2d84f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x2023f47a8bd)) (.fork (leaf 0x16a2744c895) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1e61dc39863) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xb155b2b4)) (leaf 0x17a2b45582d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(bitC h 43 0 0 (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 0 3 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1aa1742c855) (leaf 0x120890))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x102a03) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xda19422825) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xea1541a815)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1822f45d89d)) (.fork (leaf 0xc21742d84d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x13625449883) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1c23646a859)) (.fork (leaf 0xde19c2782f) (leaf 0x13683c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1de3ac578ab)) (leaf 0x15e2b4558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xb215c2a849) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x15623c45883) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d21a433849) (leaf 0x133836))) (.fork (.fork (leaf 0xd214424809) (leaf 0xba16c2684b)) (.fork (leaf 0x14227c48821) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x18e31461883)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x4e01c)) (.fork (leaf 0x13225c4a889) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d239462865)) (.fork (leaf 0xf21d432855) (leaf 0x125643274))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xb956b236)) (leaf 0x15e29c4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 2 5 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x46208ac1151601090e5608242852f1e743ca4283928a0a0a14acf4d02523d3a149cb6905a90a4675884851d650a0e3b989ea82232c045a0811085032c2c2598b87095d02be05786fd160109fe7418e9884fb3bbc0938ef084ef3db413b427b9616106c257427992ca08d2098c1311eed09de0988f7484df17c45b385e684d709ac3b2426d85ae2d94169426b97561d9a076c0df01d9098e3e58adb148903b6076811884bf1c54368425d89622c2a076cb0501da03bc49b40ed81be03b212dca4317b6290212ccf210aea3c8a098cf7102623dca124c24916010946427884d021908ee4b1823a84931d7c5da8760848f2c0447287190ebd090e5628b18847b212c424810c846708cc57f40d781ae043211dc961021908e64438bc710fd08de11482d4846b12bc58542338e922ed43a3422d89662c2a076c0ed0231088e583822116f20f7a110c3e3160d086e18582da8433241c49c41fb8a86152c0358571022d07d6563887c83db047c41f879b0f29079e10e82da83cb0b6c5b582d683c3120c23f811683bf140c2f941dd8e9a2bfa0e7c9ad039d07560e58985039f26c408c41cd8ea22bfa0e5c98101da26120e4c3e907de045a0e2cf931f4505660ac8df6837f05646fa41bb82b237ca0dbc1591be106d60ac8dee826b04d468741b3826a34320d8c1351a1506be09a8d08835304d4683413f827e34020d3c13f19fd068609f8cfc833b04fc67d419b827e33e20a1c14319c5065e0a18ce08327050c66f4191828633720c7c14319b505360a68c80831b053463f418b829a31f20c4c14d18f502ee05d8c60828f051c6284187828e313a0a4c149188504f60a48c40827330cc09c813d1849061609c8c2083071334585418195661b94433417f960202b4087417d92be2c2c257417b883a042a0bccb070b7205de1b583da82d7044458041599bd600046f6415196022c1c02483e300760442014cb01021e00a4089414f93ee27e4086414b960a0eec01c83c2828b316462d86e68287335c08f8cd8827f33d467b87ac827733945a88ce6826f34440d38d12826b340c0918d04801732140058141029a32f409a8c71190232440058cbf194a325a09accaf195a319c5a28c688017053c0a8814d1906050463a814b18ca051c62b8145026e04ec09f8143026a002c7d08f9f17cd002e0058bf4826b04d460141438286303209fc13f183504ee09d8c2a826f04dc61d4145828a31220a8cc851929053e6548c96827304e4607811b182104e609c8c12829b31dc0908c78828302ec0a58c62817705340a78141027a04e461a8c37185e308c6128c1f182602ec608414f829231120a6c14718a5052e0a58149028a311a0a5c14718a9052661e8003187d051e625811d1899051609b8141187104de09d8137185104ee09f813b183104fe0a1813f1815050e0a181451f3e3e745f2414580162fca0a1c1351801050609b813d184d04de09d8137182d04ee09f813b181104fe09f81411f3a3e6c5f1414180162fc209fc13517fd04f609b8139182904de09d8137180d04ee09d813d1f363e645f0413d80162fba09dc13517f904e609b8c05027204ec7cb8f9517b904ee0058bea827304d45fc4137826e04e47cc8f9717bd04e60058bec826f2fec09acafb17ed002e57b8be8801300245d1800a826700245d0800a826300245cf800a825300245ce800a824f00245c9800a800f00245b9800a800b00145948006824700145938006824300145928006800700145918006800300045908002823f000458f8002823b000458e80028237000458d800282332bf457c8b14822f2bec57b8b12821b2be457e8b1082172bdc57d8b0e8213002c57a8008820f002c579800881ff002c578800881fb002c577800881f7002c575800881f3002c574800881e72b3c00540f193ce002a077c91d000d03b648d800681d7246400340e99202000a073c7b9000d03963d8800681c71e4400140e18e22001a06fc70b000d0376384800681b71c0400340d98d9e000a06bc6cd00050356360800281a71ae400340cf8d6e001a066c6b5000d032e358800681931abc00340c78d5a001a062c6a9000d030e341800281831a0400140bf8cfe000a05ec67b000502ee33c80028173001c33b8004816f001c33a8004816b001c33980048167001c33880048163001c3378004814f001c33680048143000c3358000813b000c33480008133000c3338000812f000c3328000812b000c33180008127000c3308000811f191c004408d8c860022044c5d50011021e2e98008810b1734004408189f6002203ec4f7001101ee1c0800480f30dfc002407786fa001203ac37b000901ce1bc800480e30dcc002406f86e20012036c18f000901ae0c6800480d3062c0024067819e0012032c0cd0009018e065800480c30324002405f818e001202ec0c50009016e061800480b303040024057817e0012026c0bd0009011e03c8000808301d4000403f80e2001201dc06f000900e60358004806b01a4002403380ce0012016c065000900ae031800480530184002402780be0012012c0270001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x37fc0ce4337836a0dfc19d8dfd066e383219dc33b1c350dfe7128e2882b337340ac41919b9606420c4cdc903110cf66e28186836b116c0da833d1b860dfc6e9433d867a378222dcdad08b3366422bcd8308ab35b4229cd5d08a3351c0d4cd33033704dc690418f998e051209bc339026e06a40cd8ce9198a063a09bc1371a290ce665881c5990e326a09ecc1f0279063660e813c829b07140a6818d1f1105360a68f90838b071419c818d1f0d0ce60a68f8e852b0a547a583391e810a5614a8f54867f0cfc7a483391e7d0cfe14a8f52866b0cd47a383391e790cd614a8f50837f06fc7718eec837f09f477c41bb83763b8c77541bb84fa3bda0dbc1b71dc63b9a0dbc27d1de506c60d881b7066e38520dbc33b1c4506c67128e30835f06bc0d883371c2506c619d8e20835f389471741a1834206bc19b8e10835f0cec70f41a19c4a38b20cec19d03420cdc70741a1867638720cece251c5505660ac819d06fe376a0cec33d1bd106460df819106fe37620c8c33d1bcd06260dd818906fe375a0c4c33d1bc9061e0db818706fe37520c3c33d1bc506160c281b1029233b40d04185826e34620a2c145035e06740c88cea828b04dc68b413d83120cd40a28187027a061419f444f9db2060c76b43638bf6182c1b1444985ca059c12a437b9d623acc18f837a88872c2c20f84ae86eb2c2c2618374864f29142e08b0682a7047c283815d02a50bde08e8715064d0bce144816105ee0bca194c11b06510b3653482cd0ad50a5e08f82968883047c0d5817302a50afe57f871b057d097e08e825e881f330c660877515fd0cc623a8b7b08ed065608e80a9081e089c198416385aa2d7416c4115824615cc0b781ff02c60652088c1110229034609080d0887b17bc586443b8bce2c3221ac5f1161910ce00388fc88630004482413382661912217c4b9161510b625b8b0a885712d458544298e922bfa213c74715fd10963a58afe868300041a0442380061af2210c12713d5105e4a08b04882724fc582440d823e054a03fc11d00fd102e08d802e870700141c1440382460652094c1290bb1100608f879487bb0f7458343c387862c121dec3bd16090f9649b8b0487c724e458243e182662b8a1efc93d16090f6e1f28b0687b30f6c58343d795322c321eaca9d161900260048ae687a72a5458643cf953e2c321e6ca9b16190f2e54b8b0c821f043c58043c98bd22c321e3c76516010f1608e86d087831da458043bf8ec22c020c9c7631601062e14482a9110d05260c98aff0316332c64b8cc1198633343ba8caf1966327464281488317062c64b8c9d190a05221ddc30505b90ee66a1881d1a89044e0898b00874329145e78a3c867f0cfc61842b5856a3d9a1cfc2b51ec9062e0c58cb8828b051462e4335866a31aa1cec91313aa26021cdc93b16090e665258a4f04850e5e7a185c11e890e561298b5304ad0e4e2de85b7162d0e464898988871f397c1f88e60871b36544498d9687173ac44d98eb28713365444c8d96870f00a408b43859056085408c8381800a045a1bfcdd10622373a1becda31b2a365c5b7437b937e2c621bcc4af16150dde1df8b0486eb102425a4373869e181c2a14371935e26ac58c436f869615c42a343639536255a1aec6fb03e90d6e492869112710d5e3e487cd02190c4618888ef160109be1378b0c86ab069416a4353960a032c0698936862b0f8458341438fb61f7408641418b7e0c5209fc11b0d0904ee3eb87d1021904d6240847d162d02ee72f84011cc1002e09d8353026a04fc0a38cf30286002c64280bb191a325c650400b992e05046528cbb001633521a9c1371a3904ee6978d2d06a604ec68f4353828e33bc0d381b3032f04dc68d4147832e0d4c0c58cbb028e0504653435399a2062c65b8cad195e333c6618b4b1981062e0a38ca3190a052609c8c88828f04e405d8c8e8273062c1a98355028e052419f813886ab051462f4353866a31b219fc33f160230bc3538c2c867f30b402a8c2e867b37740038dde8677385c0028e1886733ce41738f3a856b0ad47b185fd1ec10ad615a8b0c831b3e0c0998f84829b3e2c0048f8c828302ec649814d066a050463840bb831a0ce40a280ba86730cd46374145828a2bfa19bce0b06da3822157cd95055e365a19acc67015e31a2199ccc119861e2c3c381188663022c03f432f961a2ac441c8a9c865b00041a283408657294c52143298e2e1a34342432792ba1b6436843258e2a1c5c086432394a2290a190c97f17a6261a052c0a5022d0c7e7588eb3138d03564ae80d514fe260218ecb0d152a2f4c54e417b883205ea18dca3f177e291a18cc5ed16190c5e58381c9022e0124111407188de01c423a431586d61582189c9ef13e20432184cb07009e0f6a180c42916150bae580876305d6052e3b7811880f32c2c259406b960a0f0c0a5854b0a8601e4035811685ff1d3c57f42f7967e0952179c28902c2095a178c5710ae6045a177cb0707c90bb64a4895302310bae580876301b61d7a145c28b022d0ba64e189c902310b9e2d98a5b16090b8e2b981630a8d0b7e2b981630a910b361b58b06858f15ac5aa856480ab015458342c38f1a1e3c58c42bf8db21d2215acf611ec62ad2159c89b112a2c62158c92313ee28fa14fc92312710a761ef8b06853735246af428f9b2a0a3c6cb4299921e)) (q (ReplayFast.packedGroup 6 0x1c740a7462182ea10322c8c59105ce096a30fc8c30c1d18660e8803503ad06ae0d581ad0215185e0868603120e260230ac7170fae13ba175cb0101661a8417546119602044c0b580a9009e042a307c8e50faa22ea304c98317962612301c95b12ba0432248cd95055a365a244c48909222c5a0b1c63d15b6058a2ffcb0d108e2b1c1e944f789ee211a257c4af161517f66618775198117e61f583ed162d17de0e4836107b517d634e8689027d17c67258b071cda39bc2f7c38f1ca617b67198e3c8bd739a4735838f1c6611722f4c13108d609dc1cd45e794b2149a2f2c63d0c6e0c720f2c26d03ca18f418e453d93a62bfa23fc40908dd06165288a468017063423f800b040e34c2005c18500150e5e77d84e91df90636672816919cd04f61cb8b068087010c09e8aff0d360632021cb05031a010c09e444f889e14f458245e393b22bfa1cdcf81029903ae582869106b603ac1cd45e1834a16762dc859c8bbf0bb411145dd8772347a2edc7a9104620422ecc9c912fd011602280310815175e50a8a13023117561b58478877f254c11140cf818e033c1df45d3961a2b1c29b45d1958e187423c45cf95fe1dbc34a850b175a10922e6c7710ee62c62285c50b15fd172e1a886e5130117265d789888a2f2c1420984170d360b9c0e8408d8a8a150c046851684bf1bd412f45c7861609b20e6caff0ee223340e64347868e16ea2e2c39b01d60f8a2e1c69b0346102a298c10d02761e9429845bb86ce0d022dac0370815092658086fb049116ce40a87a91025149673f8e971d52149229ac535082d16b61fb81168b57205408c45a784b23c9a099c6050265168644b88828b3f365444e8d968273325c09c459b9cd2165e71e8e528b1f350c4178d448b1b23440c045899e42285479142079a86081c6a245879d62125475945858236042a298c14f0a6115a62b28b790ad115f66a1882b1a8915ee30e86130a6d15e66b58d7281cf1ea440880e7110d15de3d4888501ce20422bac167049d159e4fb856685d3365444f8d9681c33ac41748eb281bb038406e898481cb220c072887c8adb296451f40df9312037c4c04567920e10c2118c2fd061e145a117c22f0462042a2afc225044e042a2accd431046351229fcf1504b2132c78c8f270a3914f676b89d51db114ee6fc83511bf5145e2b785168a732b1c37d835d01ca220a29bc3cd17b60f5a292c4bb09ae130476784c50376149229acba9082514ce200810c8a6304343cb84008a5f3aa475e452b819603141df452786ae28fa292c4cb1e061474290cf0d1e323c9a28ec469067e04c4235819704ee06ca28bc56d162d145606480d3077d0c361868b168a271efc3e1810c8a2335cc6c4450f94b20e6a1efc39b17960f7a16cc6d707890b4e1698b5b05b11436345813e83270f045d88192819b0f8c06684168a171a543b782fe8a13073c08c890f130d0f1e580876d0de20f1a27fc913157a260227ecaff13a61a6427dcaff0dca234421444f1918a13c227ccb01060a043a27bc6130c3a0f4a27ac56108de1eb4057823889e70db44d2846e89e31f0445d41d383a62d3c0ec44ef8d1e04fa276c7d30f9e0432275c5070a0a042a274c9fb0a2e2c320eecaff0dc21db40ee44e78f9622ea272cab10795138e3738afe89c3059c2d8834f06e62e542a0420386d20d020ffc1ff0406045a26fcb0d155e27b41e544dd93e627d4086435186a2245458244d79d7a3afc1488ea509ab3a1c74844d392920fc458241b79dfe3b6c0db44679d6a3b22231ce8d1d4d11867468ea088bf399473d4187830e393a22ece391c9d0cf671c8e5486770cf419d445b9b3636ba22ccd9b1b69115e1418d8488ab35bc6c244539ade362a0d4c1a91abd04de09b8d3a88a3348c69d4407826e34d21bfcd231a690cde19b84671d6d0cde0da84631d4506d60da84611d1d06d60ce845f1cf906760ce845d1ccd06760c3837f1ca1061e19b8187033a06d47004337866e38ea0c3c385030e116c6e34385867211646d84339856a115c6ce42b5850611546c342838506114c6b84283835211446b041a9833606a46a5419b826e066c69b4137831e04dc692402f8236013c0174127939e049c14141c5904608341c241458b8e101a09cc1391966051419c8cc8831f04e40c781c519690a5614a82b488db0a54236446988d211b2268cf1f1e59133e78e8f2c899b3c7c79544cb9e3a3caa263cf051e2513167828f1089833b4c0df44bb9d5e3b0a25ccead1d8512de7578ec0896b3ab476044b39d063a6a258ce851d3112b672d8e708957397473844a99cba39ca253c1b11c8905666dd8158894b36f40ac44a39b26369a250cd911b4d127e6c98da8893b359c6bd449b9ad235f2005c00b1aad11fe0058d54827311fc09c8c8a88ff321c64f414d9ef605320d9cf790299069e7bd8f7e832f3de47bf4147828e34fa0c2c1471a79002e0a3800b1a8105260c28d26828f11fc0cb81b3034e05240a38cf088ff06146954473830a34a20a6cf7d029904c67b78130856b3d7c15a446d9eba0ad21cfcf5b073d11ae7ac839e852b3cdc14a44699e6a0a5219fcf33067d0cd67988334837f3b840df41bb9dbe06ea13ecedd04fa3b8c774427d84fa3bd2233ce9f08c73a2c230ce7908bf398c22ece4d06ff0cdc71b41b19c0e06c20d7ce05035d068670181a08677) (q (ReplayFast.packedGroup 6 0x2acc4c04707978a0f3a382caa30b9917262e481168e072c04329c0ad0ca50e6e3148d79002e36340ac85790735016e23c805b08dd12c6309861d07a90a2e71e8e590e0212a474084b11d2a12d475484c11d7a132c33a828b0a391c0672c85f08dff059c172855f0116093a37ec719118622ea330c9f10cc115e66d1837d071a15e237ac58701c2000c17846f3961a211c56c8ac5079917ce2fd8613083608a42f946f18c0e093a376c60b1562093a375c57f0b02045a374c2e713fa13a42a1457781ce2ecc2bb46e79a8620c46a246e3851e367a2d6ce5f1cc202ec2d64417800a04620eac41703a91b7604a80990f7e1e743d582048db70a341438b168daf1f6417282d48dab29345328a488da720fc420810c8da3397c1768e608d9f2c1c2df805307b11b363d584008d2f17042c58a4483bb2bfc34b8ba503b918a66e082f51b7d051e31481470d9634e20a3c1471aa11b2e6a18d4516c234c2364ce770d5a39d2363c71d09dd081626e853284032c1c1af847900ee0882015cb630499009e015802703b10346188826d11c501861028201162d017636c83c4809b045c144809100ba018402680d08d8b291c5de8a3c8d8705042df836b0d832e542b146bf9d2a3c9c7548f190d7b3af433a8428885f2c2c204842e8d77347c2288d4d1a9e081c698837e85270a4c16b46b9930a18240c1c183160910be585842e8d6f0b942af82d48d6b04ec40444e795b6238c38c84e68d671c6445d46b19d723aec1c58e9d08c11a9e1d383e680ab1a9c02a8b008d5f2c0446e877107811ab620f8b0a8d4b1a941ec46ab89922c5a217c4c3085d1aa634d83e28d3b05942a0469795fe1b843b682fe8d270954348cb3f04ad1a2e30586888a4f36541548d9689472abc34443c9961a17ec1e4449f94a6149a00bc4a3093e36546cb8d8d16de35fa008c011002e05ec1b2846e8d132c341e58bc7079d1a1e0af8440898f2c2c20c8234898b397c730838f12a22c121c3c17b00e20e1a01ac54703ae074401a82f0837f06fc26341a1837e13120c4c189034118a60a38d52898f18a426341b18c523c3a0d7c1af0a7606c47234671835e390a326c1af1c8106ee76881ba8c3f0384414882506f517062e08b068a5b0c4c3384431813a10c2294c5290a5a1932208c7190c3d0d1e20883468cf3274c33c45cb8c7a172a175c0b105d51856583836b0b8215822b3c9230acd13ce30e84f286b70d6c58243df924a1852109c6a304250da61ef8b04865b141420c83690659114623984508d0b10242ea468394b21712340c91314a20f8a33fcab3079919f656383cc8cf720f41e546798dca244c55e898a8cef238442384f08ceb3b3c0dd41ad835a19ce028840a8ce3043409d87ab106a1982336c66d161919be4f68aaf079d19b64ab8ab31072174a335c4eb068e042a330c79f0801185635186148c5717e41e145378a6e2c321f0cabb07c104fe343813e89831304262427d8cbe198458b4059833606a414d82071a610136026805904a5019e75c80638c563b2c13e406180c2019c129405d80ba018c12945ab903216aa334c8e31175199e4228843021919966618cc1024a2bfc2fe8b008cc72ae41f046619cbe119c730443186262434218465f9cc2397c1fd8b0687ff0fec1ff8b1688cf0ffc583443d88ce06da1e4cb0d07922e2c21e46398c722c2a32ec1d91662075a32dc78715fd1966379889f0caf220c5dc88808cab15cc0b885688ca72c0418281128ca3067c0d1810a8c9f01dc08b464d85e2017e127805f04a914866bf838d1b12367a1cdc4a71b6e12b40c8827f035e12d472084c11cae131473684cb1d0211a474a81311d520e6c75e82771d9e11ac0dd833f051718a4290428985120a2a325c8150f5220421b8ca6514ce0dc21c4cd951b2e0e244508b1886fb36941be8d7f1b1109ae1358b008653167c174811884271f0c194420f841e084c58b4649815201fa214c6291e19105e3708118842b230c372842882d7000c247811680d72c141a7806a81df0ff458b4089804e05aa040c08101122c5a074c16b00ae043a06bc0c301d2035a066c417019a03bc08c420d9a8635141068215022d191e056846e82971db40a54349960a0d241e146458f5a15920abc15702da103203dc07b022d190e78a84cb08d204c429f8f191e4e0cfc235827715ba0e6a320c34b0a8118fe031805d049918c60b3862f806e068c0e845cb8c6e137a2e4c123023114964e789db1631113e55985ca872f17244c1413d827a113c1cb8e6f1d0239a4292453f827a14fa28ec13d0a39130622784c0836f0e5c22781b6866b04f419a427d889e09f2239c18d08e50cee29d833a834314ec0d04339831a010c19c8db4835f14ec0d744a78a76129a0a4c18d029104de021818d026d051e0c68146836b010c29d818d036a3a820c3c043031a14ec0c34457831a010c22b42b5831a010c15a419d8086063429d819d1cf5101e021818d080d0e160c68043070918b6021818d067236ba0d4c18d008606a20cdc18d0086066a0c7c18d0086063a09cc18d008604e2141c18d00860a0c6c5449d8016127224dc00b093511a609e8468852b04f414a446d827a11b219fc13d067d131e1cb84c6898b0e5c26241bb889e06ea0dfc44f1daa06fa315c3971e0118a61cb8f028c4f1c6c38e810c8c4b276c1f046238e36) (ReplayFast.packedGroup 6 0x59c3f7870b161a1fc419b877f0d121fac0a786d91309125624a85c8900f2c2c31b827a900b16c458248039a9a1662400ca4117ae28f23ffc57d06510c4e189813b14891fee2d881670a8e154c2a882e30f5e1fbc17286190fea01ea3fccc9715fe347c14d80590ab20cca3fbc19f03211cc60bd873086930fa41a447f5865a05ec3f9c55f08191fc6274854d0d12182c2a047ef8aaa153c3a244a3961a27b425147eb81461254238415b82b618822ddc36b02f616ec39841c5838a35123f4ce690eb51f9e5868ab310820f2a3f2c13915fe097c65741599aea05623f1ce911d49083e7588eb30ec6124c245820e8fbf05ac0c647db87d20e0a3e9c0a908dd1f3e422825e8f930a6c6ba46e987421ba45204185830a291c17385428f8f107432847c3843a11223e0c29b08a9029620481e101491ef672f8e61098a253458c47bb8eaa367c14d849104190e7e7588eb30b0e172213bc39f04ed1ee658583b70b6218bc0bd842c8b9327242e440878a461122042c085010e075a1dbc5b1076e07421fbce5f07ee39823dbc5eb0eb51d76557875c83cb0b6c11581e48f6b0b940cc865c8077088401d84708f670bac3d8c00506511a866a18d45041a048435047559aea1d523d7c2e50c611e9600283328eab35fc2908d890ea91e7674e8e970f1d1e5e7528066814b11e423a835f01491e566d981888107007c0118527041a367c14d8d751b1101fe041807e80f711e402d807a8f270104127403d960a00f41f783768f23325c57f8b01195a17f422b478f9d5212ec26b84c10cea132c2148f191e4e11b619f846c825f04bc58b428d843a1804146844882672c142f486ab02650d961b283408bd32c142f4478d80b607222cdc59b0eb51e0e1738a468f03347c75c86b10b0e1d8422f820d08ba0e161c2833a8eff059c01a477d92262abc06f45d79e42175c791453b9d263a94358853b1d71061e0c3819d08be1dee1c78e328ef3117422f467b961a2acc33d46b9845a0a0435c4777829e0c723bacaa50a6d139e42384e68ee32124200c7ab080101ae261806a8ed721143b5475f9a621d7a3b6c22b108e0b9416a459b9c962c1c5828e35071e166a330c7d10f5619823b5c6f900b91d7e203875e8ed3276411644ff8dca13fa3b3c5b508162c1434d876593a6244c1f147638b0e045c3b0ceb1091e3aca3afc29b0bba01622f5ce4b160e38fc72985ea80132784004416b9d623acc2c3816b01c1097e36c825e8ebb244c4c045d98dc2176209fc69f027d1a86411882b02310bae6ca82a91b2d052e0a582eb0d422ec41e0413f828604fc086440d82b61032137c41b04dd176e2ed864b03ad1d260908118880705c4201433782ce0cda3a3c17b04691cf635682348d93274c30b4629907e210430b443d9d62122c7594037960a00dc20583d106ed010e21e80430a770a44743446b88d609da1cdc2e105b50cde3058aaf0a850a2e3a3873c836f1b243a4828a831b1b243a4839a80b31d1c642805880871b2464287470c5206dc29d8043031a0cdc76441598d921d240ac46438e92190a09ec6c90e9204f229fc7490a7d117e364845e867332143a3833889671b24259427f8d9209fa09bcc85026d06d63648c850e8e18a40da4187990a1d1c0c34457990a1d1c22b42b5990a1d1c15a4407990a101a1c2cc850e8e0e12316cc850e8e18b20d4cc850e8e06a209ccc8502710a6e3a3829a85071d1c6428282893b1d1c24e400b8e8e002c6b38d7c82631d2409842778e9209da3adc6c91cfd18ae3a38d648b331d1c6b145958d923a0204fc09f010601fa2c9c60b0bf60f2a2c5c5950b26162c58385990b3913fe4e984fe8bd31aac315402f806e00ba0cec7470d923214725819c88db1d2423685e88dd70a3c6bf45d78dd604842eb4757800e2c5a3aacda10ea735ac22a4751854a2c5a22cc45903111d3e243839282db05742d881d08077019401d864e82ab05b40aa840c8e9b059c378474b8c26211c58647499ed218747b5449b8e8e359424d437d9b1e0df2156c7ad0c3a15a2131ca5904c5034e582835301a62f3c20942a9855a0aa408b43c984520f223a3cd590456356a269ce5f09a6398218ccb0d063210ea3a2c54b16a6151a1cac2890729063e6428aff192e063a3a1c63d0c6e0f3a3a0c4291e310246179809084af116c19d40918512045c04882568e7f11dc5a384788e7b3214106866500b11cee18282d2833732145808cad0bfa066a39ccc85031e2bfa371cd751b121b8a39ac64d1cad1cce491892502191cc608580ab08dd0c665cb83188547072415185f8831f063c09c85fd195d1cb6116823513aa1ab44c4472b961a0b541158ac707ad1ca61a5836f16a6152a355c4bf0d551c7e051871e8e4f1eb435a45c9891e270c2e447258af608f2323c61b0c8d1c8e1b5861b0c8d120e24180a306611c860c48d9f1b651c7e24a83308e27016c389471588de2e1423841e785ca079a389c2f10c891c1e38383d28e230c14384c21d05b519061728167089218640eb805f00da0bc432081168d7f08c4074451d8dca1c220c8c17502a50626314818882b318a400b8d8f02b2368c2538db7095a064413f864d096a395c2608e6d09963a0435f851c867718a419d470f8c520642252c62909491c363148158830f18a40c3419d8c520672385c60702ce15045ca85428e13)))) (q (q (ReplayFast.packedGroup 6 0x17042df881d15fe08a45868aaf050208b41ce89130e5a14f452889ed02ce08ac26f82e50db2039c5288a370e661b3407187991012204402a80c70b8603b2073c0e707c61d9c3d4869b00aa202c41181d2817f0b9411680bf103902a61e48b0c810b2c34309826e81072c1c172808101522c34318808502ce36ac2a68f211eae3c1c28282930d6e09b40a287f51c663b1c6bf8f151a3e05240a3862b09363cbc022813d05021aec1bf8e870b3235e400b8d8d0e1a15e42538db70e1e19340a98e4b0105056676382e502ce1fd471982811d0e00c40418739192d00c601880270815054e74e8e5f1cc2134c1fb89530d420a6c3aa8db303120e7c0db40839a3e05240a3862b0d7616646bc837f1e2a3a7424d8f2f0106048c2ac859f0ec60a6c0ac413d8e72325a041cf151d3a347c0a481470c56126c79786bb06fe16646bc80171b1a1c342bc84a71b6e12b4387827f0c9a395c736813d0b2a394c74a8e3d1d52062425d8db30982020c321816b0d790216172808505aa2bfc11382e514a2244c0b389d30a3e13ac31786a903a105160fc8d3081cf2abc48982e5045a131c140855f0efa1cb406680bf876a18ba054c22905a902164898a5105ca170458385bf04f62c342518a3702ce147c28285070f72074413682810d6e14f4188877d004a176c57f85c30bbe0f92040c6310b822c2c31e863709462c340b3808101ce051404287d90346067c2c8817b0a8e1fbc2a88aff038e2c0423780a90ca2080a042caff161618dc58685c10c6218f425181670102039c0a289f705ca021408d8201083a10640bd881d02a6103405f8553031a29020a9c11b0126059c2af810b0ca2110416d815306221c9a100c08505ca2c2c31b863d0946059c04080e7161a170441382e70fae096a0c6c2e70e8902165838b0b07a2102474384190c6e18f425181670102039c3fd8e331b562c342e08631028a27dc11e814f0fca1aec2cc82e504021c446bf8d1f0292051c3158d791b1a15e46db870f0c9a3cbc7638f571e0e096478a8185195e1b6408e89d3010a18cc0478e9d09360dac2df88151a620b9c1bf8369103a042c16d840d05fa154c2a2860b0c02182458b827d09163ac4725818c86d338cc6d58d1f0292051c24d862b1af2005c38684a713a6096474e8f2f009e01142e183690b8a0efc3fc87551b66062471e87011cb2165425484b31d2a3aa425d84c10c8610a433a839f1d790f4658586370c7a128c0b3808101ce2c342e08631028a27dc0a782010db2153c319808f160e0b94585882705ce1fec0b3863106d6175402d8405009e01142e1842d10520da421f8545077e0f42202c203103a156a1e8c60b0b921822100cb0b0c6e18f425181670102039c58685c10c6205145808aff038f0f7c0c2c9f7047a097c0a741458d160612073c5c109d21e0c3f84081961618dc586863d0c62170449189250aba20b408e80810346067c40c865081032bfc58586370c7a128c2ae85c10c622c344918925160e16fc416811d106238cc6d58d1f0292051c24d862b047a1f9435d85991af2005c38684a705ca20bc3888d7f1b1a15e46db870f0c9a392c72b84a91a620dfc0b3854f06d609647838f570c663b1c0478e9d1e5e274c40a825f0db20f445188f1501ce102420c8e8704fe02046bf8e4b160e36ac022804f0816071c6a1829b0eaa36cc0c48e3d0be2394c2ca879d0eb639a42f58e6107ee0cec49482eb08b614743a94081903a042c16d840d06220bf43d685531012151402a8601044209f40408eb10319039e1728b0b0e2235fc4188e33160e16fc1b58e4b02ce09647838ec71b563a7468f8149028e18ac24d8203085a016c2ea846f00fa10fc0578e8701ce2c1c2db836b008a013c4148221040213642a284db0c160514202898081cf207408582db02aa0c440734405925210121e8cd7f161a08f47258b0702ce09647838f571b56164c3f385451e2a35ac2b985711ae636243dd8db3031238f42f88e530b2a12cc3ce875b1cd2397c32f85ad07a21afa418c8250ff520be58586310c6e2c344918925047a2c042e0863d105a097c57f47df8c8a2022073c0e70b5a1f7a416c14f0e4b04ec1d0455d8c622c1c2df8d3116160dac31b8b0d1246249411e8e4b0c7a128c0b382591e0e3d5c76382e51b56347c0a481470c56126c2e08f2f09d21fc41d08689063a3c542d887d902762acc5558ac51c6604743f28d6b09d61aec1bf8d770b32005c6b9870d06fa129c6db870f0c9a395c2548aff04be2c04388804f1afe102c11081c71a860a6c22a87551b66062471e85f11ca61654259879d0eb639a42f58e61098a0cec4a6838908b5153e2a787250c1615122adc16705ca18c42e08085104e0b6c17382fd04b6291c3eb814f023a042c206855b0aba154c23c8545026a182c3008b170916182436c8afe905315442a7857300f5209e0b385470c321fbc171855100f51fd62d8862e8c631fd43188b0b15b62c3431c841b095d18c63fa86310346067c585863d02f612ba412c1a3033e05ec1018650900f36dc3874631960a1fd4585863d100e0b9416a84af044a18c40bd481d844a157c40cc17b0405205e3d784ea900f16c45824805961618f40bd84ae8feb2c2c40388050fea201c25147f582ce1fbc3f882e30e8a2c1c2a98551160a0cb401e807b083a1ebc32887f4902b) (ReplayFast.packedGroup 6 0x2b1c7978ec707160f3c4e98e870ba6211c6d58d7f1a3e05240a3866d1ad635dc6c68d311a72325c39c837f0aba15e44038d731b12039c3ca86710016005c0d78f571d8e0e2c31e8e4b1cae12a42f8827f0ade12dc260853f085219d475e8eab1d220bfc31483df047a1544483899513110f3e1e781c70c5238fc3808e590ade12a413f84b70982190c21486751d7a3aac17f8e908cc32c1471a8e3d0e0239642b784a904fe12dc2608643085219d475e8eab01023a4232fc19f02f502065838e4b071e0202191c7330645195603f810a872f243c1cb460589821812318ca4704b61f5c0a7462d8b160092315c2e50abe0b5209fceb90d621d8409f845e8c532c0465780048b3f368c2bc84910b3d000e194800305d505363778886826304c40a646058d7a14fa209c8290a8d03160628412825f04bc661447988b20e3206fc36d132a11e2066c0df019a26220a5c0b1029506ee75c81ba86070c0c28e45f38a7606ea2f5c6711cad14ce75d81ba83cf079c36844d989da14ca1a9cbb3110d0b0e37084d8800b35fc6b58d311a3e325c39c837f000a2bfa088ccc305863302002c11108aa001217fce4b160e38fc2118e531c660e3c3f441b395fe1a541a982fe832f065c0d9459f841a200a290c6d9130113462908794842b207c4108b1882572bfc4e9868f0429001612b859f092213446618cc1066604ac00282ea8bd304e41bf43359cda15ba14ac41b0669039e07387bb1b3e0a6c00287fe84ef3c2c78b8f29067e0a540cb8277036516562ca827a887720cc37e43358c2610ea13bc277066a096479245df9c66108a2ddcd311a3e1fa421184d307ee16ea2edc5710f1d17266b58d7308a6039a2e2ceab1d79002656580088423350c1088d4488470cf42118e4b08b916ee35082b504ad0cee6b582b504ae1bac19d42a385460a842fc45af8e361daa2cccd951b2e0abc3a845958c6e2c2a268cd1f04ae0cec17481c5838a350a09fc13f08b9056e0cf815a88db06c478c82591e4e1344236401596d609ea006c015001a1bfa273c8c509cd164605088490db9129628382250d0d06be25281ae8aeb1c340d744a7894a129a0d3c70d094d04c609881a6832f04c40cb44b38b2a12ca2b8c5951d2d15be2ca8e94828f051c31545679b721c3a2aecd4f0b31156e5e286288a631b4c298445b88b62c320adc21f02b5038e28180e28863025c21843e191aa0f82069c8350cc1032e06580d28aa70b9c34b43478a0a0d1a2a8c95b0acd153e3718754805f068c017450d82861ccc52044218d3e14321a0c94b0841026e1ac834080ff026c03f454b93ae198a19dc62d067514f66ca8d97055e0a942f443e193ae0f82294c8e1106622ea28fcd9f08b1052e58080b302950ce64e68b1883130ce40c44215842a2bfa1f2c413179e0f9228ec2e50e1113de10e873a89b717ec2ba44d99362261a24dc29b08a5122e22a86a10535116e5698aab079d110625784c70f8e1caa135c6f704d510f621e875706f5108e735875a84032c340a78200881b0bc42b443bb8ca20eea205ce3d010110161c68d9e87a3186c2dd43c9961a061434443bf961610241dac4c308590e762178e8686d32b4c52a88d50c490cc61b5878c85c3194458285b1006e13aa082c10508dd0a66661812b19810a2e305860884df152c5a78544825f3304096812e84032c3456d867a83f318f431b83cb15662c320f3c1230b5904f609e833a83a71a840c341b78666061a0c6c65105a9056664b8aff1a3e2c0465685fd00b1054e0d88f18828b0b8416e413f86761a8409ec7c108b5044664b8d1f0ff20a6c002828a81db38d45828b071c960e3c3bc40cf819e108a01dc61b160e195458080ad0c362c1c1b580110e62013c01d811081c718dc2f940819ca61fa203ec30503cd009601285bf160d00960128afe8063157c16e402596160094018819f034605ec11a40318c6200c404085c115b605141d089f913ee2c2c4708847038e2c04042802502ce03b42f9862305ca274c09e82350812106409f8b01026a24943998b0701c608b402e836b015e11c403e839305fa0b74087804f0abd04fe12d86e905ce182c2a387ef0efe176c2a881210fd620541cb8093027e0a620a2c7d5006104f60b385af0c0a150a09ac6010ade1512076c5c109d21f541d04025804a16fc58340e78eaa0a3c6cf40e395b613dc4fb854e804b18c401880811616021456d85c10faa0e84012803105a200c404086310b822b6c3ea83a113f21ccc5858085124a18dc57f8b0706d613a40b389f70a9e2b6c42387d511c217044e986230f9e0b9416482cf00ba22ec580881502a202bc461810f0a5201543ef402584b60b9c168816709d2151c2a985510fde2bfc2748167038e0b9416482cf0efe0744206805b01d200940bd408595b617044f687d5074102065868503010202145854081961a18dc5854031810200c40d1819f01c502a658685030151038e585817b046900c60188b06818f3ac475980bf8916124c58b4083881204d419840318c6236ac0408b0b01060b9416a8227103a02fc4188e3304522c347ab8f0705260964136814502ce04f435d85991afe347c0a481470c5635e46c685791b6e1c3c326849b002e1c34253837f00623c547978ec705023a1c0a98e4b02b102fe585808105ca0b541368311010618c45838167017e)) (q (ReplayFast.packedGroup 6 0x2c1c2dc85b7071e3cbc0c78adb06fe16c42ae842d077e35e426484bf1d0e363400b8aff192e15e41688035006e38d401e84a70102211c47089570d5a2de403d85550fa613aa03dc5b9059e0b4456d895716f225744ad84ed0d5a17041b280e712ae2c2c4ad86ad12ba2f4c4f68801096217943e9810b023e0554301807b01820ab435a4081960232b40ac85fd0876153c7258d6b0ace12b42cc84550c9a09fc22c8e571c7a39b4040856f1d223aa475284bb09ae09643c0867500c606fc0d88642827f3acc249843c8243071c39e40e782ce104a06ccb0d160a2c1c01a81c70e7902162d681210da100d605981c712ba256c27685b915b6170441680950a1a0b9c39284e9010a0b4416482bd15fe24941ef86c702ce015407480348167071c10180b315260c04585863701ce155406c40e7838e080c059822b15262c2c31b829481b308ac18c40b3838e080c06c8dab0b82347c0a48d311a7235fc0a3800b161a3d5c4ab86ad12b620e45478a8b16163b1c74e8d6b1aee363400b82c5100e06bc09f858b1e5e1c9409d8e350aa619345838e4b031e16dc2de838f1cae0dfc2558e6d085a039c25984c309921e54743853d1c7a15bc0408ea91d22135c25d8ea50cea02cc0df806303620964321413f8b822c1439285b9160d02ce09f8eb9017202cc070420395fe080c585863704f50b162bc83970afa200a137c31105a5080e0e38b0d12ae3a747638b0b0d5a3d5c6d585c11a3e05246988d391afe051c005825904063c1c2c58f2f04de155c2aa85051e2a0b145868b0b09d225744ad813b074218f439e42c5960a38d4257863d192e1ce41bf855d1af2363400b8b071c9615e40d382e1071e201c25683bf0fa6193474381591cae09fc2a78e6d0f2a0b142ed426f8406071c58689570d5a09bc58285b1160e00f44148744858b38f4040426f838e2c34585826f0c7a162c4ae895b0276080c4ab86ad0b8220b41ef892504b60b9c5838b7905ca1fbc0b3874500b620a401a82c502a109be0e3873c8407071c5868b0b12b61ab44ae89570b82080c27485571732155409d873d0c7a17944008a45158a2b045278a4b140a100430180d70236030427587d308de2c0405788e7066d080e0e38b0d12ae2c2c4ad86ad12ba2f4c2e083cf0c7618f409d89ed1002154c52283a109622814582820305ca1ebc2af84010c0603045838b79007a1c4c404831111ce0b6c1378b00879f071c39e43378b9a0f02137c7d31049071e0e38b0d0b29071e2ca83370c5a2c2c2c58423038e13a456382e70b820f3c282851b04de212c424873304b618c43ec863d0ed909be18e8adb0cda059c1728ac708b63d5c29b85e5063a2b5c2208aa5158e17942d88e331b5635fc68f8149028e35ac6bb8d8d1a6234e464b873906fe15742bc88070c9a039c3ca8e3d0e02002c00b81a71cb212a42598f2f1d8e0e2c113865104da0c445838e4b0502394c743856f04de3a4417f87e90c52397c73087bd0df614e42d082ec8883093c16a8651008e08d20e3c1c715fd108e19b85b11609039e6b58d7f0aba144407343979b461ec42cf426f9e0e12dc7558604838f18b4563833705ce162c2e081c7108e1f5456d85af07a62904492814e838f18b4585858b066e0e5c1738f2f0b8236ac291863d088218f42d88e331afe347c0a481470cda35ac6bb8d8d1a6234e464b873906fe15742bc88070c9a35cc6c480e70f2a38f4380800b002e069c72c84a90966059c12c8f0705ca3d5c5638ec7071617941b181c704de18a42b984230ae212dc2608643085219d475e8eab1d223a4c74384090a7e38cc0b382e5058208945838e4b068e184422e863f08bd14fe127844b0859148e19b858b05ce1704291884b10921ccc12d87d90ed9148e19b862d1616162c1cb85b11c6636ac6bf8d1f0292051c3368d6b1aee36346988d39192e1ce41bf855d0af2201c3268d731b12039c3ca8e3d0e02002c00b81a71cb212a425981671e0e0b947ab8ac71e5e3b1c1c585370c1609bc2b98b071c96394c2918dab1a62347c64b873906fe19b40a48d390aba35fc6b58d731b12039c3ca8e3d1c96394c58381471aee36342bc88070c9a1c040058017034e396425484b31eae3b1c1c582811d0e15bc25b84c1103a14fc0d18045085209b417886750622048475e8eab1d220bfc3f486290a721b42291c05f0b5a1fa42b884b7098214fc21486751d7a3aac7488e870501117e2d6845e8883212c42487330c610e5e2e089ed09462abc31e85d31096212419187d90ed90cde31683370a062c341cb862d066e1534585858b079e059c2a0860b0ba6141c3f8863d0eda068c0bd8234872f15342748b0b05ca0e5c586866d09462abc2e9822b0c7a0b9458281670a46205c127804704690e5e0b387f10a822b6c31e860b088107561cb81d4879f13a42e084a3155e18f42e9884b10920c8c3ec876c866f0cdc5868594866f165457f862d0cda0cdc2e988471a3e05240a3800b1ad635dc00b8d7f1b1a36ac7ab8b0b0b163cbc763838b1a6234e464b873906fe15746b985791b12201c07381af0f2a19c41e7862d066e174c42382e5158e2c2c4f6874308810f3e783870b04b23a1c3308e8704b2174c4238dab1afe347c0a481470cda35ac6bb8d8d1a6234e464b873906fe15742bc88071ae6362407387950ce2002c00b81af1eae) (q (ReplayFast.packedGroup 6 0x17364e481e6846f0b9411b42b581c62c2a06cc2b501b10f961f28b048703199414c8381066502f620d80bc8b93350c6a2801d1056175a287cb050e66143a2dec22b0ba50f5e30e861307ad16e60bd865481132c04056811300ca145a019c0330111071e086879b038d14961a2854286bb16fc0bb434191ce1eac1ae426b961a258c23a425f9096097a117c26b160107b60b885730ac90646117819102150426563823d07a503fe2e0805502ed03f63d581ec81f303fc07e80f9021214941a045af9d6226fc75942d3961a255c1694569960a274c2b445a39c962c1c25484ad0ef619322d0c5870ec20c5a2cfc02d0c9e0f6a2cec7b71d21122610b848887eb0fd40f54177960e05da2ccc6811609165620c82348437066410d458f95821dd2183cd3107720c1a1d9c45f100d0bf61d983ad0a850a7e5288909053d0636172818c81bb072c06e85aa828b0bf40a2406982c201a412a404d80320084026458b8ebe11522bec8bf11922c6221bc439086e093a254c4a91c96395a1bfc73906fd14b638e871b0a590c1e69c880285f30be41838b168af32c04329456d901a21cc4074423961a2b6c2114569960a1a6434145579b1a368a2a9c2990f6512ee0b48691097511f623e873e8a331b9c2a94219893e0862289c8c915aa189227ac74b0961075e20d841f161a2b6c251406980d201b40eb44dd82ae0c5a1b3cb0706ce1b3a205c68f08150b8658381c90b7e0b842a6449f8046007c0b081ff0f69102e3b28b04880322a445583a086f31ccc1f943439c660214205419383262c0214bc1670c31086658384dc840b274c10c409b8b46167201fc343013500e63478680804f009c111803f0071077e0af8620838f144c20040bd8c26077a059cb0b12b602cc4ae89ed017a127c31e86ad046902f64ad86ad038e1b4c06180bd06f1071e58581c70c7a1ab411a41c792b62574059835714a627b43568a450b822c1c21682050aae1eb43568957161627b40e385e50c3a21b4439836b09ea14642b142058bc6256c4ae835713da1e8c14b820501ae02f427d45578166256c4ae83570f5a294c4f68b07148a170430d836b0c2a2e542b14379885a178c27d40b381661ab41bc455595fe13f446886e5176a0f8a2a9c58f0e9208322a7c8470cd1151e0ae85070a8d0f3e586895b079d00c617280308a9b17dc08b454b86d611ea040c9d30d32298404045358c361cc228bc36b0a6910962e085b90d89060e4bf818308591046585817b095d0f562fd822908910d8e2fd836316190a7614e8b06857b10940c441d593a60752141c2bd0a2d06a60d48282817702ec58341b383662c120a1c83d0821024e049814285ff0bfc58343cb961a0f545ea83ca86a70d4c442435f91ae0d7a0acc89f02b10da65568368801323b4004453f92b216ba23cc4791d61007600e8019041914f6011801f041914d630d847086571f14195425b94b21f1412d43f393da0fca291c8bb05ea194430c402d87b600b41ec4511960202b4014442388462c32276c4ed160d1436554870489db0cc41b583da89bb0724264cb0704422cdc1ed4127936a277c093441195b6104225dc1690f3e095201cc03903b112ae0a7811b0cd500ae0b3860700561d3223cceb3136503a6580805301d1104e280863b0825050e49281430d8d11d6586830117b217fa14dcf57053511b63e5856c85e7087417282f287e7294418d43ef87de045a0fdc117069607ea1accebb00c50a761ed829d0092013c08b8359021507ae1f986da83d307ac0f483d880af019402b84748357042c0d54465906a10020d5c1ab0ce5117e6b98d8f0af1117637289d31315060e4ea818288b305ec32344579602042c02780e888830bc4201c1170512100a21ec2e714b2075a21dcb0706d61b3a0aac09502a910161b5805a85071ce42398d39100635d41418405031104fe09f8eb0886305ec3e94425856a11e2211c84707a503ae0758118858f13ac16344178c6618d458b429b9e2a11b20c4c73908e634e4401837f053617246b582b503121bac22c44138b4a17821fcc0190036007418b43f78e6610c408643ef85e20d842b543e395fe274c34c842682cb05942b98544879f2c3455783ce852b253414a40ef8b320fcc07743cf89ba0f2a037c29d00de0f621cbc15702150d9620c836485ff0fa417f435f94be152a151c3e907de0a8a19bc28907f21b6a077cd951b2e0abc17582a507f203ba186c2fb06190a8e15582a285ff0d7c1ed40bb8fd20bfc1fb80bb05d6095a18cc8c50d650c0658688470cf90b86025829c85a72c3441e867e858b19bc58642bd8a6a2c12155c2ab054e045a156c58302510a564a88b1883fb05bc0fe427d88ca0f6213dc16f0ae615a2101cb050d32296439983e2838f1ab41bc41b58c722b6c586418f9b3e159a0acc89d082e0aa20aac7a70f3208120a4caff0d2a1dbc212412b95fe1c740954035806a16fc58341219cda12ca073cc9715fe2c0465687910bfa036612b838d0675010e0da804281830cec22b838d04ad00de1728036800f1ef4003827c816718ec585408f92b608f2040c913128500de0b381d6806b00d401b8637161500de0e38035006d01ee174803d8922071201bc30106f100d605988e1038e347c0a48d311a7235fc0a3800b161a3d5c4ab895d0d5a256c5858ec71d3a13b406c8121011e) (ReplayFast.packedGroup 6 0x1c842a9c3ef0aa51a0678386808a232c04182851083ab029c07041cf839e07522f9c32d032109de26b85f304ed1aa66d58d6b091a01ec23d8d431a8a0a3410b812e8d3f3b1c58582591e0e038c267403d9a6200f234dc14f0211139664b8aff0d361f020d4c18f09221a7a092c51f05d21a5a05bcd6b192e0c1c6b98d8915fe06a405a80b705d204920d4cd6b060e35cc6c48d3106fe071427281a8824b0ccc09241a98352154c28f469f831e159c17481c50f811a6e2ac845509ca02dc199403d81ce00f412b46979ad634c428f803d03511a4617482568ce70ccc203449b8b7606c60d8867288f701ec23d849b0bba0162347ca530f8a2912067cf15019d10ae585840908550d56172835488f711ec03d4681896e1a02345c48d0e42101c14c82ea8d0f12dc03384c10b4d1a060d081bb0cf501ee6bf8d890e4201ec246430788e60c1a148ca5906ae1532074cb01061603a20ffce9d052207fa2f1cb0d158e08ec2f1467b9e2a3c1c12c86688b8b165434044999ca612dc3f484c10931050620f817b0af6050224cc4cb1d2211a42e284988b3b1674250467194b21ccc18d452b92c6258439985e68a2b0cd433844cf9c7a187c26b866a83ff12d40ff41738e6a3a742b78e3d0c3e394c26085ef0e8219d4297817309ad13362978499826219d42664277834219ea067c4cf04ed032e31b8b0a818b145429580c50196033a24bc49709322c5a0ffc4c10cfd07ee2d881fa83fb07fc0fe81168a0713a428185fe8d070a4433ec4b70b8a068433e467b899619ea339c4690ce5193625b85c50cd514ce25c8461034214cc3344137840e04da2f7c4cf0c99169e78481b10b1e169c23485ee899b1d0426646819d22128233fc52f0cf9128625c8ea50982128433ec4cb0cea19ee23487410ce704c4266cf27099919c625a866f8a5e19ae26086750cd3132c3a0864d88d23c9c2f7c197099b0cfc23541b1836213322ddc1b11e3510a621484cc8b1f10a478d45019d563afa25ccea9097112867548ebe8017002c25040178016005a234cf5708d111ae7ab846a878b138c1e244358b762c1a075c7cd01d50fd600787f2817302e42c743b5876a2c2a0f5c4351619041e1fa81ea81f7041c07d894d112e0acc176409b8a02026a0aac0a102a9082e2f78b0083bf16a4105405989a6016204ec50703bd025e04b809c8b2b193458344d385be165213dc5bf04f504de09b8802824b115428f41139602028c092811282e7161c269414182e605022fac7d3021503ae5828a590bea03aa331c0a7073d194e1b5853489af3a7426b46219c7a15c226bc4d70ae23aa230fce9d097212d475482911d0e16922b8c6210ae10c7e18f85af0c3d0fbe661878b198103066bf87b70fd20fbc06080b50ca5187e10a861e8cc3106c20f84de8cab1f54294453b8836107c34440b1960e16fc0bb40239b2e22746ca4021804600842d640a7814e02c431c40c9816e02e431c40198032006c2d640c58192031219ece330bbe0cf42b840638a76018a329c66503cd0536447814c86bb0d7458346139ca6184a24dc49b08f5184e3f4857089a716b43f443ef960e1fa43db84d30c2509ee13d83ee8c9b17ac2b745a59c7a1692324c1230b59184e19980c088db188c23644358c26140c21a45a58bee1892228cb0706d61b3a173c2e70b4a0c6a09ccd310272101c22845ef827234c46568aff192e17f4203840e8adf0cd42f7856e88f70a3c39041e183c2102423d44899a86351410884890419190e1048d6b08bd0cde02a833681b7109c06d865689cb11543e0866503890ab62728b0c80ff089c03f420b84160ab231fc9d30eb9103e5808cad081e114229dce9d0a7511d6586823b08e918e63688b05071e2c1a2d6c5ad160d18c658689610bfd12ce31084b28ae715cc318430785be0c1c68f463182e2158a316c10b09d6057c1b941399a6204e2312c56f0c43392c729429785ca0a5a290cb01009e05fa1f4c95d0a410dde58283e906960dda2aec0d90ef10f9e2098b0a809301241f344518f9217742ca43eb960e0fac1ed43d98b7e0dac02983d885bf1144401855d0d960dfa0fdc2df03f518663e0851e8c23095c10687c0891b126c39085bd051e1842243cb01195a17f420343fd87520f6a181c199060501860ff8487091a018219bc053101107ae0f583fd051107ae0f583368c2335fc3e0449d86961f6a09cc1391a7215741838d1f0bd10ece24e83b28aaf002c22980170412155a09bc139026d15be737856e8ae339bc2b844b39cde12ca302ce6d0ae112a633884a88bef19c472c45f18c9a12a22edc64d1cb1159e6d085668b7b36843ca4147828e35da229c1471af1002e0a3800a80b30164229445580b211522cac0591ae9114639c845088e71ce4239458f816a176a0e3c6d3038d15361938176857b1534583410982122c320c8c651032106a60d482bc82ab21240aa40fd8f7e03f225dc2290b790f3e2ca8b0a843f163c586404d8f3e12ea00fc01f009908161028b0483bf087c0ef434986922c1204ec09d079d178e3838b0c853f0a7c58240f98f1203e22f0c41d0c91097e4ae825e8127025c04945db8b561e843f645d78c0607e22bac63d16150ece00b83b28aaf201c2ba43b3876615d2107c4e913da0dba09cc13908e508266bf838d0aad071e0a781c6818f083c104820b018d))))) (q (q (q (ReplayFast.packedGroup 6 0x2c1c6b58c97060e35cc239814708be2bfc00d85fd014e36ac1d988070b46096407181331afe36240a287210b7a008c174858b0c7232b42ee848b1d0e38cc0b5827f0e6a3c5428a41459e5e2bfc00d85fd014e04cc0a28b07192e11cc6b58147060e36ac1d9845f100e168c72585eb024a35fc58580e304b20dac7638e9d1e0e0624187858b195a17742458e871c66165471e861f1e2a394c33581730fd214bc09181d4861f166c1ef87b711ce392c05d82571ca612442938e3d1c6607241ed825f0b82053c0c741898bd62c2c0718ec71d3a3cbc0c4842f1c663c5434f42dd866a19ba03dcd6b060e35cc6988d1f06fe01ea0c4cf071d0e165474884b9098206220a2cb07192e11cc6b58147060e36ac1d9845f100e168c72585eb024a35fc6988d1f02ce0b941bf85bb1c7a394c0a2819781760e1c3f441458bd63c5434f403d9a3e35fc002803c8267029c6d58aff003617f47978b071ad6325c1838d731a6208740a283b902662c1c64b84731ad6051c18380a71b560ecc22f88070b46392c2f581251e5e2bfc00d85fd028a087430d8b0b01c609641b5816705ca065c349826708fd065e4738ec71c963a747978f071d0e097c2ca84b909820624748859b07be053c0c785c10ae63c54335852f0ec600b20c7c7c504b61ccc3b887ab0fc220420c4cf2f1d4a140433a867a828b08741478b0b01c609641b584731ad6051c1838dab0766117c40385a31d8e392c74e8f071ae634c468f816705ca1cec1bf8013195a2c14719847b0e6a38f40928e530c3e10d426084d70ae219d42148469032e11ac19f8f270b1e3c240a28e871d223a942d380671d623acc2c38761139208340f3855c828b0b940b3861b0c0e0d1c179800d014a19440134133891a101c39d8cac824b0484259838f0bd9029e57f801b0bfa2c1c6b58c97060e35cc239814708be005c0538cad024a0964583836b014e32b457f801b0e322b6c3ea85fd16163b1c7258e9d1e5e3c1c64b84731ad6051c183845f002e34c4147861b108e139c2a780e31a3e0bd445f88c902ce0164009818f160a38cc0d785a30e6a3c541dd8189003a14f42ac8763014a02147438132824b35fc2738d890b16347c2b381af0b46049427381670e322b6c3ea854f119222fc17a88471616051478a83bb1c660cb425784e50459051638c8adb0faa153c46488bf108e38d478a83ba8267048428a40a795fe006c38c8adb0faa392c5838d6b192e0c1c6b98473028e117c00b8d3102662c1c1b58b0b015a186c3238011083a029a099cd7f108e139c2a78d891a3e0bd445f88c902ce0dfc2dd8f150352129c39a85a307760f3c090825f1c96139c0b3871915b61f542a782f50b761cd458580e31e2a232445f884704b23b1c74e8f2f1e0e04cc1ef8187029e18745608ac508021ef4532837b096a19ac29783351d0e10ac21f868482672c2c07182591d8e3c1c6b58b05085e16c419680cf005e01e42578e8702f61074358819f02da10343e082dd028a00dc1d686011a8a0c3c10b8132879f35ac010801901920bac35086188777392c39a8b0b01c63cbc71e84b31ca61a7c2cd87e907be397c73084c5129a090c0c3c25f0eed029e10e83ba803735ac64b830708e6051c22f80a71b560ecc40385a3003609fc2ee8e8680373cbc05383cf1616038c12c8c971ad62c1c2398147060e117c6d58807195e2c047638e4b1d3a3c1c24584630bba38cc2f58e871c7a187c2ca8e531e2a133c0b9866b0fd2006c331852e82eb1de4010801901921a841758175030d1776585840904690f3e5858089160d029e5858b01160e2bfc56d80a70cee1c6c3118235079e107429d860b04c5029e5838b01161602240718f15192e11cc6b58147060e117c00b8caf1afe11840d785a31c963cbc6988d1f016e059c17285eb0b7638f42598e530bba1a7c2cd87e90042006405380c90d421ecc0ba83848d63392c5828e35071e1cd419a84b9094219ac748852f0b3605ac28f426395b623843ea840d160a19c413186918ee21eac07f865b8fc2204a206c2e502ce00bc1fc855f09d6017c0fd417599863304332865b03cd02265808511060a148430d80570112141c0ba840c8bbb3c1c74e8e4b0bd638fc3db85710972135c0d08ec70cea3cbc33d40cf8b62033a245c02f0d6502de6b58caf1afe34c464b8d1f06fe122c58083071ae6362457f851f016e0ba41f7869682d7008c293816a8b772c2c71a8e3300f212bc3fa865f076d004e19687f50322004c29a455387be154408644e58f8e0eda05bcd6b1a3e34c464b837f09ca0c1c6b98d890a3e124405b448b8f82177427244639ad6325c1838d731afe362469886b115fd11866b58c97060e35cc6c48473028e117c57f818f0ace154c2c543bb85ca0eea1c3c0210192122a1accb01195a17f42c541cf8246073a142ce9d09ae12e433541718e1611343a6403d8d2200f2067c225044e0cb43d7810a80e33c2c2dd861f037e033a02bcb01060a087430d87030a2202b40bd805700e20a241428171070d0a6e23185010cea0d641c584b700ce0a6a1acce9d0c3e1184260835909373c2424d429b89820a6a358c6b100f51ace585832d0822067c315468784b23b1c7838e910d3e0e2c32645a784b2118c280867501c6169c1c586868b4f3a7430f846109820d642d3462f8c5e157c32046b1880e) (ReplayFast.packedGroup 6 0x35ac0a3830708be005c6578b011afe11840d78009036e168c57f8b0b0c6e1f142ba8f1514b20ac40b38e4b1e5e09647838b070716255c5638109085613a46d584630bd6049476381cf160e2c0400481b712ae2c2c31b8a590aea1f14158810913f213a431a82e502ce0d1c1b58409043e181c56385c104b610b44928733097a112c223808d047a1be412682a50cad087e184842d0abe112c37841cf9d0e15bc33e8e910f6e01e471983f90b620dbc17582570b1619941f781fb062e182c0e741098636249408441d3889610b20dbc0090c762c2a0cec57103fe13542504175820e0a72091c0790c41002600483e7160d03160978384815335ac64b8aff0ef205d406481230a4e06da03cce3d1c96394c200402b86d6116200dc6ad12ae1c8a004c0a9003600ac0048b0101b22bfc03c8b0b160e06740718b07192e11cc6b58147060e117c00b8d73005635fc6c4800906b2159c0d78aff0036168c580807907be036411d8185158e108c6d585bd1c9617ac092825f1e2a154c0868917120e1ccc4e9838b1d8e1bec47385fd195a09647978f071a62347c01e8e3f0f6e15c43268e911d263a1c0b989a11c6603143bc83290042074a0cecb0107be097c08689070aa60db439989d314b21a6412d8203128617041f882ee80f301e40718b0a81b321241a04079960e2c1464b84731ad6051c183845f1ae600ac6bf8d8900120d642b38aff0036392c71a8735002e06bc2d1838f024234c418f8ac71e5e255c03c83b9085636ac246859b1c7a15c40b98e871e2a1a1a03cc01b12ae2c140048b010df6239c6b5802b1afe0d6457f8cad158e3cbc0b382e50b621fd406c80791b561f5456d88470a061c641b186570a86052c1278255095e05641a280470a4501e664b84731ad6051c183845f1ae635fc6c485671c9638d439a8017035e168c5838b05071e048403d803d00f1002600480e3161505d66b58779004200642d682eb033905b62748651158e0d4c44187ad0df20fd42c2814e825334c40ba40798b3603b41ce400982ce01e40158aff00362b1c5838957085604a40b6821f001232ba10fc07900362bfc6b58c97060e00ac6bf8ac712ae10ac1408e8708e6051c6d583b308be201c725816d1c661cd42d1827f1e5e118c2ca8e3d1ca6100478a8686831f2b6c2368676831b0cd42b7802100320bac390416d960e2bfc00d8ac700f2255c215848a8253122c58240fb872604a206cc4bb0c160c3a03cc0d91e2a325c2398d6b028e0c1c22f80171ae600ac6bf8d891a62347c1bf81a9035e2bfc172816700363cbc583838b05023a1c07d87d50fb236ac03d84a904fe01e40b683b7001218a207dc01b0716036478a8c9708e635ac0a3830708be005c6b9802b1afe36246988d1f06fe06a40d7816715fe3cbc5838e8701f6006c4ab838b01b23c5464b84731ad6051c183845f002e35cc0158d7f1b1234c468f837f035206bc57f82e502ce3b1c12c8ac71e5e3c1c5838adb108e238418084230c4622ec29f821f155622fc0a783df1c96168c65780b70bd615bc13f864d1d221edc2dd8e3d1ca61fa4010801901921ef417586a114ce0e142bb833281f736ac03d84a904fe05b4314848b001303ec56b8a67001103ee563895707be061422d825f0df6274c1728b0b046a131c20e818d0ca208ac2af821f0682195c027810d0e66241c111828301f60a520b6cec704b23c1c71f85f70c4a1934748848b0bbd0366583801b160a01e44ab802f095e0b940b38b0b158e1acc1968411083a2b6c42385030ca205b41b182fc817b00d41ed402b843a2c2c01585fb017900ae2068aff00362b1c7978b071ad6325c1838d7308e6051c22f8d3112ae00ac57f840d003610a2015cb01195a0c7c2fe83df1c9606142118dab0766201c2d180d9077212342f581250f8a2c044ab83df030a392c12f88e7071609647638f2f1e0e00ac0c78e870b823c542ca864d1d220dac30d857306860dac2e082e5043a0bfc07f802d072a0a2412484e30f86264414543439c6638f472987e9010a07aa06cc4731ad6051c18383b308be201c2d18e4b071609647638f071ae634c468f816705ca00ac23d8e870b2a09fc78a864d1d221edc06c83ad0a7a15641a1442992ae087456384f715b6211c211853f06c6053c224809307be099c02a84f8881b325c2398d6b028e0c1c22f8b071e5e006c21483b9002e38d42538b0515fe2b1c6b98d3112ae10ac6d5840d100e12342f88e3d0b3617dc2b8812502e63a1c78a8686873b38f42fb85711d8e2c2c783839c88572b6c33b8623084510a6582816705ca0eb21accc9706b22bfa20dc4b700ce130424d439d9d260e742d3440d89ee0c7a200cd6b192e2bfc3f480bb0192162c19986650c910676332819c8777166c076825d9d220a6a015c2e5043a059c0158437089609721d6cb0b065a12bc3fa8387883a064218fcc97090e2bfa187c2270abe13ac29241eb8b6603fc32541d59d4a065c74841bb8c0e186c3e182670e2906262d7884711c21f5430585930af614dc37984e904860c7c53288110f521bd432241738c0e1382099c2591e2a3c1c7438e911d4a1a047588eb30b0e1734099414584b23c5478386070bf63a1c2e241338cd214cc0dd80a70ef1006e00d8b0d0bf62c2c20d81ea814f35ac2c3876102d6184200dcec71616392c74e8f2f1e0e)) (q (ReplayFast.packedGroup 6 0x12cc2a0834d1d0e3c542d28e4b093101962ca83cf0669015e0db80090aea001c4738aff07be1f1452c82b10067097c0a7810d05221dc43d580550cb500a611e8ac7030d001e0048007161a18dc5854019801a1942003cb070052001c00c81a3033e015c585401996020c1404e8b0b0a4200aa003c009161618d43198637195e2c046bf846100e602dc64b84731ad6051c183845f002e06bc2548b0700520dac74e81b70aea0b940b38f2f04b23c1c57f8e4b0bd604944e980071e2a019400c86071d0e165425c8ec70982051426587b708d218a40988dab08d61f5416482d1108e2384311833f11763c9c46488bf0e8219d42978eb3018e06244b489670cba076421e81b300660e7a032c1b71e2a2c1c6578b011afe118403980b7192e11cc6b58147060e117c00b81af0952392c2f5812500122c2c31b80291d3a15d468f8f2f04b23c1c16780cf1b5638cc314861f1c7a01e40948276803306dc0038f1509d22c1c6578b011afe118403980b7192e11cc6b58147060e117c00b81af0952392c2f5812500122c2c31a86330c6e00a474e857505ca059c68f8f2f04b23c1c698824f04aa017c763801904b23c1c0b981ff089a38cc0b2806480333a1c2ca84a11d221edc3148dab011a16a42d88e331c7a394c3f48e5f00420064077820d05560312046c2d101c9019671e85ad0c25001e5838caf160235fc2308073016e325c2398d6b028e0c1c22f8017035e12a472585eb024a002458586350c6618dc0148e9d036e15d468f8f2f04b23c1c69880651d0e165425c8ec70982001c7638073016e32bc5808d7f08c2392c0328e870b2a2c1c64b84731ad6051c183845f002e06bc25485eb024a0024585863700523a740db85751e5e096478382d11b563c54314859c800f001c7638073016e32bc5808d7f08c2392c0328e870b2a2c1c64b84731ad6051c183845f002e06bc25485eb024a0024585863700523a740db85751e5e096478382cf019e36ac7198f15011a1282003c0070c16180429d8f15028a132c3db84690c5204c46d5846b09ea0cfc2028f270e8219d4297876102d6031c1068037070a16a4097400785ca059c02f82551c9618d4319863706d63a742ba8f2f1e0e03941738007124a248c01386ad011e2f4c4ae82f1096220b43e9810e800f15d431b868915562a9472586350c660b940b382590b620b9c71989251246009c71e823d1ca63c542f284a1158a3a443f480210556001a087c5c1059a0c2427540e585ca059c02f82591e0e190401b80691c66031c2d680939c7a14bc72986750fd21f8c20d406580e600245858637005206dc2ba82e502ce0964783860702e610247198ec700ca048c6d582cf049e074a032cb07195e2c046bf8461016e325c2398d6b028e0c1c22f8017035e12a472585eb024a3cbc78a81fe80532c1c5808b0b0012024c4ab83050c6e06dc2ba8ac70052182c1b187430602212c437887109d227dc28e813b02b6068c032402996020c1410e82e502ce1f0c02f826904ca099c014828905e20d842b2856309d2140c2e083a10fb20792032cb01060a186c2bc80ad0a2205fc0bd854b066e019417882cc8127255c57f89d3158e2c2c00486370aea0b940b3816d031e36ac3ea82c9059e14fc42388e10bfe188c1b189f9029e093c12a87330126138c32c842100aa1424072810e831f392c6578b011afe118403980b702da3a1c2ca8b07192e11cc6b58147060e117c00b81af095217ac09281b7001215d458586371e2a0e2c79782591e0e18a43db8e911d8e19f2072c0af01c905b603980b7195e2c046bf84611c9617ac4ab8009161618dc2ba82e502ce2c1c303834702e600347198e3d1ca6063c09185711b561fa4167884711c217fc01080190d260aa40b6418f960e00240db807316162c042ba8ec702e638cc6578d7f08c202dc64b84731ad6051c183845f002e06bc2548e4b0bd6049431b8f1505ca059c79782591e0e1a0c204808d1b560b3c378844b0859023672580b71afe347c6578b071ad6325c314807902523a4a039c00900e62c3431b8b0a80e72c045838b0b011a0c140c78b071602023400d8aff036e2c2c00486370aea2c0418285790a221484056861b060a1f1452c82b102ce2b1c084842b09d214740ad81bd038605ec2a5806508820bc4039418f8e46148420c8386816b2b1c215407380e61d12046c00915fe06dc58586370f8a29642ba82b113a6392c34c8caf160209647838d7f08c2023474e8ec7031e2c1c00481b70aea2bfc5858637011a3b1c64b84731ad6051c183845f002e32bc5808d7f08c206bc2d18f1513a6392c34c8f2f04b23c1c303834702e600342048e3309061cd405a81ff024636ac4628677057e188c131418f9d0e073c2ca84631b5623140c7867711c20afc49286230c4e1a4441641cf992e11cc6b58147060e117c00b8caf160235fc23081af0b4609fc3e28f1514b20ac457f89d30d323cbc25084b91d2213042658469026211ac19f8f270e8219d42978eb11d66270c4e485ab039e36ac462818f0cee238415f89250c4e20b43d5821e839f35fc6578b011a62325c57f846300f21edc71980a707f2073a10fc0ff1025073e20383ef073d048e6578b011afe1184725873508c6048a05acd6b192e0c1c6b98d89160e34c457f8121024a03240f383cf016a19ca046cc9708e6) (q (ReplayFast.packedGroup 6 0x2c1471a8c9708e635ac00c8147060e117c253838f1c9612b40078d731a623c1c57f84e71b56201c39a8121007e2c1c0038b05071e38d464b84731ad600640a3830708be129c72584ad15fe003c58580090c76139c6d588070e6a04841dc82591e5e18dc319863d1ae634c4783838b1e2a007c2cd848d063e00bc1fc81670b6200a43908d891afe01f42f981c1037a107403f8377088100fe74e83bf1d0e0cd425c84c11e2a12842658e9108d2166c098848d08d60c7c19f83f91e4e059c01487410e4219d46c4852f1afe161c3b080c7088100a61b58d951b2e0abc248852705d60a9417882bd0e9e127200fcec7071e181433e8e91077e3a1a008c0a701d9003e57f8007160a003c5808b0700522c2c0048637036a004471a8c9708e635ac00c8147060e117c253838f1c9612b474e8f2f195e35cc78380891e2a3b1c1df8d7f04b20fe474384611b1209fc39a8335097212842608e910996166c234813108d60cfc79387410cea14bc0b5801f073d00a60038b051602004400780090aea2c2c58383f904b218dc6d58f2f195e3b1c1df8e8701122c1c0038b05071e392c71a8c9708e635ac0a3830708be201c39a83350032129c25681211d3a34c47838aff1afe118c71e859b09ae3a4433a8ea50536106c076839f014e0fbc203400f801e00a44ab8b0b000e2c1400481b50c6e00cc3058300806716c416782d10c8100a6004800f1616255c57f86370169007e28f83ef0b15003e0088f1500122c2c31b8b010c6618d45838007160a38d464b84731ad600640a3830708be129c6d588070be215d412c8f2f195e0e3c6b98d311e0e392c39a8121007e2c1c0038b05071e38d464b84731ad600640a3830708be129c6d588070be2392c39a812116022c2c1fc801100523c5427480090c6e15d412c8f2f195e35cc6988f0707720e2c763800f000e16c4582400f80662c143038347003e0dcc1da800f02be1054160845680673a1c19a867d1d22166c2468463080e1994178816700fa1ca4019403f9a3e05cc2f48e870d520e2c19a859b1d223b1c33e4033837a100a014c0331602001c5828b0b07f200242ba8b0712ae18dc3198635158e1a2418e860b0456059c172802f0892093c02f82a305e207ec2a084eb0696011c18b82ab085a01b415084bf01f61aaa007cb010c6618d4582834f09860d1c1da8349078610e420a8029054618b4129800f056e115a019c0070b622c12014c3f905e21a7418b401f80d62c1200cc147002d0046004863b1615001e5838aff036e001c00480330aea00a4585801f0c360dac31986350032274c1ef80650fb2068c0cf853502f600042828011080a0f440f6803f015e0d4408b802d0b820e84039882c80cb2bfc00481b7000e00cc0148b07003e0dac2ba8b0b0c6e0192039c0d505ed019630d83df04be053c03287d50fa2147430182610792182c3e140658742019413a826508de02dc3e140658b821b0430a401f95fe06dc0038009006615d40148b0b0c6e255c1728167043a0f7c5638057030a0f2421185510c160db412a826904ca098428e87d9074217042b18b950ac100661728167043a181c1a38019001a007c3498191050e041c022809105e20d841a68541070616a424b405792ae097c34d4033961a18dc585402980521f640db80090aea2bfc00383df160e00cc6b58c97060e11cc0a382d11b560ecc22f88071a62347c1bf8b0b0032097c0a783a10b823a1c0cf81a304b20aec165807b095218dc03981670fb23c546bf83df1e5e3c1c6b580d900ae3b1c11d800113ee248c15886890ca20e8436a8a550c1600347258a67049e017c743859509c6274c1c5890704fe19f419082c31d2226ac0e280650f6d01ce0bd836b1d3a3cbc72585eb0ade3b1c0468e3307fa10b200cc607068e0062032c389027900ce00480290fb206dc2ba800711ce2bfc1ef8a59056200ca02bc23d0df60364563823b021a0c941b183c5049d00a60148e9d00122bfc58381b7000e35fc6b58c97060e35cc6c480571a62347c1bf8473028e117c0d48017035e2c2c31b857507be3cbc12c8f071c96168c12f814f00ca06dc57f800707be325c2398d6b028e0c1c22f80171afe35cc6c480571a62347c1bf81a9035e168c7258b0700122c2c014836b0c6e0b940b385751e5e0964783860702e6102471987351d8e3c540398575059e211c1278187088a1742039cdab00f601cc09281fe80cb3a1c13f8ec7013a38cc39a8065097202342608dab07be097c0a78f2f0e321f542a78f150742232445f84cb14ca299c234837b099902761728167076e027421680b78c1614ea04ec5b1019e1902046c07b08e635ac0a3830708be005c6bf8d731b1234c468f837f035206bc2d1827f1c963c1c0348eb11d66161c05389c903ce1edc3bc825c80e735ac2398147060e117c6bf8d731b1234c468f837f0352392c39a807b1c7a394c0cb857080d335ac2398147060e117c6bf8d731b1234c468f837f0352392c39a8017035e168c13f807b031a38f42978e530cea075420d402980122bfc0db80071afe35ac64b83071ae6362402b8d311a3e0dfc239814708be06a400b81af161618dc17281670aea0f7c79782591e0e036456380291d8e08ec00089f712461a242ff82e707a6182c6d58297045618bc03d805f00d238cc2548e3d05e216b408b84790bee) (ReplayFast.packedGroup 6 0x2d669883070416114c268837d100e02b67638e331b5635fc64b8473071a002c0d385f11c7a17dc092861f098209646568b0b0c763cbc2ba8f15099611a4098846b067e3c9c3a0867509ae38cc71e8dab160a15547258d1f0153394c02b40a796020dac30d8511015a15cc0f0409f84e209cc237409d8fee0dac585809d034614d4263409d85ca0a4a04ac095033e2c2c0d1817b0469025617282d481273cbc7198c9708e6114c00b81a70412201c2f88d7f16022c1418f87c909a238f42fb84b3099e177c0738d1f0aa9024607e8670811b3c5412c81fe81132bfc74386e513a6142c014406f856a2c340378575160a2c2c31d83f3124a248c36980d30bad01fe58386c303e60d7203ac60309fd01be57f8b0500dd01861ef8ab10dca180c2a986790d920f5c24280de804338cc71e8e4b1ca63a746bf8c9708e60e3400581a70be217dc25984b5195a2c14267866b0fd2015c29780210192347c28c806080e70be41cd406f846a0a0435684fe80cb2c144e98b0d0d12097c01cc0390c0501865808d7f160a0cf407385551a3d015e3f480c9192e2bfc06087e900421a8202acc97060e2bfc09c87c91986330433287870389014e57f86df111e036a025c7dd124a28fa023c51f05d21a5a003ccaf160235ac64b8aff0d161234003872080731ccc01c404195fe2c042fe8cad192e35cc09b820a807f176c31240319d3a38f430f85a51ca619ac3f4852f0b0e16b2014c0e1096a3c1c12c863905b9008e2d485430a9201d42c18116800f101c01187a48003000458680e3161500060008007160e16fc57f84a505ca06640148b0b00ca00c41b5832d02f60fac264810b07da027c170849f022a139c15382a1082e0b52018c32d0abd00a62288b00801b043433387ab06a500060038b070002012c1ae400180022c340718b0a8003001c0cc8007094a2c2c014803f160e0034034817b05ca059c0718adb160a2bfc12f84e7108e00c416783df029e01840c3800112b6154408585930f2613ca018caff001a001c58584a5005200fc071884700d205ec56d8b05008e2c1c1b585bf0c3a1744361805b02de09ec08b850500ee0104018404787be061a020c1ef07b900fe580843a8053001c0068b0500522bfc38c8957000e2c1c56d89d3108e140c56386fb11c60d8c01f82e502ce08743e1805f04d209ea01fc883008200fc4fb863080832bfc47186fb158e211c38c8adb13a6220c01f83df00ad00fe11483d5007e0562014cb070b7e2c040748053061607f4037400d800e2c1c58584a515fe2c144e98e330b7e392c7838c9708e635ac00c81471b56069c039807f0bfa059c10382e5060635fc0238e9d06d6038c034817b011a32b409b8d7308be362440385a30e6a0034252806902f62c1c071836b04be0b942098167160a274c2df869914b200a41ab80410c66024404a8717124a0d6c277850f0bce0d4402a84e9026a0d9418a855f07f6119c04e404184be0d5c583836b0b7e0b5c0448717124a1a94277400d9a3e066c22a848d003e38f4092857109ae187c0d080a70c6a18cc04980610002256c49189070abe042c1e4828305b6182c17d805f049e00342718041130e11dc249848f017e0ffc0ef811680c318cc31a84a502f6038c1b582e502ce08f40c3861d0ba211bc02d806105e209ec01b82c70a36089c3c940a781c60c0c6bf84131e5e36ac7198b050d6e0d1c099409d861a0b6a048cb0706d616fc11e81870c3a1744361805b07b605bc327404780fe2bfc0038b0b0606097c6bf8b0708263cbc17282070bfa01cc64b84731ad600647198dab034e2c1412c8e4b1e0e051c4ab838b158e3b1c023807300fe2bfc0038b0506061a6452c80290122032c1ef805681232bfc582869914b200a44e980d1046e1db402b85390e2e24940ee80ea808f347c16f8d7308be362440385a30e6a011c0658091195a066c22a848d003e38f409285710126015c0a78187124608ac78a867d1d223a1c173817081272bfc1ef8b0481230b94185808d03ca046c0c2408d86ce157c0094089960e08f40a7831d0c3a1b0c0f78179052101fe0038b01087501ce58580070aea1294034817b0469011e0038b07094a16fc023406d9c6a01ae2ca809280d32c1c2df805102ed01960cc80510b69011e583823502f6014413e403f8292142c17a84e309b500ce6568e4b160e039c0544029960a248c102401f9c9616f42cb80ba80270b9410d400986761de2003c009000e2c3431b8b0a801f0cb43294007800e38d464b84731ad600640a3830708be129c5838b05071e392c256802902e63a1c13f8d311a3e0dfc17285b102ce09647638b0b001218ec79786370c6618d431e8d731e0e004c0038e35192e11cc6b58019028e0c1c22f84a7160e2c141c78e4b095a00a40b98e8704fe34c468f837f0b62096458580090c763cbc31b86330c6a18f457f800f0bfa35cc783895707163c540198dab100e1cd400f859b00f6123423d828d1a8635141088cad042e01f42fc86ab03720ef2009ce9d06d6004c6bf8d8903521cd419a84b90982011c6d582d1006e3c5401f4047960a0e3c7258e350e6a0cd46bf84731ad600640a3830708be129c256827f1a62347c1bf8f0700d201ec05383ba807f031c33f40338066182c18040299616002431d83b904b23b1c79786370c6618d431e8b07000e)))) (q (q (ReplayFast.packedGroup 6 0xad4586806515b62c14585800d0faa050c58086550c460e8458385c106d62acc29d84f5080a1f4c016802786120bc427582cc801b2c1c58282b5000a0194004802716162c3457f883d11862b6c3ea814311c2195438d871d0c46178c1e586310742119442e85c1014e0032013cb0d107a2b6c57f8ab30dca04ac1698957079618240a78623132e0b62004cb0500ca0ad4586800113da001456d8a5100962c2c1f987d512460c9c583825100120dac016802706122abc26f866109ea180c20287d3023e0bc408585050ad5009e15a8b0d000a019456d800113da2c1452887d516162c1c00483f306d60e8407f8a650096248c1288aff00ba2c0438c88e50c1e22fc557831d0cc213d423780af048e0f0407882428013019415a8b0d000227b40028adb160a1f541d08a6714ca294402583f3124609441938b0b15fe017402283cb0c162a8c03980090066238423a801304d60b94140811f0f56059c02686ed0c6618d4168805f0116009c03b8b0705e605d203bc00d03ea22640ac899d131a03e458c4073954627b456d87d50742299c5328a5100960fcc491825116021c64472860f0a1a052c2be819313be049c3fe83c7045e136408c879906f101be12c805a80cb0f9c583405d955229742894045960a2c344e98957008a244c55783e914a2137c162884d13261ccc20583f680672c344f68032808b2abc1c840338b2214ac004402b9a6238cc5828e4b0065008e2428684800b2c1c58580450009004e58683f3124a27b40048771047500265288b0d13da0fcc4918108800b008c00082b5000a2bfc5858b0512262c34557895713a629444f68ac70946174c22d874315ae212442586d704de0a0439983230c7e26242cc80cd14ca26ac4d783710e5e1cdc10a82b308650016585804500ca15d47198dab192e11cc0118d6b028e2c2c0048013060e117c4038e4b0e6a000412c8b0512262bfc4e98019034e17c401d8d7f1e5e3c5476382b5161a128c015895d195e010c231800500f2347c71e81250252135c30f805c80cb0b9416a81a3033e014a02ec06300b719d40df805a801301741818ec71c9636ac64b8473004635ac0a3804106fa201c6568aff160217f4698831f08f638cc71e85f70032069c2f884b30c3e0ad47298b050002244c5868aaf15fe274c698828f04b217f4797836b1d3a3c546b58e33192e06ec12f8e870086347c21a84d71d2219d475281bf00b6018c0338eb10b0e1d842ec820d03ce002202ecaff056a2c340118001160a274c4898b0104be010c68f8b0b005615d46b580411afe362412c8dab1c66325c2398019034e051c1be88070be232b47978f151d8e0b94725873502c634c41ac85bd003e38f409284d70c3e19d40df85ef02a6018c01e803280b7054c2f78575036100ce01987790a7a156404240438b22080a015c8e7160a0f7c586825f155e29444f6836b094614ec032895b011e1f443d58725030e12c4193802d07b61744237805b05e201dc057802a80070214001804280a72c2c3a340458c760d5201dc07d0e46068c32f402b822e0b340c5808680472c1c15a866d056a2c340158b05004613a4585809d0fee01cc022803a804738cc6d58c9708e600ac27482b5161a01bc048830708a60824403809516162c1404c8e4b0e6a2bfc46887c50d32296405c86350c6635fc1c6800b034e17c46578b0108263cbc74e82591e2a27b478389f917b60da476386e513a62acc27e83e300a6048402e8dab08e60c1c2298209100e1cd46bf838d0016069c2f8812108263cbc78384090906023430287e91ca638f4268813919820a640b382e50c0e029409682db004603dc041405d9d0e0cd42508e910fd2394c71e84d102720ccc2b480d7039501165598aff13a61b944fb89f909d20f7c192814f0da6180c2e7805d023a182422780af06ca0f4428b8651008a1252029c83915fe397c73084c50c7225343c2824300a502665828dab00de32bc01582b5161a02446988d1f192e0dfc02a84d11c6638f4239830708a6082440385f71d8e27b47838f1504b22c2c2098f2f17b635fc1c6800b034e17c4259861f0982132c234813108d60cfc79387410cea026426b40a5868e065432840999c9602a204ac09505ca0b5204acb0b0346067c0bd823481232c041ec406f856a2c340158b0515fe0f7c0a7825e80572c1c15a866d00de2c2c015806f1616025415a8b0d160a2bfc048402b96020c1429087f7005501ce204863306d61fdc30d8685068e11f424087310346011405285730b6e01cc1c9409187be1b944e98ab30c36026441f86d30ab6180c48380910d09026630d836b0c7615d42eb81f90132028435687250baa10142e085730b3d0246242845c80df0ad404a806f01222c2c04a82b5161a02d431d8aff160a0dac41c8575156607e44ad825f0a7612c4392846f0b82040c0bb4091995e015c0098b0080af3c1c74e8d311b56325c239830708a608244038057161a0dac05b40579b5638cc6bf8c9708e60e3400581a70be22c3441c8b0515fe2c2c31d83691e5e15d47638e8703f217944ad827f1e2a25745608ac504b21c940488a651a3e044472584d309a238f42d28e530942015c74840b79616102441c85e50ba210fc21640b5812a36ac64b8473056a01bc7838cad016a0ad404a8199161a20e42ba8ab309621b0c0f882e505b5) (q (ReplayFast.packedGroup 6 0xea419383da80332c1c57f8027000a0062014c137060d007e063806680330dac5868575160227b455788e704be128c29d883901a60cbc4ad84b10bae0c94015400b834600a2002c00505ca00c2002cb071c96000c01383bf1d0e0dac6bf8c9708e6007c6b58019028e3b1c5808aff161a097c6d585fd195a3cbc74e8f1505ca01041be8d89100e06bc2d1827f0b62059c011826d006634c42c5831f0b7a17ac2ca84b9000a002c0e883ab076202f2005cec7161a16443998003161a27b47978aff0656170401682ff07b60bac1f882570102002a002ce9d1c6a166c71e84d71d220014008cea500c60044033400b9c7e03b43db800a806707dc0584021865a00840b1403180460a4a00fcb010006239c018801f05ca033c16a80238346067c029401f80060efc5868839155e2bfc3e280b311a21e8c00f85370302222c4368023043e2042018cb0d1072198411a402b88de04ec35180af0d5e0f043b98399148a0f8453282428017135c005402986d614d2013cb0b160e0694001863b0135008e40d8b0d01661e8c55986e5003a163429b8ad315ae0374079833880430dac2df8227044a157c028822d0d4e06aa00fcb0d1616007c2ba8b071616000c1b585bf065a157c0d680510d4e08b200fc2e502c5007658689ed01660ab200acaff13a6000c1d7844f0d5a10b2009c4d71d2200363cb806e8007000c583400b80c6001612c805a80072c14001800b0256001457f8015059e2c3456d88c30caa1c6c100817c8017001410e8003000a002c114866c8017002c00a800480172c2c57f80050456000c586800d1b5638cc6bf8c9708e60e3400581a700262c04657801d060e114c32188070be2008400f805700462c344fc84e9192e34c457f80050456000c5598b0513a604e402a866505320dfc1228241044a089c1788d1f004e15141a883e90405008e2688e3d024a000c0098caf15fe0014115801d161a00346d584130042007c02b8ec70aea325c239830708a6190c4038f151e0e3cbc12c8ab31d3a38cc5828023044a089c0138e87007e12e426084cb08d204c4235833f1e4e1d0433a852f1d623acc2c389c903ce1fa47258e52804f2c341b58409095610b44ae843f0ba214da011ce9d0339008664b8473060e114c32188071c66392c39a401f9b5638cc6bf8c9708e6000c1c6800b034e007418384530c86201c2f8800515fe08ac586800d0026104c65782811d0e09fc7638d311e2a3cbc74e8b05004238f4268813900aa330c66083ef06fe1e1c014801f1a3d00866d58e331afe325c2398003071a002c0d3801d060e114c32188070be2001457f822b161a003420982811d0e09fc7638f151e0e3cbc12c8b051d3a00fc25c82850cd614bc7588eb30b0e27240f387e91c96394a00fc69911a229643e280b8801b2acc58280d3001a15ec27f80230cf100760098b0107b1004e78a8aff000a08ac0018413161a2acc1b58dab160a325c23983df0aaa239c12f814f1a3e0b7c2298643100e004c783801d161a2bfc12f8b0507be053c78a80050456000c2098ab30332007c15c85750bae12c43e887710d8605a40f181f3087a153200fc19915fe2c14002822b00062c340098f070826171c6d58e331afe325c2398003071a002c0d38b050aaa347c16f84530c86201c2f88ec71e5e001412c800909a238f42fb84b3099e08fc14081151d0e392c018401d9a620dfc00e857503f2175c258853b12b61eac23784050e4a05340e285c10f9205dc26881030159007657f8b05000a08ac0018b0d002636ac7198d7f192e11cc1c6800b034e155468f82df08a6190c40385f104be0f7c0a78ec711ce104c7978ab31d3a1b944e9801d05023a1c30b827f1c9602843e887ab0ee21cd4298814d011200a43ac86950472215c119401d80062bfc002822b160a2c340098d311e0e36ac64b84730aaa347c16f84530c86201c76384131e5e0964004809309a2007429e87630041004e12f83df029e034c030840900e9003658289d312ba00e2004cc9705be2bfc0cd840e8007000c5858001000a0b3c0eb8234800700240028b0b044e2c1c0068229161a0004001863b13da0dac582857507e6248c4928bcf058208ac57f85e50b96198430e8603080a11bc009825f0276040c2a6401392ba1f440a88313064e009a006c001000a08a45868b0b000618ec5828f2f15fe002458389d31c9608746bf8c9708e635ac00c8e331b56069c7638147160232b478a800d000a2c2c1148b0d0002000c4f6822b0bca187403f400d80820d641be8d890b7a007c4038e3d0be21cd425984d70c3e01bc031891304be010c68f803d0055000e002822504522c340008aff00062c2c5828b0713a60a0411a800d00a6107c11185c30236244c557877d053e0f941f4813b021a055417640039e2a38cc7258dab192e11cc6b5814700660c1c22f88070e6a00640d385f1000a08746bf8d731b1234c40098f2f15fe00245828b0713a608a45868ec71d3a00045808cad06b217f42de801f1c7a049426b861f0cea244c12f80431a3e00f4015806300e2016c7908f230b9216242bf85811426000a019c005044a01a40294013960e104c585400d809e014a004cb0b000a08a45868ac7000208ac58289ed001215d431d83d3079625844b1813b1412004a004c229161a09e455784ba800b2bfc00280091186) (ReplayFast.packedGroup 5 0x3a7478a8003160e392c1c7800b1a3e00241be8807035e168c007814f07be38d439a81211d8e0efc743833509423a442cd800709a1003e583800306d636ac58680050002009c55982591e0e3cbc74e8f150a760efc2168e8704fe0034003c5b1019e1ebc003400d9d0e3b1c7258b0d000613442ca84a11d22166c00a83a90179002e57f8b0d04be0014000883915661b943e2800b09d227dc4fc814f064a046c34686a3042613ec0e68a2513b227344eb842d0d5a05041e6856d1036090a005caff161a097c55986890a7603f44ad842d021a0c944ec868d09f5001e3fb800e800b2c2c0018005004e001c2288d31160e0dac58689ed15b61f5455784f51e5e3c5464b8aff11c2211c0eb80971d8e0efc11a8723085a11bc74386330c6a0b446bf802b001600340018aff0632040c00f400d995e003468f801f06fe03d46608012801b211c47084f10b22189a005c8c30a5a1952003c005161a009c4f68aaf1e5e3a7478a8003192e11cc57f8dab160e392c228838f06d600bc698830708a63b1c1df8e87003a35ac01d80191ae6117c1d98d7f0aea18cc31a8807095a3624251853b04fe25744ad842d027600ac71a8735066a12e400883b914a61a3c1af8007161a009c251895b12ba04ec0018b0706d600141fc89ed1e2a2bfc529868f06be0c9c5328a6705fe0f6c17583ed0e4204fc0054007864e2994533800707b6166c71e83ed1d22135c09f800c802311cc18384531ad6117c4038e4b1c6a1cd46bf8d311d3a347c03d837f002100760028b0706d6000c0178b0d107227b4557803b05ca00642ba853b003a12c4216846f0fa6007c080832d019e194416d401f960e0dac0bb8221074600d200cc4c7004618aa002c005160e0dac0018c97195a2bfc58085fd161a009c0a189ed15b61f5455784f51e5e3c5427381d71a3e3b1c1df84af085a1014237819b1d0e18cc31a82d1005608640098d7f015616c43d785f28027392c0018b07071e325c239802908a635ac22f80171c6a129c256827f1a3e016474e845503521cd419a84b9008e38f42cd84d71d2201bc75285b1003e00da005cb0d1e5e3a740018aff04be164476383bf06f23a1c71a859b1c7a004a002c01905ca36ac57f8b01000a2c342ba802713da2abc7978f150006097c251853b1d8e256c09d8b0706d60efc2168e8700162c1c1b582e503d213240198199074a0e9c0f281db0c3a0584198400b805600b46bf821d013e1fdc16d832d001500b671a8d31063e325c6568aff160217f4014847308a635ac1d9845f100e168c13f8e4b1ae63a746c483590b7a17ac2ca84b90023166c71e84d71d220044037402b94a2))) (q (ReplayFast.packedGroup 4 0x12fc74384ad100e09fc00687c900aa350c6a28211195e0b940678217082e1834004810505b5002e5838007000a009c79787c5001632bc00a8b0700162c34002800115fe2344001800710722acc37286ad12ba256c221842d077e071c31984bf13b21a3427d84270186059c583802f07f216c4196855f002e13a410780190abe16e438f8113030608c41a8854680330c5c0fd824b0bc219441cb4017960e00bc196855f06d612c421287d30012003c27684eb02ad0056001832d160e00bc1b58b0d00022acc41c857b00121a242748c9708e611441838453071e392c6d585b115fe1b9412c8f071d3a05cc172816700fa157c743820f0aae082416d84ad100e0c4413f81eb1d8e004c0bd81570b420c5c1c087eb02721824268806c80272c1c017855f06d60024007840509b9004600185b100022acc57f86e5002a1824171802506d61fac0e48049022d003e1b5802f0be900260cf84310ca1001e003800f161a001c0138b01000a000479785550011003e001857500460b9406782d4801315d40018b07085e3a1c1c78e4b1b56325c2398cad15fe2c042fe802908a6005c71a81a7095a09fc0008f1505ca0084018820b0c861344403859b0bd61a7a003cc9708e632b457f8b010bfa00a42298017161a097c6d580050002009c12c8f071e5e) (q (ReplayFast.packedGroup 3 0x1e5868005000220e457f80030b622acc3728007160e0dac01780090aea201422183750ed21ae4283815d0af6113c3f5836f05c60c5a004cb0d004e0014003800b001a000455988390af61a24001832d160e00bc1b5800909d211446988c971a3e0dfc239830708a60e3c7258dab0b62096458680011e0e3cbc74e817302ce033c315807d006e3a1c10786330c6a155c10480c7002612b4403817b04fe3b1c00881571c6a0c5c03580a309a211c424487c8801b000c2288d31192e347c1bf8473060e114c583802f06d60e3c7258dab000a0cb412c8b0d00023c1c0138f2f1d3a3c543568443003610b41df85570412) (ReplayFast.packedGroup 2 0x58580e3000600143368000800b2c34557800312ae2b1c00285750a6e1db40d1819f00a5001658680050002000c4ab84a2800b19b4001cb0b000600141968b0d00022acc57f8839000e2b6c3ea88c3028614a4580871b0e3a188c10086030a7612c408f800f160d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x840042040000080800000000000000000a0408004000820200014000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x840042040000080800000000000000000a0408004000820200014000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x840042040000080800000000000000000a0408004000820200014000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 28, 45, 53, 59, 74, 87, 94, 101, 103, 175, 183, 206, 213, 218, 230, 235] 0x840042040000080800000000000000000a0408004000820200014000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 14 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 47 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 46) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 46 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
