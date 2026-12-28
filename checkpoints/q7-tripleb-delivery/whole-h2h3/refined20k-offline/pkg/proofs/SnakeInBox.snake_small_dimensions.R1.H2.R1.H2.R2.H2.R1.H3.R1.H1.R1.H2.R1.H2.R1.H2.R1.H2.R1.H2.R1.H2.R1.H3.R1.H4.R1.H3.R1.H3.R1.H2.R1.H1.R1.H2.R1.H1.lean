import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2b3)) (leaf 0x1762d459893)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x16224447889) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12789e))) (.fork (.fork (leaf 0x101147) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1c22844f899) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xee19c23827) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ca38c62865)) (.fork (leaf 0x11419b) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xba1340e80d)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xd619c31823) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xea1cc32855) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x2023e460881)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1141bf)) (.fork (leaf 0xde1ac2582b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ba35469855)) (.fork (leaf 0x19a2744888d) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xda19426845)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(start h 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1021842f85d) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23646a8c9)) (.fork (leaf 0x16a2644a893) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x19e3346588b)) (.fork (leaf 0x1e61dc39853) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x16629451883) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xf21a433829) (leaf 0xced96242))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1d239464869)) (.fork (leaf 0x1422744a81d) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c234466851)) (.fork (leaf 0x15226444809) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x14227c1081f)) (.fork (leaf 0x1622bc558a7) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1f22e45b899)) (.fork (leaf 0x1ca1b432845) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1101df)) (.fork (leaf 0x1b22844c889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x19e32c6388f)) (.fork (leaf 0x1ee1dc39837) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x79072)) (.fork (leaf 0x1d22e454889) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe21b43282d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x17e27c4781f) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x19e27c4788b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x2023f44087d)) (.fork (leaf 0x1622bc48831) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17a2e45a835)) (.fork (leaf 0xbe16c2781f) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c23646b899)) (.fork (leaf 0x340580a012223846010) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1b232462889)) (.fork (leaf 0x1021c437869) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1c22844e899) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xf21a433865) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea39452865)) (.fork (leaf 0x1ba2744d88d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1a233c66891)) (.fork (leaf 0x14624c41803) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17a2b44682d) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1722dc5a899)) (.fork (leaf 0xda1a432825) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13225c4a889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1a233c6388f)) (.fork (leaf 0x1ea1d432855) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x4e01c)) (.fork (leaf 0x15229c52889) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x18e31461883)) (.fork (leaf 0xe21b43582d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1da3ac668ad)) (.fork (leaf 0x17e2844f88f) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1ea3746a895)) (.fork (leaf 0x11518d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xf61cc2d853)) (.fork (leaf 0x1e22c4578ad) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x16e2cc53897)) (.fork (leaf 0xce19431823) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1f636c6585b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1a2334658c5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x15a29451825) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1d21a432829) (leaf 0xd259d338))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1f63bc758cb)) (.fork (leaf 0x13a2544681d) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ae35469853)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x131832))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x620bc1682b)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d6394718c3)) (.fork (leaf 0x1762744d88b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1de33c6384f)) (.fork (leaf 0xfe1ec3986b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x12620c09803)) (.fork (leaf 0x1762b45588b) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1ca354648c5)) (.fork (leaf 0xe21bc3584f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x103145) (leaf 0x1ee3d479873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee3646b897)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x110619268))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1ba3544e895)) (.fork (leaf 0x1622b448831) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 93 [94, 95, 125] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2bb)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xfa1742681d) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1a224446889) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1a232463889)) (.fork (leaf 0xde19c2782f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14227c48821) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x398370680ce18823026) (leaf 0x120810))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1d239452865)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x2022043f841) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xe61ac31843) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf21d432835) (leaf 0x12b826))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2023045c8b1)) (.fork (leaf 0x1d61ec3582b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ba3646a855)) (.fork (leaf 0x19a2744680d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xbe16c2784b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(start h 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1722dc59837)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x102131) (leaf 0x1f63746d85b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1d63346588b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1822fc5b89f)) (.fork (leaf 0xe21a432849) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x13623445883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xea1941a825)) (.fork (leaf 0x17e2c45782f) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1822e45a899)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11e80c))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x2023846f8d1)) (.fork (leaf 0x17627c4e89b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1de33c6584f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x640a813024043084)) (.fork (leaf 0x15e2b45588b) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ca334628c3)) (.fork (leaf 0xfa1b42682d) (leaf 0x12681c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023c4778d1)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x19e27c4780f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1da3345688d)) (.fork (leaf 0x1622b454831) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 91 [92, 89, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x17a2d452895)) (.fork (leaf 0xfe17c2781f) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f23646b899)) (.fork (leaf 0x1a625449883) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xee1d439853) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x14227448821) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0xe21a433849) (leaf 0x121892))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23a472869)) (.fork (leaf 0x1ba2744d81d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c2344668c9)) (.fork (leaf 0x110a1f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xb615429813) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1822e45b899)) (.fork (leaf 0x1ca1a432845) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1be35c6785f)) (.fork (leaf 0x1422644a889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1be3446784f)) (.fork (leaf 0xfe1dc39867) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x5b036)) (.fork (leaf 0x1622a452889) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c631c61883)) (.fork (leaf 0xfa1b43584d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1e23bc758cf)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x15e27c4888f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xde1ac33863)) (.fork (leaf 0x1622bc54831) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(conC h 7 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x17e2dc53897)) (.fork (leaf 0xe619431843) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x13e2644b893) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ba3446688d)) (.fork (leaf 0xf21d439835) (leaf 0x12a824))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x2023fc60881)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d61b43584b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1ba2744681d) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e635c698c3)) (.fork (leaf 0x19a2744688b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xea1cc1a833)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xee1a433847) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e63ac71863)) (.fork (leaf 0x17627c4d88b) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1be33c4784f)) (.fork (leaf 0x1f61ec3585b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1322240c809)) (.fork (leaf 0x1d62bc558a3) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfe1bc35867) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1822844f89d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x11218f) (leaf 0x11161b268))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x14227c4e89b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2b7)) (leaf 0x1762dc598a3)) (.fork (leaf 0xba1542681d) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1c23646b8d5)) (.fork (leaf 0x14224446889) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1111c7)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1822844f891) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1ba2844e89b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021fc2f83f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xda1341680d)) (.fork (leaf 0x1d62ec558a3) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xe619c31823) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1ba3546685d)) (.fork (leaf 0x16e27c4b893) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ea1d439865) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x2023c460881)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023045e8b9)) (.fork (leaf 0x1d61bc3582b) (leaf 0x124818))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xde19c27847)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(start h 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1722dc59897)) (.fork (leaf 0x1021842f821) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x1b23544c859)) (.fork (leaf 0x16a2744a893) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1d6334658c3)) (.fork (leaf 0xe618c29833) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1c629c51883) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1d21a433849) (leaf 0x122814))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1ba2844e88d) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e234466851)) (.fork (leaf 0x1922a444809) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xda19416825)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1f22e45b839)) (.fork (leaf 0x1ca1d432825) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x116a2b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be33c6588f)) (.fork (leaf 0x106a0b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x610a212422843084)) (.fork (leaf 0x15e2b4558a3) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1aa324628c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1de33c5786f)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1822c4568a9) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 91 [92, 89, 75] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1722d44a835)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f23646b8c9)) (.fork (leaf 0x13625449883) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d234464889)) (.fork (leaf 0x1021c434851) (leaf 0x128820))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1822844e891) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x17a2d45689d)) (.fork (leaf 0xd219c32829) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c2344678c9)) (.fork (leaf 0x18628c41803) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x4207c0e81b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1722dc5a839)) (.fork (leaf 0xea1a432845) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1722644b889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1de37c688cf)) (.fork (leaf 0xf21dc39867) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x5602c)) (.fork (leaf 0x1722a453889) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c631461883)) (.fork (leaf 0xda1ac3284d) (leaf 0x12589a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c4781f) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ea35462895)) (.fork (leaf 0x15e2444788b) (leaf 0x133836))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xd219c32863)) (.fork (leaf 0x1822c4578a9) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 90 [92, 74, 26] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x16e2cc53837)) (.fork (leaf 0xd619431843) (leaf 0x11a804))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1aa2744a815) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ba3346584d)) (.fork (leaf 0xf21d439865) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023fc78881)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1d61bc3686b) (leaf 0x123816))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x19a2444688b) (leaf 0x105603262))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1622bc1882f)) (.fork (leaf 0x15e29c4782f) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1f62f45d8b3)) (.fork (leaf 0xee1bc34867) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e6394718c3)) (.fork (leaf 0x1762744d81b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1de37c6788f)) (.fork (leaf 0xf61cc3585b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x18620c21803)) (.fork (leaf 0x1d62b45588b) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1aa33462845)) (.fork (leaf 0xe21bc3384f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x14227c4e899) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1ee35c698c7)) (.fork (leaf 0x10d18f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1be35c4f897)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2bf)) (leaf 0x1e62dc59893)) (.fork (leaf 0xc217c2d81f) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b235c6a859)) (.fork (leaf 0x1a228448889) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1d232463889)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea3545a875)) (.fork (leaf 0x1c22844f821) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1da39452865)) (.fork (leaf 0x1ba2744d895) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1c2344678cd)) (.fork (leaf 0x14622c41803) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xba1540e815)) (.fork (leaf 0x17a2c45688d) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1ca19431825) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ae27c4b817) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfa1d432835) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x7)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x202304588a1)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x14227c4d88f) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1b235462895)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xba16c2a853)) (.fork (leaf 0x1822c4578ad) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(start h 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1722dc53897)) (.fork (leaf 0xe619c32863) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f637c6d85b)) (.fork (leaf 0x16a2744c895) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1d633c658c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x110a1f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xf21a432849) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1ba2844e81d) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x15623c45883) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xde19c17827)) (.fork (leaf 0x15e2ac5388f) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1f22e45a899)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13e2744d81b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1be33c6384f)) (.fork (leaf 0xfa1ec3985b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762b4558a3) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1aa334648c5)) (.fork (leaf 0x10316d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x2023c4688b1)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1822c456831) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(bitC h 53 0 1 (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ea2f45a835)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1b235c4c859)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b633c668cb)) (.fork (leaf 0xf61dc39833) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1c22844e821) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1141bd)) (.fork (leaf 0x1d21c434867) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x17a2844e895) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1a233464851)) (.fork (leaf 0x15224444809) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe615429843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1ca1d436865) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1b22644a889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1de3446784f)) (.fork (leaf 0xee1cc33837) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x6a054)) (.fork (leaf 0x1722c454889) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c632c61883)) (.fork (leaf 0xda1ac2682d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e23bc678af)) (.fork (leaf 0x13e26c4781f) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x2023c440871)) (.fork (leaf 0x1822c457831) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 90 [94, 122, 26] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(bitC h 29 1 3 (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ee2dc53837)) (.fork (leaf 0xe61ac33863) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1c23746a89d)) (.fork (leaf 0x1ae2644b893) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x19a3144684d)) (.fork (leaf 0xfa1d439855) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x2023e478881)) (.fork (leaf 0x16a2b452825) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1d61bc35863) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x10813f) (leaf 0x1f63ac5586b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3a43c86d0d41a630849052)) (.fork (leaf 0x19a2344580d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1722dc1c837)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xee1bc33847) (leaf 0xc658523e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1d239471865)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x104a07) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x19222424809)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ae31c61847)) (.fork (leaf 0xde1ac3382f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14227c4e821) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x12223c46889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1f636c5d89b)) (.fork (leaf 0x16e2d459893) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 105 [106, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2b5)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xc21742a81d) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1a224447889) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1101c7)) (.fork (leaf 0xde1ac2782f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x105147) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14227c4c821) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ca38c52865)) (.fork (leaf 0x1422744d895) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021fc3b86f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1d62bc5582b) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xe619c31843) (leaf 0x11b806))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xea1cc32835) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023c470881)) (.fork (leaf 0x10e1a5) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x2023045f8b1)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1aa34c62855)) (.fork (leaf 0x19a2b44888d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x10c159) (leaf 0xea1942a845)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(start h 2 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 5 (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17e2e45b8b3)) (.fork (leaf 0x1021842f859) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1b235464859)) (.fork (leaf 0x1aa2644a893) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x19e3346584b)) (.fork (leaf 0xf61cc29833) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1c629451883) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1d21e434867) (leaf 0xcf597242))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1d239454869)) (.fork (leaf 0x17a2844e88d) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e234466891)) (.fork (leaf 0x19226444809) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x7a0d416825)) (.fork (leaf 0x1622bc5388f) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1722dc4c839)) (.fork (leaf 0x1ca1b432825) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1141df)) (.fork (leaf 0x1b22e44c889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x19e32c6384f)) (.fork (leaf 0x1ee1dc33837) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2102202402803004)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x19a324628c3)) (.fork (leaf 0xfa1b43284d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1de3ac678af)) (.fork (leaf 0x1be27c4781f) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19e2bc4788b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e22c457831) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 91 [92, 89, 95] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1722d452835)) (.fork (leaf 0x1be17c2d84f) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1c23646b859)) (.fork (leaf 0x12e25449883) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b234464889)) (.fork (leaf 0x1021c436869) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1422744c821) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xd219c32849) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13a26c4681d) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1a233c66851)) (.fork (leaf 0x18624c41803) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1ca1b434865) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1be36c6789f)) (.fork (leaf 0x1422644b889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a233c6384f)) (.fork (leaf 0x1ea1d432835) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x4f01e)) (.fork (leaf 0x1622a453889) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1a631461883)) (.fork (leaf 0xfa1b435865) (leaf 0x12581a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1be2844f88f) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ba3544a855)) (.fork (leaf 0x13e2444788b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x20238440861)) (.fork (leaf 0x1622bc56831) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 90 [92, 82, 26] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ee2dc598a7)) (.fork (leaf 0xe61ac32863) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ba344668cb)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023fc778df)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x17e2ec5789f)) (.fork (leaf 0xde1b43584b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f63bc7586b)) (.fork (leaf 0x17a2744a81d) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b635c698c3)) (.fork (leaf 0x15a2444688b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1622b41882d)) (.fork (leaf 0x1de2bc5388f) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x17a2ec5989b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d6394718a3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x19e31c4784f)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x14620c11803)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ca354668c5)) (.fork (leaf 0xe21bc3582f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x110619430))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1ea3545a895)) (.fork (leaf 0x1e22c456831) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 91 [89, 83, 123] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2bd)) (leaf 0x1762dc59833)) (.fork (leaf 0xc217c2d84f) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b235c6a899)) (.fork (leaf 0x16228448889) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1b232463889)) (.fork (leaf 0x1de1bc3384f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822844f821) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x120890))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ea3b472865)) (.fork (leaf 0x17a2744d895) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1a233c668c9)) (.fork (leaf 0x12622c41803) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x7a0d40e815)) (.fork (leaf 0x1da2c4568a5) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xe61ac31823) (leaf 0xb956b236))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1d432855) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x85)) (.fork (leaf 0x16e2bc53827) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x2023045c8a1)) (.fork (leaf 0x1d61ac2582b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14227c4d897) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x19a2b44680d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1a233c2884f)) (.fork (leaf 0x1622bc568a9) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(start h 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xd619c32863) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x104131) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1aa25449815) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1d63346584b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x129822))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x10ea1b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1822fc5789f)) (.fork (leaf 0xe21a432829) (leaf 0xd159b244))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f63b47586b)) (.fork (leaf 0x17a2844e81d) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ae354698c3)) (.fork (leaf 0x13623c45883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622bc4782f) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11e88c))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x2023846e8d9)) (.fork (leaf 0x1b627c4e89b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x19e32c4784f)) (.fork (leaf 0xfa1ec3986b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ca354628c3)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0x12689c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023c4748b1)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be3646b897)) (.fork (leaf 0x19e2bc4780f) (leaf 0x134838))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822c456891) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17a2d44a835)) (.fork (leaf 0x1be17c2781f) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23646b859)) (.fork (leaf 0x1a626c49883) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x19e334658c3)) (.fork (leaf 0xea1cc29833) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023e4748d9)) (.fork (leaf 0x1822844e821) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x10f1bd)) (.fork (leaf 0xe21a433829) (leaf 0xcd593242))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1422744a88d) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e2344668c9)) (.fork (leaf 0x13224444809) (leaf 0x130830))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1822e45b839)) (.fork (leaf 0x1ca1a432825) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1722644a889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1de3446788f)) (.fork (leaf 0xfe1dc39837) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x6704e)) (.fork (leaf 0x1722a452889) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1a632c61883)) (.fork (leaf 0xfa1b43582d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1e23bc758af)) (.fork (leaf 0x13e26c4b81f) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19e27c4888f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xee1cc33863)) (.fork (leaf 0x1822c457891) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 90 [94, 74, 26] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(bitC h 29 1 1 (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x16e29c4b837)) (.fork (leaf 0xe619431823) (leaf 0xb5563234))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1c23746a8cd)) (.fork (leaf 0x16e2644b893) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ba3446684d)) (.fork (leaf 0xfa1d439865) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x10614b) (leaf 0x2023f478881)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1d61b43582b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e635c69853)) (.fork (leaf 0x19a2b44688b) (leaf 0x106605262))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xee1cc1b833)) (.fork (leaf 0x1de2bc4782f) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xee1a433827) (leaf 0x11f88e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de33c4784f)) (.fork (leaf 0x102a03) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x15222414809)) (.fork (leaf 0x1762bc5588b) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ae33c638c3)) (.fork (leaf 0xde1ac3384f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1c22844f89d) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x11318f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2b9)) (leaf 0x1762dc59893)) (.fork (leaf 0x1ba1742a81d) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x16224446889) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x19231c62889)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c22844f891) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1822f45d89d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ea3a472865)) (.fork (leaf 0x1422744d81d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1c61cc33863) (leaf 0xb8569236))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xea1cc2a835) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x20238460881)) (.fork (leaf 0x16e2bc548a7) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2023045e8a1)) (.fork (leaf 0x1d61ac3184b) (leaf 0x124898))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ba3646a895)) (.fork (leaf 0x15a2744680d) (leaf 0x10960b414))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xba16c2684b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(start h 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ee2e45b8b3)) (.fork (leaf 0x1021842e851) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x2602c0380400620b816028) (leaf 0x1be3746d85b)) (.fork (leaf 0x1aa2744a893) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d636c668cb)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1d21a433829) (leaf 0x122894))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1de3b47586b)) (.fork (leaf 0x1422744681d) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1a233448851)) (.fork (leaf 0x11e23445883) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb215422815) (leaf 0x15a29416825)) (.fork (leaf 0x1622bc5382f) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1822e45a8a9)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x2023846f8d9)) (.fork (leaf 0x13e2744d88b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de33c6588f)) (.fork (leaf 0x1021e42c839) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x2402803004003004)) (.fork (leaf 0x1762bc568ab) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1aa334628c3)) (.fork (leaf 0xda1942682d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xca15424845) (leaf 0x114a27)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1b235c69897)) (.fork (leaf 0x15e27c4780f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e22c4568a9) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 91 [92, 89, 123] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 32, 56, 88] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ea2e45a835)) (.fork (leaf 0x1be17c2d81f) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1b235c64859)) (.fork (leaf 0x16625449883) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d236464889)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1288a0))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x112a23)) (.fork (leaf 0x1c22844e891) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1d21a433865) (leaf 0x121812))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x17a2744d81d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e2344678c9)) (.fork (leaf 0x10ea1b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xba16c0e81b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1ca1d434865) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1be35c6789f)) (.fork (leaf 0x1b22644b889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be3446788f)) (.fork (leaf 0xf21dc39837) (leaf 0x12c828))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x5702e)) (.fork (leaf 0x1d22a453889) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x19631c61883)) (.fork (leaf 0xda1ac3282d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1da3345686d)) (.fork (leaf 0x1be2844f81f) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ea35462855)) (.fork (leaf 0x19e2444788b) (leaf 0x1338b6))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xea1cc32863)) (.fork (leaf 0x1e22c4578a9) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(conC h 6 (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ee2dc59837)) (.fork (leaf 0xd619431823) (leaf 0xb4561234))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1a23346288d)) (.fork (leaf 0xf21d439855) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023fc70881)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1d61ec3686b) (leaf 0x123896))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1f63ac718cb)) (.fork (leaf 0x17a2744681d) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b635c69893)) (.fork (leaf 0x15a2744688b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x720dc1a833)) (.fork (leaf 0x1de2bc5382f) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1f62f45d89b)) (.fork (leaf 0xde1a433827) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e6394718a3)) (.fork (leaf 0x17627c4d893) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1de37c6784f)) (.fork (leaf 0x1f61ec3985b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x12222408809)) (.fork (leaf 0x1762bc558a3) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1ae324638c3)) (.fork (leaf 0xe21bc3382f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14227c4e891) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x11018f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1ee35c5b897)) (.fork (leaf 0x10e1b1) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x63e)) (leaf 0x17a2e45a895)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1a22c448889) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1a232462889)) (.fork (leaf 0x108a0f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1822844e899) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x17a2ec5689d)) (.fork (leaf 0xe21a433865) (leaf 0xca58d240))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ea39462865)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1e2344678cd)) (.fork (leaf 0x18622c41803) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe214427811) (leaf 0x13a2540e815)) (.fork (leaf 0x1622b44682d) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xda1a432845) (leaf 0xba56d236))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1de344678c7)) (.fork (leaf 0xea1942a835) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x87)) (.fork (leaf 0x1111a7) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe21b435865) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1be2844f89b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1b23544a855)) (.fork (leaf 0x10e18d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xea1cc2a853)) (.fork (leaf 0x1622bc56891) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(finish h)⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0xce19431843) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1aa2744c895) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1d633c6588b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1d21a432849) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de3ac7186b)) (.fork (leaf 0x17a2744a88d) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ae35469893)) (.fork (leaf 0x19623c45883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xee19c1b827)) (.fork (leaf 0x1de2bc5582f) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1722d44c839)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1762744d893) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1de33c6388f)) (.fork (leaf 0xfa1ec3585b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x11620c05803)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ca334648c5)) (.fork (leaf 0xe21bc35867) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x102145) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b235c63897)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1de33c5788f)) (.fork (leaf 0x1e22c456891) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ea2d452835)) (.fork (leaf 0x10c15f) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1c23646a899)) (.fork (leaf 0x13a2644a893) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d633c668cb)) (.fork (leaf 0xee1cc29833) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x14e29451883) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1161bd)) (.fork (leaf 0xf21a433849) (leaf 0xce595242))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f23a472869)) (.fork (leaf 0x1ba2844e895) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1c234466891)) (.fork (leaf 0x19224444809) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1422741081d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1722dc54839)) (.fork (leaf 0xda19422825) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0x1722844c889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1a233c4784f)) (.fork (leaf 0x1ee1dc39867) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x6b056)) (.fork (leaf 0x1d22c454889) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1c634c61883)) (.fork (leaf 0xe21b43284d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1be27c4d81f) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x15e27c4788b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x2023e440879)) (.fork (leaf 0x1e22c457891) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 90 [82, 122, 26] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(bitC h 29 1 4 (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xd619c31843) (leaf 0xb6565234))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1c23746689d)) (.fork (leaf 0x16e27c4c897) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ba3344684d)) (.fork (leaf 0xfa1d439835) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x2023e470881)) (.fork (leaf 0x1ca2b452825) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x10f1d3)) (.fork (leaf 0x15a2744888d) (leaf 0x107607262))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x20230440841)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f62ec5989b)) (.fork (leaf 0xee1bc33827) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea39471865)) (.fork (leaf 0x10f19b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021f43685d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762bc5582b) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ae33c63847)) (.fork (leaf 0x1de1bc35867) (leaf 0x12781e))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1822844f899) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x14224447889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1762d4598a3) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14b218ecb610aba0c1218acc27157d0c4e7c584971f190c467e885511fa50c3e4a18c1b128107367f081cd1fc5081e1038b56861b26344c78b6c861703f40d6430988da2f0c237430596c208c4182430792fe306c4be417382e62d72182c5430a5d02ee05d8b590c9e2d7a17fc52b16c102fe5ac8b5f0c9e02fa17ec1ad05aa23e44c240b1816218dc5ae42f588d211c4034849303550b1619382c482bf27dc0af89fc85e3066c24142d984022d5a16ac991131606b2169c5c31322251a168c55d0a4d0b3e2b08b1516b10b2e50382ca859b0ff41f1417382e6277c165ca0b03590b1e5ab8aa70f810b1619081a6858715742af88448583053c0a881aa857b2c3457e852e857726ac4d781a882e72d744ed817313bd0ae63a4855d16b10ac67ff900e83c7078c72642af83c6392a156c1e31c910a9e0f18e46853f078c7224137826e358a14ec1371ac10a5609b8d5e850f04dc6ae4285826e356a0cfc19f1aa909fe0cf8d5284f3067c6a84277833e353a138c19f1a99074e0e98d3684df074c69a426783a634ca132c1d31a61098e0e98d2e84c308546674255842a3332129c2151995094610a8cc8845f078465641f183e23272116c1f1193507d60fa8c8e843f07d464641d998fe087c0ec8c708457087c6364229969e1d32113cb4f0be508965a682fe817f2d3405f422387ea0f8a10ecb570f8e2fbc3e241f78e0a1c1c5b641ed828e2d4a0f1ce410002390a0efc84d109e214442981ad133e268c5b641d783fa2d5a0eac64d16bd074e69581bb1a59067e6a48d4b033b06743a5819f16b106760ce8b5683a334e45d38d3a826f355c0e38d58824f33fc0938d008017002c6888cff1a02074400581f9042a344409b8cbf199e33840058d1319ee33aa0e8ccd3173a335209bcd0119fe32d45c98cb68017088c09b821519a207e466181f7196607c465181d503a6075c0ef81e303a2002c806900b1865002e0058c4083a3074462741e383c631620efc1df18cd075e0eb8c7683a7074c64341d583da325209bc21503f207840f881f519ca339c6698cd5199e32fc6608cb5196e32bc64e8c8f026e07640ea8c6f18e231ac62f80bd18b904de63f8c7918f604dc10e422399f633aa10fc21f18b606bc62e421f83aa317a10ec6d916a5085666281c5198d07e60f081f7196107860fc821503c207640ea8c81190631ec6378c7118d6317c05c8c5c842b07d464841f983e2327a0fbc1f703ea07b464941f783e232820facc890006322a0f8cc97036232620f6c1d303c232120e9c1d703a631d20ebc1df03ae31920efc1e303be315a0f1c1e303da402c8048c3083db002c61f41e383a231320f0c1d303b231ca0e9c1d703a6318a0ebc1df03ae31520efc1df03c240248038c2e83c3002c61e41df83a2312a0ecc1d303aa31820e9c1d703a6314a0ebc1d703b2401c8028c2c83b3002c61d41d783a231220eac1d318a207540eb9003200230a20ebc00b186d07560e88c4483a7074c0ea9005200630aa0eac00b1871074e62381d1969a310a005cb49186900260048be30015073e0048be1001507360048bdf0015072e0048bdd001507260048bd30015001e0048bbf001500160028b7d000d071e0028b7b000d07160028b79000d000e0028b77000d00060008b75000506ee0008b73000506c60008b71000506be0008b6f000506b65a78b4b16d106ae5a68b4916cd06a65a58b4f16c9069e5a48b4d16c506960058b450011068e0058b3d001106860058b3b001106560058b39001106460058b3500110636597800a830b2c6c005417d9632002a0bcca6b001505de48a800682eb244c00341739222001a0b1c90f000d0586486800682bf242c003415d9212001a0adc8d7000504fe46880028277231c00541399186002a098c761000d04b63af800682531d7400341138eb2001a088c757000d043e3aa8006821b1d4c003410b8ea2001a083c7250005041638f800281ff198c00340fd8cc2001a07dc65f000d03e632e800681ef196c00340f58cb2001a079c651000d03c630d800281af185400140d58c1e001a069c60d000d03463058006819f182400340cd8c0e001a065c605000d03263018006818f180400340c58bfe001a060c5fd000d02f62d480028173169c00140b5800e168c00240b3800e168400240ab800e167c00240a5800e1674002409f800e166c002409d8006165400040998006164c00040978006164400040958006163c00040938006163400040918006162c000408f8b0a0022045c567001102262888008810f1094004408586220012041c30f00090206186800480ff0c2c002407d8612001203dc305000901e6168800080ef0b34000407585960002039c2c3001101c6160800880df06c40024069835a0012032c1a70009018e0d2800480bf068c002405982ea000202bc0d70009015606a80048087034c002404181a2001201fc0cd000900f60648004807303140024037812a000201ac08f000100ce045800480630214002402f81020012016c07f000900ae03e8004805300e4000402780660002012c02d0001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x7f612881fd07de08b410f822b0835143e0298b508a1729645af43dd909a2144429884f035a0f6c1ee445587f2115220bc1b10c46187204dc1b10142026a1c8c50b082e0e42285ca2707cd0d565b0854106a90d660dd83588613125418442d780020b8421782d68a0b293c52c8a5707360fa20a6c7d90436345c68a8703086e059c5a8402f96a600cc017814c8367071c24a81930412061c0d9450196c214aa0a3c1470295057e0af8b5e81b3071406c44ff8f822d5a27cc7c716ad13d62978b6089e3149c5b044ef8a622d82276c84716b113ae4218b5889d321145ac44e38f862d5a26fc7c516ad136e3ce8b54875b0eb45ae44d980022382268c0051231073e0e785808237046c5a844c5838a1992261c9e116b913064ff8b5e897f27e45af44bd94022d7a25dc9dd16b908a60ce82288973000416b44b793be2d720bdc1bb02f50ec61d88b5c876b0ed45ae4115822a2d4208fc11f16a1045e08b8b50823304645a8411d823a2d4201dc1af0075080e1018b56896b071c0d941cb8396145a0ffc1ff16ad07be0f78b5483d307a45aa408d800602320f2c1e516a907ae0f58b54896706ec393427384e62d62164c007059109d613a8b58895b1e645aa44a98f262d5224fc79b16a912763ca8b54893327f45af448193ee2d7a0a2c14516a5050e0a18b5288ff14a45b0447d8dda2d4a23dc1b10c3911763738b5284cf1bbc5a942538dd22d4a004c0090b0d07d624c849f16d5014e02985cb16a9038613380e11a3e348468b8d1519d62d440ab8cff1a0a33bc0fa8cd301ce3352070c25319fe11745a88ceb19de07d466980e119a911de78383791e11079e0f38b5481d303ac07481a688eb1fc4165446d9b361f4c6ce414982922d4a231c1af1242178c2d8441b883631f2129c2531a110c461888fd688bf0c447ea445d84a6342a1f7c3ef195107f60fe8cb888b72d744798a4513b511565ae840111e6278a1c3ceb3070e3ad2229cdeb10aa37b2220cf07141a3c2221fcdeb10b637b221bc7e1044206b400281aa886b389c1178e24885337e46fd8deb1bda377c5de8dd6884f3acc4c98eb4884b20fc5ac442387c22e5c1f5442196a2045c5ca8114883f066c245406d80da17a45a9441d930a122447f8b5e88270b541ee81ac840b08145ab41998332065c5ac88ad16ad0e4e1f38bc707c10dbe174854f08d10d964d682d185a22d82195cb51023e2e0408d42b78a0606e426642558ede1dd40d4422f845e0adc45a8b56845f22dc5a942158822104c5a981f98c961b9a0f0c32b16c1074e1de8a0d16b907463c287870351067e0d785b0826f1e043bc81a8824f0dbc1b283e08247247c564894a81db3acc1c98eb48017074420e8137033e07c46a381d304aa08bc00581e103f208546938d151a52334c675812319a6345465280ed16a1048e6568cc1024e33546698d171a2a32d465b81230d962d4a093cccf197a33346718cf7024e3432117c22f19ba33ac679425599d6095467b8d0f001634a220ec3df1ae107466c28d83083a35cc0e88d74883b07c46a1827f053a09be1ef8d6e83e309bc20e82531a1e07c412a8cf8883b34941298d0919fe34046918d1717423452129c1f119e633aa0fac1d919b107c60ec822f19bd0766129841d083e07c40fa841b03b1107e1f78caa883b07f465d441b88362d4c63c85e918f5106e63c806d18f5106671980071c69102673680051cdd0fee73d89231cf90d0e1a18b531e82105c7a143439e820d0c7a143f79f4e2b4c7d4431186223f4c2a28fd086230c445b043f19fde073c7f842619fee00247fc4255845e338c13081fd03f232fa117c25507e20fbc11743f183fa32f21f7cca516a202bc65343df9aca1e246b3429396be397c47f8e60840337ac1498dec83fb32d405d8cb680bf2d5c0fe805f04010f76476894a87b7290451d8b6c87b31514578853087af214442782d487ab05dc0d64161930e26040b085db03590f4e56c8ac5157d0f465658abe879f247c5648abe879b2d645a9863f0dd203ec42243cb9f1612747c640d596ae1f041e280d503590f264ec8b5c878b2d5c1c1810d0f810ece5ab88b90e920e0a1d7c52d16c10eae5a9867b074b22cc37343a394e229cc0d443a18f2e2d521cfc2c103560134090439d925a24bc0d4439b81be2d4a036c5eb00da2d5a1ccc42f08d60e5e249849503550e562258449034d0e461a18b52871f26744d381ac80df018c0378488871b276c5ae427d84fa06aa1c5c0ad022d0e165118a250359097e5ae81ad0c460b2c4f0425b84b62e2c12f4309830e0c221c1c7bd16ad0e0624a818708dd0dfe2468bad090d0df60d6837b800a0b02188cfd11fa60c4457f8b5c86f3287450b81ac86ef21845b6437593f62d7a1b9cda11b6d0dc66f582811bd90db631f884486d72fb4378414b82962d4a039c767110101c6038807304ad0d9e4f18b5c866310b4198435b94022fdc4ff420796ae081c5d682d886b31cbc39343579f76072c7de40f581e603d43794355886614c21a9c14d16a50d460d688ed13c5051e5a98b91028d07563b58abe817702ec0ea8b52869b3b5c77643158ed62b8c48f831483933d3c0e48f50868b3f741a2434b94ae2d7a1a4c84916b10d1e2198528839b07347f34345839a3f921a1ca5d16bd0cce216831c86631504298432b8a622ee429343278a8e)) (q (ReplayFast.packedGroup 6 0xb8c0d346139e62101c79945e99c9e23d472840ff8c86126407f84e8892312442f4461191e62a4a302c84d0c09183e0d6841311da18365f489488c1723cc091418d8c5206a209dc13b031a2db2058c0b1022d182668b8d1502ce05b40d544f3896606a2267c4f3099e1332303c3a3079d18164298b6c8c073bfc78a459b9e2a3ca2064c0ab013e032406a42fb80ce166a065c2fb0971030606580c104a517f62fe860185961262044c08916d517fe16a81ad11f2261a2fecb5f17ee190c25e45fb87f20f8a2fbc8ef128d033624e80cd093d17d65628acf16d917ce56a82d287432ffc1d045f19f063e4a2f7c4110845074e0e981aa8bdb3ec42868fb28bd716141f781cd0a5209bc1a282608bd3123c5b545e78192034c12945d791f623a453884d88bab21440d645d387ce2f241f145d19b92377a2e5c5cb183217422e7c5c30b9d17462ee8ae31305173e56885cd928a304c4a345cb8bba2b8c4c0430b8c8615745ac415f96be2d4c325849902be0c2c23e45c990a213a22e3c2d5035a23bc09145c58b7606a22e0c8510c8613a22dfcb5314ae16fa25ecb5f059606b447c84bc8b7f2d4c32585e508b916f656681f68b732d643a3884f09d916de098811109d90d4656488f3019f250c067894a82e72d740b982cb0c620d422dac2cb035a23b426145b38a8e11fa2d8c4d7056d16be5ae81ad059618c4261445b96ba2c2c22d45ad81c603940d345ab81c603942ca41ef8352169c0cf41e996aa07a45d281ee8b130b5442e85888b5308dc11a858a8b4f1dec3bb81a88b4b06f40d345a396ae2b743e884fe82bb25f44c0815d01a916863b8876d0351167e2dd819e886310c421781a68b3b01141c5444794f2111c5b0459782fe065c0bd446796a2038c2cb44178c72105a023c32301ca011a1c5cb5105360e2a1b7c18b09ce0ba41b78bd508cd166e02280e5036e00ea198c33116c108ee5b08547046e0eba11cc23b0472069a2cccb610a8608d423f459796a20a6c05081168b2b111422181a68b272d54273818b0b2307945d881e68b1f082410681aa83d702b41d6404f96aa013c10681ea808f011c0e1803a8b1b19dc23d4407880e29145ae458b866a0cdc0d34589861a215c16a458791f613622bdc29104ad15965a8811f171a0462295c0a902350a9e7b18f37054d149e7868f208a4b3b8477e45239dc23bda290ceb91d9d08b61168ea28a3f3a3475144199d1a3aa21fdc41907f5146e6f88e048a3337c4705451787ee376a28acdc51bb5144e6e28de087bf0f7c6db426384c6364a21acd791b2510261318d8c853f35e46c6429384ee1494787427784ee148c77c427784ee1484771427784ee147c768427784ee10d475d4277845a1024752422d852608b413b829f1cad0a4e1498e8e845b144c116851b1c39144e28885191c0d144621b85171be510de1fb85151bb90fde1fb85131b8d0fde1ef85111b710f7e14283df1b450a1613182851b1d098e13882631af50fc63ec821b086d0c0e58b874e857f2cb42fb40c3857e030a177c5650605087e2bd82ee83b30764682821f07ee3472138c1d904e20fc468343118a4e0c421abc3570a551616293852a8b073e1c7cc45819f123e5a2bfcf871f2d15f67b58f7a8ae33dac7bc456b9e5a0aba2b4cf051e35159e7818f1a8ac33c1478c455f9e063c622adced71ddd155e7578ec48aa33ac4762454b9d623b1a2a2c2951d31078e70881e28a7f384c0f145399bd237f2298cde71bf914be6f48dfe853b36fc6e8400b801636ba13fc00b1b59076613f81d919b509fe66b8cf084c33fa4130426f9fd23fb2070c0e11b2d08ae0708d94801703840058d9883e308ac6be40e18a5e09bc14e827f01c207c46a2452f84563602296c22b1afd09867f58260839b3f7c0e643119f9e0c42295cfcd0621117e7e5845e8a533f2422f43579f4a0d5a293cfa306ad106e7d0841a87df3e7c20d43439f3a0fba157cf3f055d0ab679e82ac83933cec0e483431e9107260e48f568a4b3bd4291cedf0a433b3428fceb7086b3a84204c2931d150a5672e8294850f396c14342799cb209e21fdce5504ed0a4e14f83fb0812394c1498e628813102473843fb87f639fa0f1ce2303c50996710826484a3387c12844199c3608b214fc51b053e106470c84351c51106620c8e368a37380c28ccdef0a2f376428acdc30a2736d4288cd9f07bf362c142c2631aed09c668d821e84c70fdc1ef828504e234f468c826287bf0f7c6b443f79a060fc666b8cec83fb31ac0fe42b198d207f2130c2b104c20fc47fa426184c23ff2158c2b107ee0fc47f943f784c23fea1abc3571f720fdc7d7435786ae3f0a20dc41b1f6e0fdc7d6441b86ae3f021f7c3ef1f6a0fdc7d543ef86ae3efa157c2af06863d32157c1c91eb50ab615683431e950ab60e48f58854f0a9c1a18f46854f07247aa4295852a0a9c1498e6a854f102473c429587f63a1a143c287052a0a4c7344295881239da143c3fb1d0909e613c82870526399a143c4091ce909e61fd8e8284ef09dc13c82931cc909e62048e7284ef0fec74041e383c609dc21a8e3084ef106471f4265855e099421a8e2e84cb106471e4251855a094421a8e2c84a3106471d422d854e08b421a8e2a845b106471c422b84560a540708d4104f108ae1ef8d6c843f087c143827704ca34fa10fc3df1ad5) (q (ReplayFast.packedGroup 6 0x17a414a8e9a8e1f0a1c74b4669850e3a52156cf2b0559158e5af8b150ac62d62286cae50a190a8e1518b5089b3005438740998132136206dcb5102a2036c08e454f865219a20f5cb5d0a9e07aa38bc42f0cd1175e49285d68da72004314858c8b2f06d42cb441f8aba107a06ec06101b9128e2dd86d287973e2c7c683cb094512de25b8b5c8d3b1a746ce44358a5a10d2295c52b16a105265a980b702911c564798ac912850e565b0839508fd0d6e1ad8b5e8e273ca415647118bca0e0a387c5950cc905765ab88ad02b91c2e4d68b608e0b1ccc259413796ae199c47d813689c71f3c2714439887210ec0d343ed88220fb2073c0e716a11bfe5a98149170e052a340c56b0ae1037606e81b70d011bf614286bb06e619046c343bf877e2d7c2208b5c84bb2d4c0a48b8906a500e601c803d04b91bee5a880a706551ae678881c98d723c940e446f995323e3202bcd9b04323672021c04100ae097201fc03f0086097232ec7cf0cb911d66cd8d9d0c9a11d237bc807100a06a237ac12d03590efe78383bf1e111bc6010801f0c122d42377c8af16a5166e77f859b05591bb64bb8e9c89b30e8c47584d88dd73acc5e58eb48a4f149c15346e98bca2602275c4e9180613aa356c6ad16a11b9e5ac8dd508a61b966ef8df484e32d44675827084fb09ec13e46e38a8e14ca2cecb5107f22d44072859c8dc32d842ae82310a011b7e5ac8671021e057a36dc9b3136e06a221fcdeb1bda10fc4328b6c8db3054c0aa81f5058110a66fd84291baa377a36bc6530c4e06b2251c4a316d51b4e3b4846281b7036c06e81a68da33ca47c182ad04eb1adc7ba414596aa06f413a414382862e540a246c9915e1092057c0af16a109d65aa84dd04e91b1e3448003035509d602881e680bb01740a5416996a205a414b811484e72d6413a8b9104e508165ab8203170e0812362c17f0d870a6c12c404d809a06aa32dc767093d05d62138ebc819f252c0678175035908865ab88ab0cb5086e6cd8d9d043608840d54487833a121a335c15302aa2daa32fcb550e762b2c24e434796c215041a3423b96c2197c11d83948cbf2d842a384ee84e30764138868719fd18662a1865e8c2719e43b885e10b3d10262a383ac84132d5c0c9820904050f7e56e898f0c3d07f60c78d8716a207f4675840916ae0dcc34783de83e3063c6c48b5716aa35d432081f11b2236922f6c5ed0c3117ae2f685ea862317b4188456b8c2615aa153c66b0c260a9a1a1c5ed0685072630981c88a5b063c29643fb8bd20fea13cc5e904f114460c786170a22382a143c5e9050d15162f485448457063c11546c1831e07c2131c617031e098a070c18f01c108b630b818f0bd208b228bc18f0c2e145a21bc18f0c2e10da13bc6170bd2063c13b46bf8c2e063c20446bd8c2e063c2888e048d77063c30b83de850b063c30b828484e3063c30b827083b3063c30b81d887ef063c30b83f71bc10a76005829c8b0b17b42c243578bda0d5a20dc5ed08350fbe2f683ee8afb19ac2be45718cd615c2156c61305590abe3098f2f055d1ae63358f668d6f19ac7b442eb91ea0bac5ae46b596a20544025811e8d6706ac1cb82e508d51ac61b88df88d5f132c7cd46ad823a2dfc08d44b78976304c25b46ab96a6037c0a4459396aa014414d85928d5337ac1488dec8d4f0c7c19281a68d4b3e2c3448f8c8d47185c0c7828506e60f7c2368d888d432d4408c8b8b023918e631c8b5e8d3f2d440288405071519662a78658870f0e1c7538e891d211a766cd86410fda2d5234dc91b124206a234cc3eb0ba60ca42d646978aee2c945b04693923e2afa13fc0ad16a1002e0c7827f0d2e361c34a869300151a5e115800a8d2b19046b9466b9eba111c7af45ed9f6617b4335461783fa2d422f4c5e90c2e2d72309c61316a11a4e0f880e08b6b16d45ae469189f61332347c46d1ae91a365aa804509ae1a2e0c581e68d132a8c55081ac8d0f345c0ab8d1481af035c05e81a88b8317045ac468596222c54277468396aa06a412a872d01991a06022803a8ceb031c06882528ce702f405c845c8ce311f4062845c8b932d6431f85c88cdf266c561894a826f2d5c57185e5026e0572336c4fd099919ae5718b568cd30b8c332466795c617944be4163928a058c4a1466585f212e2331c7010dfe2db227ccb570f961d1c27c45f785aa17dc0d6466196ae1f2c3a3821c8c1f0b54307460d8c1a252a1c4c3890355197e2ae85328cbb1f2c0d6465b8f9a13fa32cc0ad0c5d195e7c08f8e8cab366c10b8d9c8ca737ac42f8dec8ca33b9477d8f1086db2d6416a83d706d9076667581d88563014c08b41fd8562014c0fe464f9d223a9a326cd9b0fd23672018c11b0062045a320cd9b0422367207fcb5f01fe2d6231ec9910b95063e69d818f1a7118ee2438bc5091518e65058641093118de7b88f8085db2d7447a8b4905d918d66cd87e11b39137e6e08dc882532d5c5ac874709be04a41a4463396ae2d643a384ed0252137a317c18b04b118b62a185328c5726442e746279bd6218c6f643859e0e0e14784462589c2072a1c6c18b08dd043e274810f084903e61b380f9071914362868b568c430cbc19481a68c3f260460c89828c3b176c4c0431595a20c5230dcd9b0fb2367230ccf7d062615fc7c18f930bd5185e72782eb1ca117f62fe8b5e8c2b) (ReplayFast.packedGroup 6 0x144a28dc51706e2146a0f3c05303cd07c60f887968e3b1c743cb479b9d7e1e6a3cec2750f39206e74887fc901f203c6fa47df83920abc15346519e2a3a9c3898ebd055e1944153414d86e605346ce453b9a2e34543ef860889cb11c45d2846a839f139429d83ff054a073a40ccc091101205e5928b6090272bf45b0480f88a6375a0a6cd75029a2d52404c80907f5203600287268ca31e6c32881c88d8f1b1c5ac480b852a3e0a113c06d044d20261a2851a900335d45aa8b571b1219043ed41758f3605d23fecea70fd505c668b81711a291fde14483711be905361b98293029a366a3facf151dca1c4c77d82af0d720a9a3f8ce0d04c9129e7c584a71f191e4e21683970f251fbe6d287968fdb0fc46ce47eb9d7a1e6a3efc1c70e4d1f6e14f83728fb308d411b81a68fa7014c02889428f9b08dc31047cb98122afa257c4af1f1912c62b48f150d021c4c25847c786e6372a22fc8b30e210d161b9851486870d0c22f83448f8b3a4c75347c39df61f0675e879b1dc91efe14687bd800a1b5a144cdcb05111ee61288dcb1c120a266ea86e71bbe0a223d9cefb0d711ec670482508f5f0dcc6e58dde8be3150c0c584e7087211a2258c57f04ea17c42f544af895e12c40d547ad859617fc0d682d5183223b4268466196ae22b433045199f1614647c6473d8e7a2d5a0cfc20b035217840cf452191e62b2429047a98cee105a3d2c05908d11e8e5848b0516d91b4e0d486478c8e1b4a3d0cbf302e51ce61ff81ce8a431ce4549447d8a3e14821a3ca0b096d050e0a18b5285072d841a342779bd60a0c6f6418f96a6295c325847c8307063c13b8ef30882149a0bdc18302f51c665aa876b15961c6225ecb5f14ae12f23c2c50b14a2108a3c1c8f307911d866c3876116ad1de63bc87490e091d8635f87608b0f23ac2c3476186e61a3c14944ff8fb21f840d6428d9bd60a346f640d182fe05ea062c0c501a213fa2d9cb610b651bf60e281ac81d703ac29046b796ae17941d9461793062fb44c345ed98420f2229acb610a6a155427745e990a2213c3028997035914a62948344854f1e1414a85ec85271e0c3b086fc831f3b243b087830d6e0a9c2f48617031e0a4c79041fd8ec21e0c0fe46a38f061d84351479d8f0a17b22f5c7850bd5148676485208a231d843c185108ab73b242ad434d9d920d32131c76104c503ae3b0878301d5145e3b087830a2d10de3b08783086d09de76487830ec21adc13b46bf8ec21afa35ec7610f061af235dc7610f061aea142c761050907663b081d886e71e0c1b943f78f061d841fb429d8f060a72005c783001636fc6e941cd8f0a07321a2c78506891e6e7648ed28f331e0c6de47978f0636ea3cacec91da91e4e0c5854308e50dae1b5847c8f23295c2ed85fe8f1f0b5430f478d96c213bc5dd847e8bab0f8c5cd83ea80c3213c2ea404980920182154c18b0a8611a20a4c2a902b205223c5ca570ccd03a607483e08d130dc46ea4519894e071434442899bee370428a420785122daa019c51904a100b60168033040d1d4e47987528f13111c24146eb9d3a1baa3c2cfd90ac63f6a214cde508510a460ce85630c750a0e42a828316b10a36148828d03551e0e6d882331b651ac65ac8dd71bc61ac23c0cb610a8211fa119c80b04662d623b1c0930bc61d8a3aacb610eaa13c23bfc3fd0ed1169613a8f8283ab2b440ea41bf837e16923bac51b07f51dc6174854108e11dbe219854307191db620880df07c91da620880df07d11d963b08b531a021a1c1424763873a187a138c2710ec3334c0738cd48ebf372c6ef86c68ebb179452b89888eb719a475543478a8210cc1a38bbb09dd0e3626b838c8eb30fe406f83e68eaf249449481a88eab2f5c1d7475396ba28d41b347518f0a12ca3a7cb61087a1b8229fc2511bea3822243c397090d0ed60c0846880830eb402083b484a31adc12843fb8d6e0fea132c6b704c908b635b853e83c71adc0f140eb8d6e08b2030c0eb00c200ea3a6cb5100961592382ca730e091d2e0c4849508dd1d0e2208ef289bf37e4214845309bd129e25284a70355138e5ab85dd09c518ce5ac812917ee18ca3a0cd9b0fe2367237acb5f11f2281c1ad43c596ae179445983c48d8f0dc46fa4639894e1b1a2dfc0cd0dea127a1c4c5bf11722d4a076ceb31d6a03b41c444db89b62fa424f45b5815602d42da44bd8c7212f239fc88511222db239ec5dd0f9e13fa39bc00503591b1e25286c68b97029c090406580ca1232034c06908e10976323845c816f02dc12e438f9d660e3c75a40c98192172a39ac50905e11ade70b82a31c29038635b80e10e623642070c0e11b511cc66cd8d9d1b122ed46c347298aea17ea393c7030e1206b2392c64b0dbd1c8e47d85e103511c86325867089032d54444865e85e31574178442196c216ca107cb51080a0144210420b8cee19e40d440d9841e082c5b5404396be120461084be807f28c449183e2807300fc021803901b11c7e77f8f831e2a1c4c13a471d9aea10d45aa8da51b4e19046c3829e8e3707247888f1308823bcc291471996aa1f2c39b849e8afb23fc5af45399bd60a346f6452f8a7214bc6f58ded1bc6375c5de8dd48ae315dc5b0456b8ad615f2157c2af0af909e6157857084a3094413c422b845636a235bc0e11b5515f635b857c852b1adc7bb4287850e)))) (q (q (ReplayFast.packedGroup 6 0x195e5a98d010d0e1afa32ac8590b1111f6744847c8c030d5c2948887039910062008b508437366c6ce821b16aa11b45ab86550df116de3458b54886f2d5414d868c841f2d44056829b041d09466758b5116a6340434386bc806709c42968d910fde0a7c1b987991b8210dc1288689006502663ab8099035115ee29c880c8adf2d7c08786008a9b18144cd81de8a1f2b5443442ff8aba0bfa269c39705ee12320c4c189092a11aa12dc25b00711146269856f05421532210c18b0d850f362ba83cc80d301a4234440f85f21f62167c2cf16bd102e053857a82bf29440af42b996a20a6c3a242b584623752147c34d0abd09f63ec842080130ad4004415f8ce2057a098c131108e16da0e1c5ad07c5058e444873b093d04f62df81098c620982082c9a9160228243a940e9821e06b204dc13d0135032e3e784ac80e327144e5860c807700ec5928b6080772c9c01d40678fb2209a01dcb25086600ec5a98887065a0a3c332859901d100ee592843300762d42023cb590dee1b2201dc03b16be0cb4443828f03c20b3c2a185990f1a09f43258b5880772d4419688870b622b4401d87730a862d7c1968887079a108c0f0878d08fe142c1678b5904661b24457864b021e195c44784990cee19e443b88e7059606a408280cc80770cb4443828f0a0616640f0854316a21e3423f842316b208cc11b8b5f0a16102c20788af0d0a1b24325819d008613a42be80cb0b5a069c0e185d3035e019c023803b099a2aec58f8aab164210041ff82bb0a1e04240b182b90b9a12240eb81df08a201c4248427d88460b34285881f0b5900e613e80390355099e1338bfb04a51f0e2be80428df3084c0d546df810601ec24242ed83921f0c788421f843e0bb2145c28b04ad0a3e1478b2516c1195e28584110dbd130e7be83130cad05ce0b982cb09851b4e15d86d286031fe445788808387070c446428f8aea0c02145c28f051606aa180cb2706022d445a983cc8b2f08d42cb45ef8df23e2a1e6c32d0bdd0c061e68b50843f087c18046e5846622021e6c54308662c9c2ba8b5f164a07843c6847f059e08cc281832d111615d421985b1084610445ac850b16be192c02186c9115e043c175877315a2223c3728105112225cc47c83cd0359224606086750959223e24c8b5f0dbe043c07382cb0ba6170c2f3840112811b9615d82888073029c01c42b78546045a13dcdc90dca1ec20fcc4dd056d070645781f882f7070411a819702f502de5a9814f016d096e13d825a81d31044074488d8382069a12dc18904b5011e0338046911715d42198bc1099a070417085ad0599221e2bb8b2516c109966fa8264910b1454138880091071f4c1c5434f867e0d3c1f148338cd220ca43ecac9123e1f2a43dc1d114e621041d1486b84e221aa420cb53115e210205ec0f1017a0e8a43cc05107fa046243acb5119d61d92439cec10ab51fb677d87ec8a2f1af428b84530ee921b647982a890d710d43f7486991e6250a23ece9d084e11f2433c6270d5218e22f4c9950bd121961fe85d490c71f4c08f48618e920aea1f9c3f3081a0f9a076c0ed038a0e3a42ec3f309211ce647d878a8deb295c37a466586521992345c29b0d150a3636b8003051915362a68738829b2d4c67f814c86eb126460c83748bbb0b542ee484396b222b43fc884284bb2d5c5a985e514ae09741c483b30415216e322845c8dc708c437145a796160d1a12ec8b30eee169c105825c868f18c41a340f981fe2122067c0f9019e0d9a311ca0b0c4612da42bc0df07110ab678882ac87db037c1f6484f8e1e3aaa2eec5dd1305210e5ac8747109e210a424c2d50bfe177430f44f38b4e13ca423cbf706912116151884484c31fe40308820839b073413048458ff222b444047ed9e2a3c4438987ec818b03140d6484386922fdc2dc46e78dce1ec23ebcd170e4e34523eac7d50fae2db2420cb530c96295c339819e907f16cc5ed832690772f6c23f483794e2161a064c0c916ad20d60ec829e90673aac418cec10ec520be7788522905b0fd42ea481b90363b923fdc0df07c51d1602883fd022d1cae53988050e561d143a847f7855a0aba3f6c1c9054d1c6e292871a88b7047c08c8565015e116a3cccdc11b92144c3fb47979e023c52139c42d0a861b82127cb590aba08c4370824f04e51af66e084370eea1a2435e47958a8e1b82261cbf30985081e14c8490840337ac6f68201040d18e63f68d9a89ff3e2c31c8f8c850f366c27f8d9c845b08b414341e383c60a1a2a2c22d0a8909be0f18544839b0734137455b8f2a156a3bcc7951dd51d8e3ca8ee8845708ac3cc40e181c21e62132ce0f04c91d7e6d387968b0f26ac2c3461381221d8a04cc0950131136600884d88a9f10ac0dc84d70cd90ce64918338839f15b40e7451b8ff61de2217c42f0a9d0a264908612844b15f4112408d8ebe0a2202dc04b02a2083402d808c87f7146c1fd482b8d4e0b3212cc23701420962406cd171a2a2034304482987f2174a377c0df0dde2062364cb590c961b22413c54308fd0bce17984b883db0b040f64049864a0122412c8af0ce1203e0db81b5034d1af635e83fa8eff0c643bf4049836e0122257c4af1f1505260a48b528ebf203c3af45119de23bea128c51104a1208e2a187a1887211fa2dac7a10b6918be2a1862e903f032c021481d86e6) (ReplayFast.packedGroup 6 0x345c68a816f02e202cc3be88b3046619dc36586790d9e0c1c374898b05aa0f5c0e7853b0e8e212c3e48349022609a41b985630afa1e241bf850703e90dce27988fb16bd0d2e3a48046856b37e415a8de2865f104406f88a483fb09c414f40f581ea09c20aec64b025f295c37940f58e3a1ee409780f51a022d4434381fc81eb1c743dc88011aea04bc6c3829f06e618d43ce88971132226c2168233164e03d4491834b124608cc197815c86971f64194815c81eb18d43ce8897113203d20aec79d02ba295c5af415d915a1df438885e50dd2199c0ae83d70afa071431f82c3090d03d61198b5f0aee2d442ea84010c6a186c21180df082203d41a540fd8ada15cc5b540f587c2142c33c864b115a177c379877b0122024c183869b08c62d4447c861f05fa24dc2fd806101ea03f42d783c9058613ba1a5c5e506960c1c47d83770da62d745a885fa86ef1ddc1d94131931e263409883770b110f1e00780170fb104be1e3812f065e0ca43ec412f8e3a1ee44008d7516aa19041b98b5119d61d94216889b04622d644568887164a2c7c5908b5916be192c09743c7964e1094216889b0e3a1ee440082311aea2d54320837316a233ac3b283df114e2d6445683c716be192c5928b1f164204ba453c577084510965a885770ff50f7e5a88b2701be10442bb83e0825f247c5ac82331772078434282c3021e10943da83df0c3e1d144c6812e914b18841f048a396be23e448f897c913f247c424489d923e17fa44dcae303e21ee4400827084db158c136489984622d62363c6c70f61225e6e082311b9238045ac8dd51bbe1ec43df8df4912b162c21148939b221fba42dcb530416216c0d448918d4e223e1fe81c2911b38043f847b9846238043dc44b9864212e225dcb5d06ce291425d445d8c421172445c021004600742a085a090bb0ffc42e487b915e20623fecde31bf10c2e18584988fc73a7421387fc8fbb366c6ce87dd0fc62db2388cae30e211bf63a086fc84db067413686c88fd32c945b0415f96a622bc325815e85e72d64457864b021d04560b6811485b70b6c179421184221fa45aa413396ba02b42a381328d1b1a3478447118e222d5a437c2dd05e51b662b18b1109e912864d6867c89371b6424d84a10cd503161e280c487e336746cd8deb1bda09dc43783f08953301c254487996a6295c0e0486d8fb211240f042b187f20ac2287c5bb0a1d1bf632686fd043521665a985e514ae22e43258252908f2d643a488ad00c213b2420cb5f11f2010a1bac37516bd20fe23b800303a520ee2e085fe8a570fe40544309861214aa41bcad915be181206ec33701b913be2a98af309dd017e02f81aa858b1374162866c8c3b264430e482f946a21a2358cb610a8210b417f44bb897602bc08b41f9807607e45aa45eb9dca3c042b486810afe1ac42f5482781be1a821f6c1c9105e3c4a10fc575065a0fb203ac075043e0892411c92d106d0ebe5b0883b075d1686216852b83560e5c295419b833a066c212449d96aa168424e481f915a01ca3edc2eb10d91bbe01d8b548d77135c18440a996a20b0405481aa8cb30a6c32c466d837219b2032c27100c91a8e351829316a919f64138b60816702d405986870fae2d4a313c3710c4e2d620f7c1a90bbe07ba115c22b1b3603843608d751ae62ecc6ce449581ce19f2095c4950255033e1fe80ce8c3329c443d417382e62d72127c24f16c10a2e1188618824b0744145402f824a00ba019c6bb0065019e0338b608cab208c5b045dd814a1772290c0e70ddd065658585208263065432a4111822204c218dc87916a107060e08b5282f711140bd41f9863607e2193c32716c11e5641f8b608c47188c5ae4347868e2d722d3c5a716b91be63ca8b6089d713ac5ac4317862e1be2276cb59108e13b2082c10516b9099e1338b5285f70cbc17d427384e62d82332c4430cc9191e4d78646872310041c841d383a63c1a3cec01d0032086a3ccc023003e086a3c7c42d083d0f4642081a886771dac1e842ef85de0cea3b0cf6d0f391646029811687b316445aa42cf859e0f62099c13316b9071e0e384768ea72c045838b6c80cb1d8403242a596c21f642d94207891a2ebc244412b96a2124c160812b054a081a3a6c58b0e511abe21985b08b3f07440d487570416167a295c2e709c9074e78483bf03a50e965a985df0cf20e9216fcb5d05d207aa099c2df075904be32a837682571d342958396805f053c0978135026604ac01744c99f36132435785fa8e8b2b8c3c745b78c8612fa235c5e315c60c1a164c2e308d50aae5ae8547075905661558159059107965aa829b031616dc5d881e483ff2ec40ff445d87f21da20abc45d02ae1bca37cc2f905ad1b0e17b87348d633e4c7c182750e260b662888f1680cb361c5ab8b551ae611b43ed405f80ca120a017c05f05b200bc0d5468d9426286c5b644f1859e2c4427844d389a606aa345c1ab05ca0bd2019c0330f611536354821a874f0e9c06d454996ae163c0d58193040902a605486ac89bf028c35642ff85fe2d820efc54d1332077a0b2cb510152100c0b2811487ef37243588de509bd0a2e1ce819e811b1524145403384e214b46c887ef1b960fdc046803287db0fe41f6468996c2150c216847e819f29141fc80ce831b1ccc0c645878d36161a338c0a10841103620a840d01b1)) (q (ReplayFast.packedGroup 6 0x6e41ce42bd857a190c16141ff80da14343dd81fe8edb2d546b9864d0ed92296036819d0f6a080a40ec81d1001117e22f8ee49137364438748038466200c3c048258c0a13b23d5cdd7104a2d6232dcb550f56196a357c32d0aea1aba44cc8f909a121b676e883090d7005c00a86a7105921a63f5869a90bf16b441442ff85fe1f323f3c7e708ed00262ac84150011010617485410081216e5ae84050146209a1c3c84f070d212e74887628da70f7c33e45e18bc21b4a412c7c71049211e3e3881c8fcf1f9c0b747638ce21d8a2f5cedd0bd5206e29f881a876b10ec1da482796ba0ba42a083ac886f2d540d381bf086d1fde5af8ef108823bec78a8f110fed1a8e5ac8dd706e22022141c5750505096e2a1825a870f20c41c386a2904b377c400c3710a7d1ffe6e0871089f715642aa8b6a829b13ec0a647e188823bcc77d4409815a1022195cb510656047c08d805310d11f6e378821a8f9b16bc6e083f68ccf3a4433347b996c20f842cc87cd0cf91ec62a0878c8f3b2d843ec87948f372d842168b55111203342df863104c22d642ba8b610aba07823c4c0af0235162e2c5854e83d707ac5ae46618ece19821f2c40107c9106674984188553135c1544485890a2f6c2444721915e1c823c1c32310c91dee70087f089bb3e2c54f8f8c873b13741ce477990e61d842ad477783b209a46ba476d906a0d12362cd870d891d8e41886a30ec31bac753475f886a1dd239ecb5107f20e2a39ac96912ba252a0ecc1d90fde1d7c39881fc8e3b2d7c32586f287030e0434541ff83fe2d5a158c0ad05611c4640e853f0ca60dc436541eb87f207aa387c7ef0d2a068226dc3450d2a10d2109c58f0356084c26d461195aa18420b1c16316a9118e2ae823108c51bce5af8a5700851bbe0fe83448bd317a403046cf91e628d44a546cb9baa0d12132cddf04c9161e2c381a8834306843f7875f0e6220d2362c5b11b221d7c1348d75106912765aa8d7308da21aa19ec2710f8e35d4236849d1ae5081e14e820683c71454296852f0b5e078a155c3fd16ba02b4111833d0555098e2d882628d473b0c3b1469b9d861de22adcec30ab51a36760877881eb1c3c07a46718e1e3ab2334c66901e9199e3348eac8ca737dc3d8422b84563732322c22b1b9d002e115800a81c303846e6452d81c2373a28ac0e10015144e3518512886b1a8c28a42718d46372a0ecc27108690696138852c8343076421a415f82be2d7a0c8c1a103220694186891d0c1912d600a84b4838f071c5b043d98a160f622eec86d16c1131e3ff884683df082c0f74383898e2d720dec38316ad03460de80d0830f065c0c3410182022d82145c42d0515163604f85dc86d70dac5a944ad8c8612b203dc645100e163203ac07b00e904460888b588c5b0c8c2ba82cc840f14bc10345f191f6216a0f1c7f103c5081e10381e28bbf2b8c1e745cb8e222d5a2d8c1d90a5916be5ac8dd508a61ff22cdcb531a021a1c1314597842a2d7a269c22b1b82002c6e6852e87af0f5c5aa442b8042008c00e856309a50536215814c8b1310bc2d6456d95360f6a2a8cd170e1a34522a5cf6d0ac21a042cd876089b7136c5aa411b96a2101c08d451f87fa0c8c1f244f58b621bba279c0ad0a8e08d436244ef86460b3207bc015001a1f6433840f381e603dc27444e3810611a226fc2310c5913365a9820b1049131e5858782898b2ff444044b596a216b426f44ad8c62214450584c48953209c5a844a59f163e3455084a51b3636743ce86fd0a322d543f0849d8c822d5a243c4c7066e0cd42bc8b2500cd0bfe5b08543085a08c417f44638a8e15d421e853288bf1fac3cd86eb0a3d113e3ba844b8f3a1d043df42df96ba101416f437396ba0dcc3ec442585f21cd2050cb5101420ae21efc2370fb20b842f843d98c9612fa1ebc4a909590ece1bc8b5e873b0c8c2ba84cc81a3112c06843838e7a300c271437796aa02540488ad50b761272140c85f05022d620ffc1ff03ad0c9e5b0855d110e08c4193419989ae06621b9c40502650496092839d0e710bde0a8804b02410b46175894282bb179445c815c825f1794097429f87fa0c643b64293829e172a134cb571b0e11b4449420787ee1fc20fac0ad024107ce22f8b5683d310042e941c784720b420ccc4330fb501960328514830f06740cc838282e3071c0e9416f8d1a3c1a0a6c2f70926081a089c4450b2d040e1fc81c28203150c21684f481eb152c2a886eb1d5503be6ba80f516a633fc0ec871d0f722d440b7889901ea33fc0ec871d0f7220045a88d7516aa33ac0a6829f1b0e044c17d8113078e1f6400a862101ea33fc0ec871d0fb203bc07a8cff03b21c743dc8b511aea2d5467582931a2a040408140ef9aea2d543dc8b5119d60a4c0898d15164e15dc2e980ef020505be6e082311b9238045ac8dd51bbe1ec46fa86530a7220343518cea820703d467f81d90e3a1ee4400877d16aa2d440818845022635d4675814d053e361c149816f09b1040e08980f519fe07646ba871d0f7220045aa8b5119d6053414f8d87052634545a980e70cf60bec3ec832902e20404081816f09b105c62bb85d282df1bc45aa82dd0c12163c0c381e907b207cc22782430969044e07a8cff03b21c743dc880116a635d45aa842d16a233ac0a6829f1b0e0a4c089838916bd044e48f8ae30bca) (q (ReplayFast.packedGroup 6 0x2d741fe80ad104d065652b8984822305842198111046213f43c7855d08ae14ca0c0ca0b0c620e0c0f4413d87f217ec1f580e7042904465ac8579164e044409e8b53032a2d7401d818116a906561fc88af065a2d7c2fd83eb01ce05bc10a413d865a15e406f841107c10446593857916b204f40888b25027a2d7c5ac857902de21e40738b2716c21ca419b83350f390446302816f02220ff4191857901ce0f8a088cb25123e2d8421e8b5d16b22d4c45785790ff22d7c564861102222ae40ca461196a62d644578b5d0ff217242b181e081a7034c30845c996b22d4c3258a570b920db417e861181821732302cb5f10f205ba243cb5316b221e433b80e714ae192c13388af0ff217241b682fd130a030438488fb033e1ab40dd80a30e9904f60b08579027a121c2a745f988823b6c1a684950ac23a2474887e3058904f621e857916b22d7c5aa88890e762b5455d8abd164a2acc55c865f02de033430f898b0bf22c2c09e86108bf3037c03f8b5c8bdf3a443f182c4821302d4084407f80fe16ca2f5cb590ff220920b2cceb0a2e05922f0c16f05f911ce58785c087eb165421281a683031abc0b0404f9dba3f1c7728f0105b215a438987df16b222bc5af864b0ff22d841988ef10ac60b0c77d82f310aa3c440d9883e806b0c7c5ae8b5509ce0ba41fa8b6116aa15042168781104e010401a86a7101e0604027847284cb2d646ea845304c916265b0842d0da514ae3e384290fe2137413986e689bb109c74e875b10e63df41898f6d1f8e3a443f183490bd61104778854a84972d843d841f78bde13740fb824a892b3a2474e84271065122e675847d0eea2d4c3438d010cae136a203ce910fc510163af847c873b375440440b98c9a1d0405c43498d1a1d8434d43038042007c00c8b5101be14aa15fc7d50f9108a62a182290d150aae435879c82f33a7442781788503377c13881dd0f8d05d67498ea702e908a62a1874a81d7109c075404f809e0e5a113cded050237aa107c09f014a0e3a0f3cb550c8235d46758b51006603d41a6854b1096164c7444037806e05820e5cb5d05961eea0bcc427106105be01b8161964a2d82099ce91041e3a2205cc737043500de453823102c204cc5a8803716aa1dcc240805301722b2c444873b093e0334453823316b222bc59381db10522d7458588f316be10b43258647164a0e8c308812d05960934123811708020f240f08815058505865a88b5302662c9c592841101be10b43dc4133914e08c40998b5f16a22d6401b8b5511122c9c0ed88a70ee6120405c816f16aa22240ed8acb0ee61cec0668b0b164a05841d186110f3618b40bb860b080e16a41f1416f96ba16a42fd416196161cec44481b104c208d43a6413396be2d445ac803716aa222459381db034a35cc0ec852d0b5e229c4468e9d0e762b2c3b984810172127c06682331f362c947e38133123e109c58f8b211de205840e583a307a605bc11986dd10f505be67f81e716b2380443d85e102f104ce01b8b550ee62b2c5928fc71f362d7c5a88b5911122c9c0ed81a51ae6076429685af114e223474e848101721cec32d80cd04662d4c68082270d0e247c21385f9057e3bc4181867f02662c7c590816f16a22d6401b8b551112076c4538d7303b2069429685af111a1dcc565873b093e196c0668233012e19241558b59114221343f2822885571f9c700817882df0e8c24a83d316b238044408179114205ba0f3c4770fca05ba0b0c91f16b22d543b9848101721cec5858647073a10b41d186070e0a1cac308819d092e05820e5c889046619dc43d417999d606940ec852d0b5e1454297822d0aae3b741a682711e3a1b9c42788311dfe15a43288b511d220aac744413396a22d5444481db0ee61204565873b019a2c2c099807f04c104ce5aa873b161610b43b984810172222411983a30c0e12542c386110a1a25bc4ba8705092e06742458563008620e4372407f848e0ac2036c52d056a223201bc07f114e00dc5dd8b5d164a0cc201bcb5116b20d240ed88890546229c1198b250b5600dc0e588af0266247c56485db00fe2d745af81cf0a820cc429a81790d0a1564284842f0b120bcc2e0880f00b217dc03681e68693229c5938b5f00fe2d740e5813316a220a4592817996b2192c457891f17da176c119842d0a820cc434282c305e60ae42e085c712de2b6456f84bf02f22c7c302413380fe04ca125cf8b1f1a17bc3528a9f0cc5072e03f8b5116ba2c9c5a983f90baa2c945a88b5d07f210242ce80770f3901fe453823116162d7c60488a704662d64564891f11e601fc1ce873314e61cac382842d1526067424b81610d26121c2a7416196b214344bd848b0ac6058203fcb51164e2d4c06f88a71592247c1f98b25049a092c121824717721ad4195814f02a610b40e7853503660e5c0f081ab0ab213ec06c84f709c2072c03f8472858b3bc43b18ee51dfe1fdc3f6422984520d2215cc2f31075083621e82c484131c845a941dd8f322032099cb5d16a2101408980ad02662d442d682b883b71fe42904165841e11f2036c7f900da22bc17986c90b821ed445281ad041208340ed80d903ba059220bc20b082d059600281650355098631487bb140e0982453cb250d1105863fc88af0e3a2fb42e4836d12de05823ddc629135e12da2f0c6cd1a2d0e7641185e08373) (ReplayFast.packedGroup 6 0x2c947e3869716be00d422081611f360994116808901ea02941fe85f8814b190467581a50b361fbc32b87c70a5a10a4132808902f21454297822d01ea0d342b08f1d014a2d4c028811308ce0212052ce890bdd022632087c71c021b9a042c6a70ff501e6592832716be1a5c01b8b5300f20584162891f15c62c9c3ac841507e62c8458f8085088e001a042c1111812177a03cc697164a058403c855d066101e667581a5019a19042cd87ef0a5a362432b87c7085214542978e010fe208b434b803702222c9c5a98ef116be05843ac841507e617ec48f83f90d0e340478e8b251f8e3a7401a84411f363754373840701ea213c09983490ef2158477f8f150e260abc15381c91e223bec773807900960e2a03cc08500f2059427b81cf085a0cc429a8d7509f619ac56580ad05320caa042c0a9085a1e0412181b280f303345a98303003a1a5c01b8b2702c21d6420a83f9164a073c2a0842d072e0b9c29a840d015a1ab41db866b010a1892020c30307f2163c1608163096a069a01acb27006a111c5378b5d00821a5c125404196b201040b08577006d013e1b4835f07d1010601a8a6f088e2d7434b808916ba0fe45af869707ce142c01a8ab7155a013c5908b1f00f2362402083f316be142c0208415006a29bc223816116ba092c003407996ba1a5c01a8a6f088e092c5af8079115e013c5ae83f90d2e0f9c2858035156e2ab430e87f914de0ae42b183308113092c5ac4007915a1fe45af88431092214432185c109da0b0c5878685033a1ed429e8537060e187c2be830d06fe120c003808880f32d7434b803514de111c1258d010b6203343208d910fde14b42d7800b0a5e2d7434b8b531de2013c5af81110bf600d455b8aad14de3b747cd8ceb02de195c3bd861f0f8e08b44c9899100b605c47008610806b013c01a406388861092027c0cd05f62d7c0b08b5d07f21a5c59281c70ba62d640ed887102de04f4194879c806b05842bb803480832d4c32588af0a360e943c585e50be100d601a8161164a15741988b5c806b0104088887d15c614345ac8035006f00dc5af403596be04440b08b5d0a822c941d780ef1dba35d436081f10a5a16bc44681790a2a14bc11680f5069a3c740668f9b0bf600d47448e910fc6013c7788b5d0a8235d4360851503e214b429783f91dba3e6c7e383af006a03bc4468e89045a03d40bc8e91069a3bfc3f185691dca0b6477d8713055e0a9c0e48f111e0e3c241df83bd018e0294001883f072e15240d98063090a06dc03c822505de0ce2027c04f16a5031e0b8804b02a20a6c0fa403781be039c43c803680832c940b08b5d00821574198407f96a6192c133404196ba0fe45af811102c222245ac87f90a420f9c2858773079e143448f85df16422c7c5928acb0e7615042168685025a05842168b5d07f222245ac87f90a420f9c28585fb123e1dcc565873b151e01fc00182d31322170c2ff80410f3e065c1cb80c7083901fe5ac8b5f02c22d742a0842d0d0a0fe444487f90a420f9c285891f02ee2a3c5818b2516ba2d7c0b0842d0a6a2d642a08685019a073c44487f90a4217ec1fc83e7123e1dcc565840d02c617fc03f813882ef2d4c45782f30b821782096c0ad07060eb41758a9300fe0b4c5ac873b0f3e251c09c812d129e0b540c285b682731cec3cf8947061a04e43f285c10bed058e0da8197040903360b08577164a03340b0842d06390336593850f16b212fc0b18b5f16aa2224565873b0ee6033458581090ff214842e981e907fa0ddc479826107462a4c2df81770c1a247a287c16116ba15dc25fc16102c612fc5ac81c7964a2c9c41480e50b5610940e344bf82c62d5444487f90a422c9c414416382c610b40b0416382c62c94139448188020ff428742c58a16293c3ac416396b21a5c25f816316be191c5aa888915961cec3b980cd16160424411816f06f6167a0b1cb5511122b2c39d8773019a12fc5ac8b0b02122c8458f86970ff2058c5af816f058a362457188ad0f4e1f4432e84ed0bd623e42f48a4b12fd0dee52b8a730e5606b447888f9152605dc0ca8c1f12fd0b166b986c11a02068429685af1baa14545ac84530a621a5c5af811116a633ac3bd822d0d0e09c425f85791db62d5456588890e761dcc0668163163e2c843028b271e3a2c947e38f9b1c021b9c07a8179069a1584162811116b2114c6b986c11a02068429685af1baa2d4c675877b0a2a14c4116868704e2380437380f5069a05e42b08b5511122b2c39d8773019a2c2c08487f90a422c947e38e9d0902014c7cd83fd1de23bfc78a8713055e0a9c0e48f111df63b940ba85170f3219340d6837b0d410b167448e910fc60b122bcc69716aa22243fc8521164a1dcc03f8480897f2c9c5908b1f0d2e2d544448b590ff21484565873b0ee603345af816116ba0fe448f83e70a1615e42b186290c9622bc16180610bd223e430b84bf141e20da314cd730d8234040d0852d0b5e375428a8b5908a614c434b8b5f02222d4c675877b045a1a1c1388b5d1de22c9c5aa88890ff214842fd8edd15961cec3b980cd02c62c7c5908605164a3e6c70086119e3a3f1c37380f502f2101c1a68eff0ac21fd2302c4770fca1f9a203c6051d12101a302cb53064a0aaa2ffc31f10b622422bcc697164a0cc2088c1110aea0582299c61d0bfd0fae52b83068707))))) (q (q (q (ReplayFast.packedGroup 6 0x2d6432588af0ff2158c16182f30b821bcc420884d10a623ec0d685db018219d426682530e5a2c8438385f50f3d00be48f802f035901a60038b5916aa15dc020842d16be295c444864b115e1fe43238ad105122c940f085630586010c420809900c1016619282aa800f001c2ae8b25085a1a5c182402f85aa173a003c42d0d2e2c945a980df000e10443dc400780b23804017864116a61a5c01a842d000e3b6c592804116be01a47cd84d701ba19b419a806680d3375468085b10a2a2d6422985311d1209bc2138e9d0aae0d347e384411e3a1a24778854b092a01b43f7859b19d50166700802f16a61a5c01a8b2510ca0c942c4402f885a1a5c5928b5301be00bc20887b8805f2d7c01a804108821a5c5928d011ae606842d8852d0b5e1fc45a980071db6078c0178e890cd20d3424a83131efa3db478e85610d0215fc7e386871de23bfc78a871304ea3e0c7c986010836130c7b881c91e223bec77287e31d221b9c1388cea805f10b4432831f064a019a003ce011a0216c434b80350a822c7c5908b5301be20a41fc803f07e61d642858415085a001c6c48d910e1e109c74e804116be078c2ab805911162d4c34b8035164a190468085b11b123644387852d16be105406f83f307f21a1c78e836f1d1233ac09586bf09ca14ac1d48f9b09921ab427e802e80b31a5c2a08b59085a2c941d78b5301be20a42fd84531a0216c43438d73034201b402c80690b523e6a003cb5915c6001a034ce891d3a109c2d881a103c6155c78e84dd0dce09c4675405987f2037c174834f068211c403484690926016416086a701460472037c06f0365018e30e82b880831a5c5928b5d00f210b402082fb085e019a020c69716ba00d4592842d04960cc42b18b5f10060104179807916b222bc32582c310aa06cc41f888b0c12170413684531baa33ac0d285150a6215041d780631d12190477883131efa3f1c60483f91dba3c747b6891f010a33fc13187ef0a5a0bfc0368545092a19a477f834d09623e6c5598791090d02165af8a5716b222bc2e082f307f2037c3ac81410152000c15c81ff05f9018e2168b5d0a82139c17480630ee20ed423c82d7111d010634b8b5d006a2c94216824b16b2114c6ea8ceb034a145429880791116190419885590a820ebc5908b1f07f23b7478e8b5f16a634042cd80df0baa0fcc3ac891f0fde20a404280630256142c29682ff00da35d474484e50a8a12543348ad105d60b8c1a682d301123e6c55986bb09fa0cdc003804081130b8c7788fc70a960f1c3ec8f0702e201141d34079806a1a5c2168b2516ba15041d7824b16b2200c5aa88890a4217ec0318e8901122d4c457833116be192c161856305e633fc67583f907ce142c4148d73163e380443d80791a2e15443eb86cd026502265928b5d1ae61a5c216824b16b2200c5aa88890a4220a4198856316be022417988af0b820fe41f3850b007e0db440c8b5505122b4444486770dba065417e809991f61a0a044cceb1a0202165ae8035085a1a1c2a083af105217ec0318e891c0201e65ae86c103b214b417f842d04962d642298dd50a2a14c42a083af00da08b474e84270aae09c478e8b5f0dce13742d48f9a80c72d742a082e9067e1e942ff403784c61fba01ac1610aee2c940b08037006a033417d8063047215743aa403582c215dc0638b9716be2d64058864b00f200d45938647010a1fe44798ac9006e1424585816102de029404c89290eae0e8c39987511526067404483e1092e142c3e1848481332c9c5cb83f9030210045ac864b115e191c3fc88f315922c2c38a83511296026461089ab07c20f2428582150ce6035c05e818d0e560f54549409996b2192c45788f31592033c17988f31592115406789e913da1cac3398098818f05842bb8b27010a0f8c0428b5f006e02c45938b59115e05bc0738215084502c60b08b530aee029601b8085164e10442114089885a0a4422b8684810b1a5c0668161006e0bec1948b250fb2150c1d7407982c21a5c14580370d2e2c9c0b7831916be0a7c5a98b59115e01e40738215084501e601b8697164e0c641664037806e2d645928272806f1a5c0b78c09006a2d7c4118b0b006e01e432388af0c96295c042851b024a082c029884502ae159408f8119015e100447985ed08b502160428b2504e502160d28515019a19046c48d910fde14b42978b5f00f200d434b816f1d3a16bc0428b5f14ae192c45786470d2e00dc0b78c0910462c2c066891f014a2b2404483f90d2e2c9c1f38135015a1ab2044c1c107a201fc43b873301a6031a042c08916be01e452b8697006e1fe40b78b1f006a208c58580cd07fa014405880cd0d2e00dc593808502c102c60e0807f10ee082c399872b05361a8405887270e1a04cc41040899d12109c2a28557027235d40fe87c704ca044401a8b271e3a2c947e3869716be03347cd80890bf104e648f88f31592191c4118b0b11121cec2cf82d3018d04ce41b88a2825b0d342b0408587fa0212063c10906f5029634b80370d3e033203ccb250d2e058403c855d085a078203cc0a51b1222b403c87f90d2e05bc0888c09006a2c2c5af8843123e1d142ef863d039617042d383a313e627d423540858226028404240a5814a2c9413940a599d6069406686410b361fbc29686570f8e10a403c8edb0a2a14bc0888b271e3a) (ReplayFast.packedGroup 6 0x1d9468081a300660d360038d8681ef150c07b42a996ba0fe404440838ede020c15442c5886619f2063c5a5018d0a6623e82c480c301843758830818f031c31b829886932d5c571882304b90d0e063829985320d0a051cb0b01450d0e05881cd910e07320eec0071b0e35d467f88350d8a2d5c7008dd703b9077e0ef83dc85832d7416581ad096e0014160878886830d7c1b18488867f2d5c5718b530e72097209cc50b149e147a095cedb0fe208b4095828f02f2180c1a2877502660c4c09c433d96ba18c450583c881471cec44480a2857b2d744798ad50b9a0b4c02982cb09750a1e5ae8851057a0d1a121c61b050d04f6273815104860b0206ecedb1096193c76d8b5d0c06037409e838481972d542e187cf0742032a19cc83505fd032e0658b5486672d6431c84730fb907760ee86c6863b34043628d8716ae195c020868f0f5d07760ee861b0f5d032e2e180ca850f18d42da828685573db41c7831305550c663628d8716ae2d546b9846d106a1eba084c7970fc2042218ac47d04c1019667f8d73106a1db4032428186f20f620eeccff03420a045a9406599fe2d4c1a281dd00c90b9e74e884f05cd0c4629f844b05fd002e183800a861b08ac00543098c8a002a183c1610c890bfe42388010d96194a142c71310160a12141c60303e2110414142ef9bae2d641b880d885d31bf407542e7884e09c209cc7131df60abc35c857f101604e213dc27b0c9d0b4674e8253084e0b4213ec41908bd0996226846508fd05d6132874304f904ce74e817482233db40888133019a0734058831305290a9e57183c4853f1d6c327886902020a7c3408edd0afe1104153429f8f820b640f8829e858b109c1304285855e0b12141cedd0f8106462c1829103220a0c0e6828506263e3a0d9c3a303650a667c7829885b33bc413e42d784e61f320d9c6f703650b4614782c2853f1a042bf829e855720c415542c58b0604e2161c28b1062180c38982af0f8a1f0477d86b91016160c06682c303990ae65ab8d8905710b0e058831305290ae632086bc834737040d18068855715fc153c603053f033438981cd0b4a0a540584161834a05840cb429d8d8a16c444d41919f2a064214ccf950835031e7c980c6852b3e4c0c842919ee63e02145ce930ce10a167cd8342819b3e6c06642839f360c42080c873020109f62ad810084eb0d34080427190e6157a133c8730ac109962ad856084c71f1c21442618fd63b9a107c59116a1058e0b1820e834709840d1420584c208120c2c18516c1019626d80648013141c0044261806e0cf2129c22d02550936103812a849726a41f041599efa3dcc7c08f95098605620fcc43d03f106ce0d981a884870b943c94037806e065a11cc58d0c1d089648f898f15b2187a107c309072e2b4c16884e4840b1ffc320806883671d241ac409f89fe027c0d940418082377a0ffcb590c86214427541f58a4a0fb20f8c5110211079e6e08d731baa10d45ac8b55089e1af20f1c32d0d21012602483de83b71384234846f010612ac0d540699b8235cc0ec8dc916aa01a4142853f0d523704388853f0c4e02e202bcdc10342372414280690e2214fc02b820083a31b5c29f41c9846608c436441c786662d820e0c831084d06de6c38b5716aa35cc23686ee82eb05d477241b596ae2b8c3b581bc80b3016441641b39b82129435283450c4e1dd20d1c1a303662074347806881d73a7407541b39002068e6ea8ddf16b214fc4338710832f06943bb419594ae14ca09ccf9b0271013635086fb009905860b081d883233e6c1f7418d87fa174a0c2c5410f41056620d815883030d143ed84da82ef247c3154159818e05620b5c4a702d60f2a0b7c3b907762daa0b2cae3113d058e2738380800f2c9c00341618d2a224a0acc0b1039904f677d820f0f8100de0d08695006d04e60668f93039a0fbc05841338626047a088cf71022104ae74e84270aad049614a8580823f09d42c0411184ea3e12084cf011e2d040677f856681bb3bfc78b40d98a2a14c206bc29d0a61034628a852e8017002c29740cf853a14ba066cfc70b09031e7e3835681633f1c29440a9862a15c2052c4010d2e28a41f340a3813e042204cc27d16c100262b98008811310245ae40858346064203cc66116ad01b61418b6080d301042894063846a034201fc697007d01861c38178808307641384007800e2c945b04007800e2c94139403595c61d72003c577000e2d643fc80350a422c940448b5f16b2192c45787f910220b0a01ac085164a3f1c5ac84531baa069428a85310ab200d403481cf0aaa018c0038b5f0ff2158c179864b115e0b0c42a81b3101a1704364826d10523b6c3578f9b0a123bc40368e890082191c2208f1d14ae247c3798841005e15f447d80611aea12140e8800303b2124c0d5852d00f216bc67f83d10a8a38043a487f11b12079a042cb25085a0782031c09900da247c5af800714ae01a40e78b590c9622bc3fc80410ac609b42aa855905860bcc021884100c6214c42a857d00c2143456f8ad912de06cc2428003092606ac042807881332c94044c42d03c1021648f8a5716b2192c2e485bd04a501e61f980d909220a640ac406d8b2601a402883fd16be001c5ac8041111215dc59281db00da2c942bb8069006a01242c4406d80da0a6c080824d022d01b63b9888914ae)) (q (ReplayFast.packedGroup 6 0x36240b2407382e2036a02ac541085a100c5ac8b5f123e001c5ab83ed067d00b601687e8807f03b441f82ec805b00b45ac832716b900b65938b5d16a2221c1a18b55005a22b402a8233007e01cc1548235013207ac2d6409984fe0fe42fd82b700ee00943ec4055910e10545ae403f964e2d745a883f9110e00b41a18b5501ce21dc41485fb007e0f9c38c850b15c60cec2168a7114e6082c5a98b5f015a151c154805903c20ec41758077013217cc1d9889d035e066c07883a2805b2d745a88b2707f2061444383e316ae001c15480770686112c01283e7015a151c1d880811c0236246b9802d0d4211c402a813504360942016cb27030a2d445ae888710523a747008b57000e36241a18d730d8237042378dd501020db43f88b5508d233ac0fe81d90ba20c444278edd02f20aa41fc83e300ee115412983e7007e0bac056854707623c740328f7d082a112c1928029004a3a242f986a1022e109c327805505420a5c11e82d90f8237ac0f8877508fa07d4142811102d6023c016447196a22c9c4438b5d07f23bc45af8b57000e0d0c5aa84691ae636240fe8dc11c0207642378dd50ba20c44154818507c601dc414803f0d8202041b687f105d63c7405684551dba3df420a844b00b208d401285f301b605c4168446f864e2d72234cb5d064e2d620c2cb5116ba03940718469110e0612234cb5116ba08d415482e30b59081e10384270aad119627980f70c29117e36881cc88b70a6c05683f9089616b402281168687221c1a1443b8e3e07321f6c8ad15c62d4406f8541164e1fe43ac882916be142c21684030d0a16e42e0889e86872d445ae81eb08961672040cb5d015a151c1fc808084b708c412d417f96be28245878374828b2d5414d817f02890a46148831306850a0614083b087cb2d445ae83f907da040a1cac57516a21e0a1c0c5d10621004e00985470aea08d41ca424384862d72153c575070105ee5a8857502f503365ab877d054d02c606680b0877728d41f243a98ac6157427442bd857a2d421b7c3a916b104f60a7813c80af001c02b404d809a2d4212acd89077506ce12a81b280730dbc592803886d305841b441a7800e069a106c113041905ae0b58b50813b024c04e435786ae2d42102c205034506ae0d58b5083bb07745a8421f843e2d42154c2a916a10a0e1418b5e85bf0b7c5a842ef88762c942cc41cf839e2d4206cc0d905dd0dc65af84bd06e108fe6f586a9051a08fc00e86b284db09b4246430191120c020d1cd8716ae1afc0d144578b4a07362bf80cd052a02c605881cc82231c4c2b582850a32044222acd8916ae001c269444f9b122d5c0038dc1045502c659280b083572c940d542c5964a0b121b9cb2506e5031e59280c684cb2c94132436f86de2d821a1cb25068509ce592827282572c940954285964a0a12155cb2505550b4659282d085af2c9416b4159964a0562066cb2501990a7e592829e82232c940884059964a01620e3cb25038d0616592818486632c94198444d964a1ee204ccb250131112e592879c80db2c940364327964a0c9a1d7cb25075d110e59286b088532c942ee42a5964a0a92212cb250cf91076592868880cf2c94033441b964a195220acb250f29093e592824e881b2c941394409964a1be2203cb250e9d100e592878c872b2c941ca43ef964a1b8211dcb250475078659281e086ab2c941aa43d5964a1402182cb2506090e6e17981ac858b0b145b0430b96aa2d5c2368d730d8209a46c38e0105fe07f20f6c563115e0ea20d5cb610aea2c9c1ea832307fa0f8c07286548273295c1cd813883372d7c2b1830a83270fbc5af40fb96b22d4c31f80fb09d101760c9819b00ba06aa035c22f115e2d4c20880df00d607b21f7cef108821eca1f6c2e3011101361fe804c834f03dc08981a687d32d4c5ac872516bd017605d805c810302041d8417b800e05ec07b858a861f2b54187415f96be2d4c33d815e87bf142c5278422861f170c18743dd801e004419b810281f703ec1b543d98be617da1eacb5101c613ba02ec05d16a508a621e84d504510dce5b08b5d06e616ca1e7c2f316a5057e5ac8b5305e6057a1e3c5430ac6137c1e343cb8a8e158c37183c78d0a2d621c1c64f070501760a8805c8073158c2ee803916bd0f1606f82f6807310f4278401f8032007c0108038877b135c0c584e307190eee11583f702c10ee6381831a8103020404443b5898212642be8563072e10b41bf420f841e251a1b8c2cb16a617f41ba850b06e10eb60038dc119fe0a742e883690ca6190403242c38ca614fc1b1843484cb3b6c3f88e9d084e0b0a12cc5430caa099412c43a996a62d7c32584cd0dee15ba1d3c9af13560e860d980930eae07ba1a5c9a90ba502765ac809d069507be2e281ee871f23ec38e438785aa22621c1c7c1084d0e06219832d09e90df651a81e886f7249c417437794761d4a1b8c0bb0c860df4355436780a612a2094cb5916be06a437b864902522d745af82cb0c920dd436c855306ce188c16041d183a2193a136c26d0911001e0038b5086df2c445af436d81c20fdc3fe854d112507ae5ae82e303d505560aa840302410da667f8b531b820bfc29f86bf06c7089c2bd435f844e189c307434d83b217443d78dc1069a07f206cc0d901a2114c6e080e08527037c1494357809604521a7cb530d0e) (q (ReplayFast.packedGroup 6 0xe6a0eecd7303b10526354840d1baa007c6b986c10082370407087fd01b238043f882531d3a3a24213875b110e04040a4864f0a7e17440ec4149885a3bc45af801f16aa0a24213840d164e3c741898f7d077e00b443481490c0608cc37b87130942175c2b5813682cf158c38e40cf964e3c7421683131efa007c6b986c116aa006401680cf046610346ea80d903b214b43e6888d046e08d435386211d123a74020825302ee109c3ad88970c9e21a40ba85770293109c5ac801f16aa0efc0e2802d16be3bc43258a570c060a140c987c11db60f2c0a3c84105e600ba067c887083903360a7816706d502de457802d1046082c0c74073805a2b24195403d80822c9c3bf401f828e3b6c00f8b53016e07ac0668f7d16a20a6c05387e9029e3bc4016803d159223cc48f8072807b3a246e08d010b6203840678e0104de2d4414d80a70d522d4c0a783bf004200647b68b2704b6062c2a1862f1e3a375412b87fd007a1fc4334828f0d0204dc3898603092a212c208853f01de1bfc0ee41379eda04da0a3c01f16a60c0a066c0df16a102de3f4801f16a62d440f78edb019a007c5a980410fd22c9c2088b5101be053c21681f30aba02dc0a3814904d60acc31d885d0ed20d741b0848283e73bc41df801f16a62c9c5a880410efe3a24700818504de340400386c51b0e191416b87f10cd20a3c1898b5701be3df478e8277029e2d7c37881c5005a37544218ceb063a14fc42586030e2615ac0e685a51eda23cc16a8123014e0a6c08d41ef964e037c0208577105103362068b58803f1fa45af801f03de001c0e2803596ae1df432588af123e03342e58ae305aa1d2401a88fb11f2082c062812e803f150c5a880a716be07bc216818b084208cc4578b510536007c325840b09d215dc34241f1910e0f1a0f7c40d16b1007e118801e83d72d44028829b07fa0a4a0f2c84b025904065af8ef1020105d6434817483bf165c21141dd84d21742001c30d1c0209bc778840d16b2192c01684411baa0c4c78e8493072e0db410d80030fe2224c33485d1051e1a040e685a50e26180c425853f0dae295c420419b87aa103c24640fd81fa066a0e5c0b116ad071e24784fa833713ec0f0419596aa05ec44381950059041e0838b5e832b001c0e38b5901622d54564859301ee044c14d82fb0c42069c17c84d9032a118422c81e500a60dec05a419596a22c9412c40b584662d7c2848113065e09b45a940b1800e37046ba86c101c203445aa86411eda2d4418985931d12380413780b50fd2044c07b817b081a37544438b271e3a2d7c778844119d607641a683f70fe219a405882fb0c420cbc0d38b5319fe1c5c1618edb051e212c0ca40b19b8235d436080e103b20fdc3f88b5f08823bc47448b5116aa3a74213875b01621c4c301883110d23b6c32780ef0cb102c67b68b5f084e3bc47448dc10d820384068826f03b20fdc3f886691d3a1d6c08086810626047c05882951efa16920cac6810c063df422f4107915e192c1d440f182361f4a05acb55005a05ec3f440738236218a02acceb01d9010644380071b0e05845af805500e602d40038b570efa177c0208d870c8a1fa42168f7d1de22d742208185164e3c7476d8e01084e3a7453e831305ae1fc4129817905ce180c14281930f82193c74480f11086157418240f180aa2d744798b0b000e2d5c05a891f16be18f43be8ae303961eb4078833d1276184a039c041000e361c3228f7d1de201545ae8b5f088202d40c28b271e3a3b6c7008f6d05ae0c4c3f8825302f20b9c039404199d638040038b57020e066c2368b5507e214fc3f480ef1aea186c3cc842d123e2d7c31e805516ba2d44020800716ae041c0cd846d16aa1fa4077861b15c61df42168b5f00aa2d7458f891f0bca22cc0f981950c3e06740e2898d03ba1fe4590828706ca0cca0eec24f03b901065a98d010d0e037c0208dd71baa0a6c1f788ad0ff20d942a982870582090a083c00716ae02d448f8b5f0efa2b8c02a8b5d1b0e077c2f281f30c8e0fac47d81fd1aea075408381ee83bf001c6c38b510cae33aa0cdce010f56114c29f87af038e37520c2c0071b0e002a09bc31308ad02d648f8185016a001c02a8b5d16ae2d4c5af88b314ae204c38583470c8e04da0c2c007016a2d7c19f8b59087a1574182417395a22c7c48f800716ae1d9c5ac88ad0ff22c8410e84ed0fa2077a05ac00716ae2d7c05a840d108502d60038b57102e247c5af863d00aa2d7458f8ae316a22c9c06f843d030a2d644568b210f0602d43a2889f035a178c525839111da19bc0b988610bd502d65ac87f9000e2d5c48f863d00aa2d7405a81ff098e0b3c1a389f313ea11ac15d4185902e157421e81e082e30a640c9416b90d20a0a02ac0550fd104061388101088221b20b2cb271e390156443805481e3001c5ab8ae30c0d03b628b83fb16b102266b98b5503b207f41c040738d0210ea016cb5116ba221c3f4802d164e20a407180e5087207ac033402d964e00b43f4891f084e0d0c5aa8ad11c022d745a883f91e3a3a742a088871eda35cc3608edd1efa0c4c2168331075e100c2b18b5f1de208cc6ea80d900aa3704056808901020b7c17781eb00ce0bac74483e50b5a0094169826f07ce155c28580990fe2125413a8681039a1694389860308ee01cc1e7409981c20db43fe82270c4e) (ReplayFast.packedGroup 6 0xd9a00fc0e3002610345a9828916a22d64568802d123e007c02980270b99007e5a98289002610345ac88af16a202b42a3802d07f2007c0738b5f0052063c2908024804f151c009802d110e2c8458f81e1026200a408340258546045200fcb5107f2007c350816d16a60a24009840d16b21dcc0168b5f14ae02dc03f8577012e0f1c303896f0e39007e5a880ad07f200342a38b270aee045c1d7844b07ce0cc435081690542091404381c70591003607184271d123df45a880ad0a8e004c5938f1d07f23804007801101ca05246ea80271eda0c4c0068cff0b6203641378025008a006c00e860916be3bc42bb8117075e217c22d8ceb048e3a740ee80690aae14b43e6888d003d01160128b5101ca0fe40228025001a33fc2d88149004e0c4c7b68b5101ca004400780e3084e3a247be80ad0a8e004c5938f1d005a0fe4700817716be3bc408b8577075e217c1238e9d011a116c0ee408d9baa0364137852d0f9a1fc43348897003d01165aa838a805308cc37b83d50ac60162012c011001e2c9c5a88025110e040a006c011001e2c9c5a8800d004a221c081400d96a2039405683f9023a2d44009802d0032038c013800d164e003c22e804100522d542138e9d1c023a240a48dd51ae61b0406c826f0aae370407081771eda2d647be8f1d02a21efc0ec87fd0ba21fc429f875b0c9e21a40ba8681026e1c4c7788282805310b45a880e5015a151c1fc829b008a222c17b81cf0316055409081db011a054c07e402796a2039459383f9110e0f8c012838b002600b44438b5107f22c9c0138b5f08823bc43438011001e217c0208dc11d3a03941f1802507ce151c1d780e311e605246ea8b59123e109c7448f7d015a3c747008b551ae617cc3608ceb0952036c07081d9026a1efc44b82b5111a0934680864f05ce1d6c21a816b0eea05c4088402780262c9c5a888870a8e0ebc11983f901ca0f8c0148025004e0f9c604802d159205245ac81af015a00645a988af0b3a045c3508b5505460a8414b80870dca19dc30383a30a1a2b8c5ab8b5f0b0e1cbc1ac849f033a075c101808f042e0864109816f09f61b7c1db41498462110a071c0e3063e0c94443844a81d333fc5a9877506c6079a009cb270aea2d441fc83dd0026175419a84330549004e5a9857516a20f741fc8547015a004c11d856308c60ebc5ac8b5f046608dc2d488af0a0a192c17988950e9a039c10480fb035a210447c828081c72d440718b270aea10f41ee8373054a0b84224832107fa15d459381ab0baa12e40f0823116a615f42b1871d16b1038e5938b5100aa221c2fd40d19b820bfc1c140cf8892140c01d81b916a9032e151829b103e2d52053c249048a045a030c235046e20aa02cc38f16bd01565a8802d01ce039407180df08622d4c3f4840d007a2d645af85db10f100f65a980e7081a150c5ac8b5f10f222bc3258a57007a07c407d884101d100f65af8233100e20141ea872302cd007e443829e8033007c6b986c10de20efc5a880a716a634040d0852d01a2221c5938f1d1c023df416b87f1081a375400c877f007a370435480590ba23bc476d853f05a2032c3ba4019803e2d546b980a7110e2c9c2068dd51a020684360852d05ae034470087f1045a3df45a98b5101be3c7437883bf003200b4744866900aa370435485d11de214fc33380611db620a474e82e7084e05dc327816b0222064c675840504c101865938e01003e35cc0538d0103421b0429682d70fe23a2402a86a9110e10346ea8dc10ba214fc3338ef101a208b43348f7d06263c7437883bf005a0a3c0308603050a064c13e877519d610d2065c43519d501565938e01003e35cc0538d0103421b0429682d70fe203441168e890cd22d54443840d1baa2d4c7be8ad116a2037c78e87730de20efc00c8007008209dc5ab83191052032c29f8edb0cce01840f28b55000e2d5c2368d871ae600b477886030222064c02a827c814f1fa4053840d16b1029e5a88149110e029c0668887164e05245a880a707fa174a066c42d01ca0c5c03340a796a22c9c0678149110e070c76d8b5f081a3c741898f7d038a029c0668dc1000e00d2066c02d01ce033c4438149003e35cc2068dd519d61bc43548e0116a22c9c2fd8edb03b2174429f8e891e3a3df41898ef10d82036413780e10ffa1fc433483bf051e199c0308603050a064c13e8775086a33fc20883e0814f007c5aa8773060237045af864b1baa2d4405386a9115e380400f8b551ae6247c0a780cd0a7e17440ec40cd9de23a2470086c101b209bc35480e10ffa1fc433483bf051e2b4437881c5005a2d4433380610c061c4c142856b032604dc13e88f30eea33ac21a817707b2171c0668cff00a6291425441c387f21c5c17781c2829f3bc47448e01003e35cc36080d904de03843fe87f10cd20efc1478b5515a21bc40168b510c9a33ac1a6853f0cce01843018713050a15ac0c9813704fa1dd421a834519fe07f40a780df1b120cac15187188293221c5a881490d5210346ea801f1ae61b040208dc101c21ff406c8e010fe2094c74e80cf085a2c9c1898f7d16aa1bc41df8ef103ba174429f82e719d6213c213828903d61f143ba843519fe037c16641eb96be295c3258ef11e3a0efc0e2802d10d2180c38982850ad6064c09b87c110463b6c37b8223105a0f2c07382091082)))) (q (q (ReplayFast.packedGroup 6 0xbc67586d71efa028c0cb800b060e1ff46e080f704de1fc42a187930ba219a477882dd0a7e0a3c0df884b0c061c4c157857f03c63a7432787c10326202c0ac85270a4611f43ba83450cae0a241d08029074e1ea2015c3cd09ae2d4406f801516ae2b8c3be891f087a00345ae8021004600742ba80410c7a03dc3c9829b05ba10dc0dd8063046a061c25085e3025100967008e89002a361c184826f0cd2003476d8b5d16ae2c9c78e801d0046074c2138e9d008212543ad8dc104ce17443408ef10afe180c3898e9d1d12109c00280c703261f0448f863d03a1007e0068b5d002a0d245ab8dd51d123b6c010801d094e361c5938f1d0046074c00285751c022d445aa8d7302c201e40bb846d005e1b04296830905ae1b5c1a68f7d014609bc3f8853f1b8219a40f2884b036e3bc43ba860304fa1c4c0c982af101604940ac85270a4611f41e64015887a13f400f8015066a0cdc21e857500cd007e178807d083d005600a843d1efa2c9c78e801d0046074c0108b591baa00ac0038dc1003e35cc36080e116aa008400e84a71baa2d6400a8e9d1de213f421e8f7d001a3b6c5a88081164e3c7401181d3084e15d470081e10ac600945ac871d0afa016414486f7092609b2012cb531a021a1c1ca85d503423a2452283f7049a23cc67587f1051e0c3c0348435092a1efc012402b9eda020c0588229095e35cc778800d1db6109c74e8e011d121b0406c826f0aae0a3c340857f000e37040708b51010200740bb87bf0ffa1fc424a86030e26031c0c987c10c9e14fc2e881d8804b193c3ba86030f8211f438981930a460abc40581250a4e056200fc5750a9d005621e8b5101022c9c2ba832d007607e436180b116b20f341ef81e116a6158c325804312e6254c43c860b01ce0df2006c42d16a2007c5aa829b015a0fe42048b59001a0f145a988af002a039c012840916b2192c5af402586d60d5a00acb5107f202b400f8b55053600c4006c40916b22d4400f8b550536004c071891f015a151c00c83f9004a2d7c00a805f01c6109c7008e89003e35d436084091baa036413780451d3a155c0208dc101c22d645a880ad002600640068b55009e2b241fc80250536247c01688f3041e26443df87fd0fe21d6c0808ef10a8e1964232818b039e1e4c3ec802b076e095c270807303c2022c2b9866a80bf045c029805f16be295c325891f005a2b2438a85cd138227244e984c100f6253c30c887c80bf02c40b18b57006a046c3818858809f151c2d08465031101160128b51164e0fe444385d2802b00340228e0101c63a2400f8d750d8210246ea80d904de34040d0852d0f9a1fc43348b531de200945a88b55084e2c9c00a801708ba3a74020875b0202013c0158658809f221c0f04045910e0a92015c5590aaa038c744801516a2004c593801708ba3a743ad801f16aa0a6c48f84271efa02b478e8019005a0fe4077851d0c9e0f8c0b580770e260abc09b8ac911e6073c3c984e10cd603c40904025881238040718e89003e35d43608dd501b209bc5a880df19fe068429687cd0fe219a45a980e716b22d542138f7d00262c9c78e8019005a2d7c7788a5704120e243df8b571b12001c0898641106a370425385ad068a0bfc3ba8667083204040b58713055e07344058193085e0c5200fc01301c6151c016840d16b210b40128b53115e0a245af80290c96295c00f888701ce0f2c07d8146803f011400980e3001a247c216801f004a2d4c2068b59084e38047448dd519fe16c406c826f005a05dc3df802b089e1ff43f8866916a236245ab854719d60eb43338101000e37045af8a570c963bc45688f7d015a2c9c78e801907f21f640328013164e00645a883f90ba61424027832905b6147402f40659d3a193c0b58713055e04dc47984a7039a202c1718193076e0984506847d076a1dd44e0888300c901162bb8414804b2d44009802d0a8e038c00f80df004a10345ac81770f7e37542138e891efa38040158b571b12113c22a87fd04de1fc43348887000e37047788b5101be3a245938f1d005a0fe470083af07ce174c09a8e9d1a021d6c14e8101112e193c0b5811103260984245402b802610345ac8b5f1642007c071891f001a10b4568802d02ee2d440568547164e00641fc8ae303aa22b40548b1f07c60ebc22583e7079608cc03b850b004e173402982b1014e0adc39e80cb07321c6405e85fc804f2d64016898b0262009a012cb5101be1a1c009840d16b2038c0168177003e1efc48f842d1baa109c7448f7d015a151c5938f1d07f23804012898b110e2c8458f83af0ba607840988b5f04663a740208563020e370468080d70b6209bc07085570ffa1fc43ad81010056362445680268057010474e8ef11d1200b414e88970c9e05ac088819304c211f467586ad03cd009e27584ed0c861d1c017401f96a20fe405680e30026247c006842d003e037c0a88045005a00944c5801d081a2d645688547164e00644438b21163e0f8c1d7844b03c20fcc5af8077046608dc2b18555076e28341e083c3018602fc015801301c6247c216888703c2158c2a383af04662d7c5a883f9003e037c59383e7003610345ac8ad1005a05dc0a0828905e60dc401389c11386252a015c131010e00ac0258353045e13a42768643005e042c08683d6810f02b408e404580a60472012cad10b9a) (ReplayFast.packedGroup 6 0x11540088e8904de37046ea82550fe219a41478f7d16b22c84213891f087a008c11a823717722c9c78e8d89001615d4153858b06263a7424a8b551ae6180c0bb8ad10e260abc2bf80250c9e1f040c9880b02b2031c2938f6d0a4623cc23e80291b363674326847504361a7437e87f3038a23e44c584130ada1342014c1fd1b8209441a28a570c961dd4010828c804b380404440238aea1072009cb5d002500460118b5900122d5c7788b5f000e37042278d891baa002c2ba8e0116a2110400881ab001a2c9c09c8bb9046e3b6c7be8f1d072a083421e8b5319fe2d546b9864b0b620a7441a8ceb06da09342e8818106221fc414780e902f204cc3018713055e064c405858302b2149c2918021051a14ec174402396ba004a010cb5f10821a12008c3230aea2d4401d80cf028a16b459382cc801300242b1843d0aea0782004c00900222d4c593802280232d7c04e8b590c96002419685750efa004401088ad16a21e1402180250aea08cc1624025804a00245a88b27079900961d282bb06de15bc0af83e9027e056c2ec86750bce030407382c7031a251a008c57516ba00442b18354802300245ae821f16a62d7c04e857516b20cb43258b510f0a00442ec83a507f2151c05683b1082a08cc179837909321b6c0e1402180120cb45af8b590aea2d4401082a7001100865ae821f16a6192c3c280110f6a00840e48414804315d421e83ca802322b45a883ab005e17ea004cef116be2d646ea85751c022d4474e8041001a37045ae8edb08823df421e801500222c9c78e802116aa35cc36080d901c200943438009072a3a24213826f0aae0a3c0f083f30ac600a40158b5f16b222b452b864b0512027402c86f7057606a417980ff0ade126403d82d50b86271c4e68ad1128100ae68081a10f9a1fc424a86030e260abc26583e308020ffc015805719d500ae32787c1123e05dc0c9835f1016160c14885270a4611f43ba843519d500a62ba843d03c2158c008802116aa00345ae8b5f16b222b448f802914ae0a2404e80590dee011c15d82f30f6e03e2014cb5f001a2d742208ef100222d445938025072a3b6c70080411b8200846b986c101c234040d087cd0fe212543018e9d084e375406c8e8904de155c1478f1d0e260abc2ba8b59002a0fcc004868716aa11b421e8f7d19d60d3c21a864f0f82064c40585830522149c2918451083a11f42d48775099e0802012c43d001a2d742ba801f0ac60782010c17b0021007e5af8b5916a60e2404e8059041500465a88b5916be00542ba801106462c9c166401581ce215a008c77d16be00345ac88ad002a08cc00f801116aa008456a8b5d11e6247451a8105098a02143678b23131a1cfa010cf1d15c638046c3800b1baa01046e080111ae61b041b687f116b2007c5aa8089002a16a4119877d1efa15d418980208023007c02080150b5208cc3be8d871efa37046ea8b59001615d47008b5102ca0a6c5718313002211b40de8ceb034a065c1b685d10fe200841b488970a7e037c01286b48023007c00a823316be1df45ac88ad0b5215d45718633164e00345ae88f3046e08d45a884370002004412e842900720f7c2ea84010246247c59080c9113a0b2c32180f307520f245838130804b09046f5402196be00345ae84411de23b6c24a86031d3a109c70080411b82361c1868e8904de155c1478713055e15fc6758b59037a22b43198b510c9e1f041a4891f0326037c40582910a4e148c23e8021104611b46c38dd516b2189c3ba83450cae1adc1d38417074100862e388490a160eea00fc041002a2ee41198b5f001a2d742208edb1de23a742138e011b82361c1868e8904de155c147877d087a3df45ac88ad1baa002c7b68313003e05941c6819915c61a0424b86330afe00840208dc11b0e08ac5af84411de237545ac81bd059600943898603092a1fc43fe8627070e0a32012c3131efa2d7c2208ef11d3a109c0208dc11b0e0c34744826f0aae0a3c7b686810afe031c48f81930f5a1f04313819704f500866ba80ef0d82193c1b687c10fe2064c77d80dd055a031a00fc3131eda01045af800d16ba110476d8ef11d3a109c7008dc11b0e0c34744826f0aae0a3c7be8dd5001635cc360836d0fe2125430182790afe2c9c78e8713018e064c3e0864f061500562ba841c80172d7c700801f0082370400a8d870456002c219808316aa35cc360826907ee1fc42a1801d004212bc7b68f7d080e08a45ac8dd50049007e2a1800b08660ef400f402396a20f3200fcb2716a20f340a68b2700162d54014801f002a2d5c5a988b300563b6c6c38d730d8209a41848e0108da14b467f883504c61fc41168b511de210cc3be801d004212bc7b68f1d0046074c2138b591baa13e44068ceb006603b407a828b051e20c434086030e2600c40c9827d1d12135417282f480633db408f8f7d018d00be07381de80570cb42ba8b510bf601b421180e7042a2d62014c08116a1007e00a8b5716a22c9c2f28b530799002e0058015164e15d40d5801f001606ac2ba8b51164e037c030401f96ae08c45ac8b510712039c030400b801610345ac400b881a00545ab88ad001a2d744798b2716a2208c1a4801f0056007c26b801516ae1df40068b5d1046375421e8e891db6008400e84a71b0e2c9c78e802303a6109c00285751c022d4403c817708da)) (q (ReplayFast.packedGroup 6 0x746ba86c101c209340168441081a1f343f88495025a109c74488871d3a2c9c78e8022802700240108f7d001a3b6c00d80411b82380400e8d750d820384126802d088210343e687f1092a04b42138e8916b222bc58f888716422d540058e9d164e3c7467f8013003a2d54004802d001610345ac83490c8233fc0108f7d001a3b6c00d80411b8238046ba86c101c2093422087cd0fe212540968ac9123e109c744864b14ae22bc58f8c09110e208c5908dd50ba23a745938f1d16a219e433b820b19d6181c39582c315c6193c6c487c102121c4c157802715c6362456c84271d1201046e08e9d005a1b344ad8d170c160ae451d847d087e1c6c0c1880b0321009e03f80d303ee0bf414280b30c4e03ac38d40138712063c00981f70047193c3e0810903260a12010c887001200b4005882316a200745aa8b2707fa014401080e70416119c0dd86a707c500862068b59001200b4005802116a210345ac88af1812221c00e8b550536037c0118b51164e037c00e8b5502260184415809b0725008e5ab8ae30bca057401183b9018900861a4801d0b262d4200ec88719d600740048773001610345ac802d16be2c844118a570c96008457185e50056057448f8289074e089437486f702fe263409d881e804300742068b59001200b45af864b14ae009c593801916a22d5c6c481fd1ae6044c01883fd00a2119c35387fb19fe1afc68b8d1502da150c21684e700421e4c172853a8063006c0208dc11c020694070824d001a3b6c7788009005a2d7c220828f081a2d6400e864b14ae1f343f88f7d1baa174474e8b271e3a3a240bb8495084e180c1898543085a0a1401081930dae206a015c6790cee06ca013cf7d001200b4013844116bd009e77880091c02006c20680411b82069407087cd0fe2003476d8dd50ba22d6418881790c0609340968e9d164e3c7418982850d723bec21387c10c9e3a240048b2700aa2d444438061083900960068edb003601046e08e0101c2093420687cd0fe205e40968dd5001600245938f1d0032009a00ec0411b8210346ea801b0ba22d640068edb1d3a00245938f1d005a38045a88b531a021a1c06f85b101c21f3412687f1004a2d5c6c4888716be3bc4220828f1efa00ac18881790626180c14281930266109c3e0864f1d1233ac0f38113003900ae0128d8916a22d4c3438d010d7e33aa013c09f04c90096443800915c6002c565802b081a2d640048027004a06d40168079070a361c5a8804105363df42368ae30036370468085b101c21f346ea80d916a6037c343800d164e3c747008ab716be3bc46758657034604ac31385390dae1efc00288f902a2012c0268239148a0462015c91f0f95009e0048f7d08da2b8c700801b081a01046e08d010b6203843e68dd501b22d445a98687001600345938f1d005a35cc0138ab716be3bc42208ceb10ea01a409582270c4e29f431e87ac804f002400587730bbd00960048ae300162b2c015811316a22d4c06f800b164e29c45398025035206c44158009088e2d7c2068b59001629cc5388b5116a6037c08980250352192401682bb0dee2adc006829b16422c7c45680270ac60782013cb5f005a009c087837500e20af2015c91f0f950096004840d16b2111c5af8b21163e22b4571861303c2158c00e802710fe128a00ecb2716a20284415401b96a20094004800b003a2b2c3b9840d16b200b45a888af02c207646c48d7315c6179414d801b16be208c52b864b123e0cec539820b02ae0cac05782890b3e0e9c37b847a804b2d4c6808687006e33aa011cb5f14ae228a00ecd7503b1006e2068b5916a200545af400b96a2008c343800b003a00ac004840d16b2009411981a5001609a400c801b072e2d7c5908023085a150c0068b1f02c207646c48d7315c6179402484e500ea247c1bf861f0262041a00ecd01006e33aa005c0411b82069407083131efa3db400580411b8210346ea85d1003600ac012842d0a862d64004802d1c02225c29f80ab02ee14e411f401b801200b45af84411de200945a8802301be0c4c7be8f6d081a37540068edb0082370474e8b271e3a0064700801b003a00c42e888870066221c0208dc1081a375401885d1003a2d7c189842d1efa150c7b68b59001200b47008a570c9600840d2828d01c214fc00540339a0216c4070800b0f9a093429f87f1051e37ac11386270d02090411e82ab0eb63a241fe839e80632d7c5a880230d0e05846c48d8715c633ac01b849d1a02016c52b85e51326247c4c0402b808237046ba86c101c202c401280ef06263df47b681970015009621688870849008e0048313085a3df402085431eda10346ea8dc1005a38045a88cff0b62038401180250055008e1ea8563003e2d5c6c48023001633ac1d6402f8efa1dcc0e5402b9d3a109c700840d1baa33fc2d880d91d1209bc2ab8009123e01046e080e116a63df47b68b59001a3b6c5938f1d005a2d7c778844114ae0cfc14780b10d0205dc09b87130c0612543f887fd0f7a0262012c40d16b22d4c2168009005a2d7c52b802501ce082401e4025846a08dc5a88b27110e20aa011cd8902c1004e5ab8d890c820ce2008cd8902c1002e004802d16be1104778800d1db601046e08b271e3a380412683f7051e1fc4340817908750026206801300122d5c5af8441001a3b6c0038ef11c02) (q (ReplayFast.packedGroup 6 0x2d440008b2707fa174a000cb5f16a20004004800301622d5c2068b59002a10b40058b27005a221c002400396a200242068b5916be000c5ab80150aee10b40058b27005a00161e3844d0822007a001c57716be00040048007081a2d645a8800501ee37040068edb001610b47b68f7d1d122c9c00c802d02260bec0d3832f08360be45a983c7016a0694001801f1b11001e5af8ceb16a200240168001005e00340038b57164205dc007827302e61d24008800716ae22b457182890bca00d411082bb0b460d1c25687010f4500465a986871baa3804744818504de0694134852d05ae1fc43348079070a114c76d8f6d1efa2c9c78e831d0a7e212c0f28681026e1c4c7788602801f10345ac4005800a10345ac400596be103470080091ae61b04016800f0a5a0b5c3f8844116aa3a246ea80d904de001433480131c023a246b986c11baa03641378009005a003c29682d70fe219a4002844116aa2d44236834d0021004e5ab80071b821744008c009005a05dc0068edb123e00047b68f7d1d122c9c78e8e0106be14fc77881e510961a043018713026d003e6b981d8800b38047448d730d8203641378009000200b467581d90a5a0b5c3f88669148a11045aa8177001a3b6c7b68f7d00162c9c78e8b511de20a3c34081370e26180c4258887000a36243988015069a0d2c29f834f0dea1b5a002cd7303b22d540fe8005000e114c5ab853f08da1eba002cdc101110006004891f002e006c5ab8b5f005a23cc564800b16a2221c604800116aa044c00780970c0e25744bd8735128e014c002400f8012006c5ab800116aa044c5a8800b05f6221c0168b5f1046005c59382bb035206c4310832f0b2a0fd41ef8b53003a07b40f040018012221c0168b5f1046247c00b801b16ae001c6e08d8911e6002c5938e0116a217cc675800f057606a40d8842d003a10346ea800101120eb4089832e800310345af801d0c9200240168823002e1bdc0d88001001a3b6c77884411c023a2400d845504de113c5ab80071b8200441fb87f10cd20a3c00585091b123df45938f1d16a2212c3018013032609f42a180211ae60bec0d3841b0cca0be422c80b4804337545af8251005222bc52b842b0add00762068b58801f00240168b21163e30244438001001a3b6c7788b5f08823804744801b08aa09bc2278b57000e370400883f70fe219a41478823123e005c6c488f315923df40058b271e3a2d4404b81bb14e61cbc30383d312ba25ec4b88735128e28ec02980051ae607f417f884b0c06004c0c9827d0d46094437b871d096610fc41e839c800b00240168a4500162c9c5a882fb08ce0fd4197837d16b2039c43c4001801200b45af80011046003400b801b16ae23cc564800b0032366c6ce864104361a741088b55000a1dcc3a080b908ea1fcc590800f012e29cc39786070dda25c439a8a3b07b61d4c549840d02fa16dc5ac400f91e60aec0d4825f06ee188a000c001003a221c0058b2716a2112c007885e803b0004217800a80033a24700801b089e2d5c0038dc1001200b45af801d00420fdc3f8875b040e005c00585091b1211047788f7d164e3c7400c8b511db60a3c189842d081a150c6ea85d10382180c38982af039a202c0c980011d12366c6ce87990c82086c1088b55000a00fc3a081d08003008c17d81a700020ca433282f90dee21bc22c848500de09b4035819b16a6158c06f841100b9008e7448d7301a207f2010cd8902c100762068b58802f005c2068b58802f006c5ab801700162d442168194802f0024016892916a212047008e8900361154137844f16ae001c6e08d8919d605841fb87f10cd206bc5af84411de23df40058b271e3a0064443801d002e111408982a51ae63b6c14780210d0e008c49480910b761e1c04a8093033d008e68080691096180c009819304fa09440f386c3043500860488b5f12521e1c04a809307a1007644389290f0e0254048809300162c9c5a8869908220f4200dc009003615745ac88ad0ab22f6c2b1877d16be002c593802d16a22b8c2ef801f002a221c5398411003a0aec1a5824b014a049c2f183ff0c16254c4ac898b0e3a010c05d86430286052c06a81fb09360d0200ec00b0036158c004855d005a1df458f888716a22d7c5ac8015164222b459381e915c6247c5af860b06a2254c4ac895f131a17f41ad874714120afa00dc42d110e0782009c009164e3c74189828480172d7c00d80411b82380400e8d75081a2d546ea85d1001200645a8800b1a02004c01080230a7e194c3138639068a20d42c98d86804700745a8800b16a6004c06f8b5505360c6c5a88041003a2d540058b53002610344438009164e3df46e08d750d82038400d802d08823bc468080231b0e20d4012800d1db63c7470087cd0fe205e4301824d051e0a140c98133027a1e64128402396a2004c00e8592804300745a880130b262d5a009c0091efa2d440058b530d0e3404443802d088200746ba86c1008238046758875040a3bc4012802280170024604800b002619e433b83a30bbe009a009c02b0026008448f8a57163e10345ac8b21008237046ea801b0ba2002c70086d503ee0894011853f044e189c21f870705f900ae2068b590c9622bc0978027804200740208dc1081a375400d85d11c0222143298313004700247be800d1db6006c0208dc11c02) (ReplayFast.packedGroup 0 0x7e90006221c000800b16a20332001c8870016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80008400000a0000800000010000000000000a0084400000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80008400000a0000800000010000000000000a0084400000420000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80008400000a0000800000010000000000000a0084400000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 82, 86, 91, 101, 103, 156, 187, 205, 207, 230, 235, 251] 0x80008400000a0000800000010000000000000a0084400000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
